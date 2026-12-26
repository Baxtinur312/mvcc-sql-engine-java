import java.util.ArrayList;
import java.util.Arrays;
import java.util.Collections;
import java.util.Comparator;
import java.util.HashMap;
import java.util.HashSet;
import java.util.Iterator;
import java.util.LinkedHashMap;
import java.util.List;
import java.util.Locale;
import java.util.Map;
import java.util.Objects;
import java.util.Set;
import java.util.concurrent.atomic.AtomicLong;

/**
 * Zero-Dependency Transactional Relational SQL Database Engine in Java 21.
 *
 * <p>Architecture:
 * <ol>
 *   <li><b>SQL Lexer &amp; Recursive-Descent Parser</b>: Supports DDL ({@code CREATE TABLE},
 *       {@code CREATE INDEX}), DML ({@code INSERT}, {@code UPDATE}, {@code DELETE}),
 *       queries ({@code SELECT}, aliases, {@code INNER JOIN ... ON}, {@code WHERE} with
 *       {@code AND}/{@code OR}/{@code NOT}, {@code GROUP BY}, {@code COUNT}/{@code SUM}/
 *       {@code AVG}/{@code MIN}/{@code MAX}, {@code ORDER BY ASC|DESC}, {@code LIMIT}),
 *       {@code EXPLAIN}, and transaction control ({@code BEGIN}, {@code COMMIT}, {@code ROLLBACK}).</li>
 *   <li><b>Generic B+Tree Index</b>: Configurable order, leaf/internal node splitting, and
 *       linked leaf nodes for {@code O(log N + K)} range scans.</li>
 *   <li><b>Cost-Based Query Optimizer</b>: Conjunctive predicate pushdown, cost-based
 *       B+Tree {@code IndexScan} vs {@code SeqScan} selection, {@code HashJoin} vs
 *       {@code NestedLoopJoin} selection, and {@code EXPLAIN} physical plan trees.</li>
 *   <li><b>Volcano Iterator Execution Engine</b>: Pull-based {@code open()}/{@code next()}/
 *       {@code close()} pipeline ({@code SeqScan}, {@code IndexScan}, {@code Filter},
 *       {@code HashJoin}, {@code NestedLoopJoin}, {@code Aggregate}, {@code Sort},
 *       {@code Limit}, {@code Project}).</li>
 *   <li><b>MVCC + Serializable Snapshot Isolation (SSI)</b>: Version chains with
 *       {@code xmin}/{@code xmax}, snapshot visibility rules, First-Committer-Wins
 *       write-write conflict detection, and Cahill SIREAD row/predicate locking with
 *       rw-antidependency dangerous-structure detection to prevent Write Skew.</li>
 * </ol>
 */
public final class MvccSqlEngine {

    // =========================================================================
    // 1. Exceptions & Core Value / Type System
    // =========================================================================

    public static class SqlException extends RuntimeException {
        private static final long serialVersionUID = 1L;
        public SqlException(String msg) { super(msg); }
    }

    public static class SerializationException extends SqlException {
        private static final long serialVersionUID = 1L;
        public SerializationException(String msg) { super(msg); }
    }

    public enum DataType {
        INT, DOUBLE, TEXT, BOOLEAN;

        static DataType parse(String s) {
            return switch (s.toUpperCase(Locale.ROOT)) {
                case "INT", "INTEGER", "BIGINT" -> INT;
                case "DOUBLE", "FLOAT", "REAL", "DECIMAL" -> DOUBLE;
                case "TEXT", "VARCHAR", "STRING", "CHAR" -> TEXT;
                case "BOOL", "BOOLEAN" -> BOOLEAN;
                default -> throw new SqlException("Unsupported data type: " + s);
            };
        }

        Object coerce(Object val) {
            if (val == null) return null;
            return switch (this) {
                case INT -> {
                    if (val instanceof Long l) yield l;
                    if (val instanceof Integer i) yield i.longValue();
                    if (val instanceof Double d) yield d.longValue();
                    throw new SqlException("Cannot coerce " + val + " to INT");
                }
                case DOUBLE -> {
                    if (val instanceof Double d) yield d;
                    if (val instanceof Long l) yield l.doubleValue();
                    if (val instanceof Integer i) yield i.doubleValue();
                    throw new SqlException("Cannot coerce " + val + " to DOUBLE");
                }
                case TEXT -> {
                    if (val instanceof String s) yield s;
                    yield val.toString();
                }
                case BOOLEAN -> {
                    if (val instanceof Boolean b) yield b;
                    throw new SqlException("Cannot coerce " + val + " to BOOLEAN");
                }
            };
        }
    }

    /** Wrapper enabling total ordering over SQL values inside B+Tree keys and ORDER BY. */
    public static final class SqlValue implements Comparable<SqlValue> {
        final Object raw;

        SqlValue(Object raw) {
            this.raw = raw;
        }

        @Override
        public int compareTo(SqlValue other) {
            return compareValues(this.raw, other.raw);
        }

        @Override
        public boolean equals(Object o) {
            if (this == o) return true;
            if (!(o instanceof SqlValue sv)) return false;
            return compareValues(this.raw, sv.raw) == 0;
        }

        @Override
        public int hashCode() {
            if (raw == null) return 0;
            if (raw instanceof Number n) return Double.hashCode(n.doubleValue());
            return raw.hashCode();
        }

        @Override
        public String toString() {
            return String.valueOf(raw);
        }
    }

    static int compareValues(Object a, Object b) {
        if (a == b) return 0;
        if (a == null) return -1;
        if (b == null) return 1;
        if (a instanceof Number na && b instanceof Number nb) {
            if (a instanceof Long la && b instanceof Long lb) {
                return Long.compare(la, lb);
            }
            return Double.compare(na.doubleValue(), nb.doubleValue());
        }
        if (a instanceof String sa && b instanceof String sb) {
            return sa.compareTo(sb);
        }
        if (a instanceof Boolean ba && b instanceof Boolean bb) {
            return Boolean.compare(ba, bb);
        }
        return a.toString().compareTo(b.toString());
    }

    static boolean isTruthy(Object val) {
        return val instanceof Boolean b && b;
    }

    // =========================================================================
    // 2. Generic B+Tree Index (Configurable Order, Node Splits, Linked Leaves)
    // =========================================================================

    public static final class BPlusTree<K extends Comparable<K>, V> {
        private final int maxKeys;
        private Node<K, V> root;
        private int height = 1;
        private long entryCount = 0;

        public BPlusTree(int order) {
            if (order < 3) {
                throw new IllegalArgumentException("B+Tree order must be >= 3");
            }
            this.maxKeys = order - 1;
            this.root = new LeafNode<>();
        }

        private abstract static class Node<K extends Comparable<K>, V> {
            final List<K> keys = new ArrayList<>();
            abstract boolean isLeaf();
        }

        private static final class LeafNode<K extends Comparable<K>, V> extends Node<K, V> {
            final List<List<V>> buckets = new ArrayList<>();
            LeafNode<K, V> next;

            @Override
            boolean isLeaf() { return true; }
        }

        private static final class InternalNode<K extends Comparable<K>, V> extends Node<K, V> {
            final List<Node<K, V>> children = new ArrayList<>();

            @Override
            boolean isLeaf() { return false; }
        }

        private record SplitResult<K extends Comparable<K>, V>(K promotedKey, Node<K, V> rightNode) {}

        public synchronized void insert(K key, V value) {
            Objects.requireNonNull(key, "B+Tree key cannot be null");
            SplitResult<K, V> split = insertInternal(root, key, value);
            if (split != null) {
                InternalNode<K, V> newRoot = new InternalNode<>();
                newRoot.keys.add(split.promotedKey());
                newRoot.children.add(root);
                newRoot.children.add(split.rightNode());
                root = newRoot;
                height++;
            }
            entryCount++;
        }

        private SplitResult<K, V> insertInternal(Node<K, V> node, K key, V value) {
            if (node.isLeaf()) {
                LeafNode<K, V> leaf = (LeafNode<K, V>) node;
                int pos = Collections.binarySearch(leaf.keys, key);
                if (pos >= 0) {
                    List<V> bucket = leaf.buckets.get(pos);
                    if (!bucket.contains(value)) {
                        bucket.add(value);
                    }
                    return null;
                }
                int ins = -(pos + 1);
                leaf.keys.add(ins, key);
                List<V> bucket = new ArrayList<>(2);
                bucket.add(value);
                leaf.buckets.add(ins, bucket);

                if (leaf.keys.size() <= maxKeys) {
                    return null;
                }
                // Split leaf node and maintain linked leaf chain.
                int mid = leaf.keys.size() / 2;
                LeafNode<K, V> right = new LeafNode<>();
                right.keys.addAll(leaf.keys.subList(mid, leaf.keys.size()));
                right.buckets.addAll(leaf.buckets.subList(mid, leaf.buckets.size()));
                leaf.keys.subList(mid, leaf.keys.size()).clear();
                leaf.buckets.subList(mid, leaf.buckets.size()).clear();

                right.next = leaf.next;
                leaf.next = right;
                return new SplitResult<>(right.keys.get(0), right);
            } else {
                InternalNode<K, V> internal = (InternalNode<K, V>) node;
                int childIdx = findChildIndex(internal.keys, key);
                SplitResult<K, V> childSplit = insertInternal(internal.children.get(childIdx), key, value);
                if (childSplit == null) {
                    return null;
                }
                internal.keys.add(childIdx, childSplit.promotedKey());
                internal.children.add(childIdx + 1, childSplit.rightNode());

                if (internal.keys.size() <= maxKeys) {
                    return null;
                }
                // Split internal node, promoting middle key upward.
                int mid = internal.keys.size() / 2;
                K promote = internal.keys.get(mid);
                InternalNode<K, V> right = new InternalNode<>();
                right.keys.addAll(internal.keys.subList(mid + 1, internal.keys.size()));
                right.children.addAll(internal.children.subList(mid + 1, internal.children.size()));
                internal.keys.subList(mid, internal.keys.size()).clear();
                internal.children.subList(mid + 1, internal.children.size()).clear();
                return new SplitResult<>(promote, right);
            }
        }

        private int findChildIndex(List<K> keys, K key) {
            int lo = 0;
            int hi = keys.size();
            while (lo < hi) {
                int mid = (lo + hi) >>> 1;
                if (key.compareTo(keys.get(mid)) < 0) {
                    hi = mid;
                } else {
                    lo = mid + 1;
                }
            }
            return lo;
        }

        private LeafNode<K, V> findLeaf(K key) {
            Node<K, V> cur = root;
            while (!cur.isLeaf()) {
                InternalNode<K, V> internal = (InternalNode<K, V>) cur;
                int idx = (key == null) ? 0 : findChildIndex(internal.keys, key);
                cur = internal.children.get(idx);
            }
            return (LeafNode<K, V>) cur;
        }

        public synchronized List<V> get(K key) {
            LeafNode<K, V> leaf = findLeaf(key);
            int pos = Collections.binarySearch(leaf.keys, key);
            if (pos >= 0) {
                return new ArrayList<>(leaf.buckets.get(pos));
            }
            return Collections.emptyList();
        }

        /**
         * Fast range scan traversing linked leaf nodes.
         * Null {@code low} means unbounded below; null {@code high} means unbounded above.
         */
        public synchronized List<V> rangeScan(K low, boolean lowInclusive, K high, boolean highInclusive) {
            List<V> out = new ArrayList<>();
            LeafNode<K, V> leaf = findLeaf(low);
            int startIdx = 0;
            if (low != null) {
                int pos = Collections.binarySearch(leaf.keys, low);
                startIdx = (pos >= 0) ? (lowInclusive ? pos : pos + 1) : -(pos + 1);
            }

            while (leaf != null) {
                for (int i = startIdx; i < leaf.keys.size(); i++) {
                    K k = leaf.keys.get(i);
                    if (high != null) {
                        int cmp = k.compareTo(high);
                        if (cmp > 0 || (cmp == 0 && !highInclusive)) {
                            return out;
                        }
                    }
                    out.addAll(leaf.buckets.get(i));
                }
                leaf = leaf.next;
                startIdx = 0;
            }
            return out;
        }

        public synchronized int height() { return height; }
        public synchronized long size() { return entryCount; }
    }

    // =========================================================================
    // 3. SQL Lexer & Recursive-Descent Parser + AST
    // =========================================================================

    enum TokenType {
        IDENT, INT_LIT, DOUBLE_LIT, STRING_LIT,
        SELECT, FROM, WHERE, INNER, JOIN, ON, AS,
        GROUP, BY, ORDER, ASC, DESC, LIMIT,
        CREATE, TABLE, INDEX, UNIQUE, PRIMARY, KEY,
        INSERT, INTO, VALUES, UPDATE, SET, DELETE,
        EXPLAIN, BEGIN, COMMIT, ROLLBACK,
        AND, OR, NOT, IS, NULL, TRUE, FALSE,
        LPAREN, RPAREN, COMMA, DOT, SEMICOLON,
        STAR, PLUS, MINUS, SLASH,
        EQ, NEQ, LT, LTE, GT, GTE,
        EOF
    }

    record Token(TokenType type, String text, int pos) {}

    static final class Lexer {
        private static final Map<String, TokenType> KEYWORDS = Map.ofEntries(
            Map.entry("SELECT", TokenType.SELECT),
            Map.entry("FROM", TokenType.FROM),
            Map.entry("WHERE", TokenType.WHERE),
            Map.entry("INNER", TokenType.INNER),
            Map.entry("JOIN", TokenType.JOIN),
            Map.entry("ON", TokenType.ON),
            Map.entry("AS", TokenType.AS),
            Map.entry("GROUP", TokenType.GROUP),
            Map.entry("BY", TokenType.BY),
            Map.entry("ORDER", TokenType.ORDER),
            Map.entry("ASC", TokenType.ASC),
            Map.entry("DESC", TokenType.DESC),
            Map.entry("LIMIT", TokenType.LIMIT),
            Map.entry("CREATE", TokenType.CREATE),
            Map.entry("TABLE", TokenType.TABLE),
            Map.entry("INDEX", TokenType.INDEX),
            Map.entry("UNIQUE", TokenType.UNIQUE),
            Map.entry("PRIMARY", TokenType.PRIMARY),
            Map.entry("KEY", TokenType.KEY),
            Map.entry("INSERT", TokenType.INSERT),
            Map.entry("INTO", TokenType.INTO),
            Map.entry("VALUES", TokenType.VALUES),
            Map.entry("UPDATE", TokenType.UPDATE),
            Map.entry("SET", TokenType.SET),
            Map.entry("DELETE", TokenType.DELETE),
            Map.entry("EXPLAIN", TokenType.EXPLAIN),
            Map.entry("BEGIN", TokenType.BEGIN),
            Map.entry("COMMIT", TokenType.COMMIT),
            Map.entry("ROLLBACK", TokenType.ROLLBACK),
            Map.entry("AND", TokenType.AND),
            Map.entry("OR", TokenType.OR),
            Map.entry("NOT", TokenType.NOT),
            Map.entry("IS", TokenType.IS),
            Map.entry("NULL", TokenType.NULL),
            Map.entry("TRUE", TokenType.TRUE),
            Map.entry("FALSE", TokenType.FALSE)
        );

        private final String src;
        private int pos = 0;

        Lexer(String src) { this.src = src; }

        List<Token> tokenize() {
            List<Token> tokens = new ArrayList<>();
            int n = src.length();
            while (pos < n) {
                char c = src.charAt(pos);
                if (Character.isWhitespace(c)) {
                    pos++;
                    continue;
                }
                if (c == '-' && pos + 1 < n && src.charAt(pos + 1) == '-') {
                    while (pos < n && src.charAt(pos) != '\n') pos++;
                    continue;
                }
                int start = pos;
                switch (c) {
                    case '(' -> { tokens.add(new Token(TokenType.LPAREN, "(", start)); pos++; }
                    case ')' -> { tokens.add(new Token(TokenType.RPAREN, ")", start)); pos++; }
                    case ',' -> { tokens.add(new Token(TokenType.COMMA, ",", start)); pos++; }
                    case '.' -> { tokens.add(new Token(TokenType.DOT, ".", start)); pos++; }
                    case ';' -> { tokens.add(new Token(TokenType.SEMICOLON, ";", start)); pos++; }
                    case '*' -> { tokens.add(new Token(TokenType.STAR, "*", start)); pos++; }
                    case '+' -> { tokens.add(new Token(TokenType.PLUS, "+", start)); pos++; }
                    case '-' -> { tokens.add(new Token(TokenType.MINUS, "-", start)); pos++; }
                    case '/' -> { tokens.add(new Token(TokenType.SLASH, "/", start)); pos++; }
                    case '=' -> { tokens.add(new Token(TokenType.EQ, "=", start)); pos++; }
                    case '!' -> {
                        if (pos + 1 < n && src.charAt(pos + 1) == '=') {
                            tokens.add(new Token(TokenType.NEQ, "!=", start));
                            pos += 2;
                        } else {
                            throw new SqlException("Unexpected '!' at pos " + start);
                        }
                    }
                    case '<' -> {
                        if (pos + 1 < n && src.charAt(pos + 1) == '=') {
                            tokens.add(new Token(TokenType.LTE, "<=", start));
                            pos += 2;
                        } else if (pos + 1 < n && src.charAt(pos + 1) == '>') {
                            tokens.add(new Token(TokenType.NEQ, "<>", start));
                            pos += 2;
                        } else {
                            tokens.add(new Token(TokenType.LT, "<", start));
                            pos++;
                        }
                    }
                    case '>' -> {
                        if (pos + 1 < n && src.charAt(pos + 1) == '=') {
                            tokens.add(new Token(TokenType.GTE, ">=", start));
                            pos += 2;
                        } else {
                            tokens.add(new Token(TokenType.GT, ">", start));
                            pos++;
                        }
                    }
                    case '\'' -> {
                        pos++;
                        StringBuilder sb = new StringBuilder();
                        while (pos < n) {
                            char ch = src.charAt(pos);
                            if (ch == '\'') {
                                if (pos + 1 < n && src.charAt(pos + 1) == '\'') {
                                    sb.append('\'');
                                    pos += 2;
                                } else {
                                    pos++;
                                    break;
                                }
                            } else {
                                sb.append(ch);
                                pos++;
                            }
                        }
                        tokens.add(new Token(TokenType.STRING_LIT, sb.toString(), start));
                    }
                    default -> {
                        if (Character.isDigit(c)) {
                            boolean isDouble = false;
                            while (pos < n && Character.isDigit(src.charAt(pos))) pos++;
                            if (pos < n && src.charAt(pos) == '.' && pos + 1 < n && Character.isDigit(src.charAt(pos + 1))) {
                                isDouble = true;
                                pos++;
                                while (pos < n && Character.isDigit(src.charAt(pos))) pos++;
                            }
                            String num = src.substring(start, pos);
                            tokens.add(new Token(isDouble ? TokenType.DOUBLE_LIT : TokenType.INT_LIT, num, start));
                        } else if (Character.isLetter(c) || c == '_') {
                            while (pos < n && (Character.isLetterOrDigit(src.charAt(pos)) || src.charAt(pos) == '_')) {
                                pos++;
                            }
                            String word = src.substring(start, pos);
                            TokenType kw = KEYWORDS.get(word.toUpperCase(Locale.ROOT));
                            tokens.add(new Token(kw != null ? kw : TokenType.IDENT, word, start));
                        } else {
                            throw new SqlException("Unexpected character '" + c + "' at pos " + start);
                        }
                    }
                }
            }
            tokens.add(new Token(TokenType.EOF, "", pos));
            return tokens;
        }
    }

    // --- AST Definitions ---

    sealed interface Stmt permits CreateTableStmt, CreateIndexStmt, InsertStmt, UpdateStmt,
            DeleteStmt, SelectStmt, ExplainStmt, TxStmt {}

    record ColumnDef(String name, DataType type, boolean primaryKey) {}
    record CreateTableStmt(String tableName, List<ColumnDef> columns) implements Stmt {}
    record CreateIndexStmt(String indexName, String tableName, String columnName, boolean unique) implements Stmt {}
    record InsertStmt(String tableName, List<String> columns, List<List<Expr>> rows) implements Stmt {}
    record SetClause(String column, Expr value) {}
    record UpdateStmt(String tableName, List<SetClause> sets, Expr where) implements Stmt {}
    record DeleteStmt(String tableName, Expr where) implements Stmt {}
    record TableRef(String tableName, String alias) {
        String effectiveName() { return alias != null ? alias : tableName; }
    }
    record JoinClause(TableRef right, Expr onCondition) {}
    record SelectItem(Expr expr, String alias, boolean isStar) {}
    record OrderByItem(Expr expr, boolean ascending) {}
    record SelectStmt(
        List<SelectItem> projections,
        TableRef from,
        List<JoinClause> joins,
        Expr where,
        List<Expr> groupBy,
        List<OrderByItem> orderBy,
        Integer limit
    ) implements Stmt {}
    record ExplainStmt(SelectStmt query) implements Stmt {}
    enum TxOp { BEGIN, COMMIT, ROLLBACK }
    record TxStmt(TxOp op) implements Stmt {}

    sealed interface Expr permits LiteralExpr, ColumnExpr, BinaryExpr, UnaryExpr, IsNullExpr, AggExpr {}
    record LiteralExpr(Object value) implements Expr {
        @Override public String toString() {
            if (value instanceof String s) return "'" + s + "'";
            return String.valueOf(value);
        }
    }
    record ColumnExpr(String qualifier, String column) implements Expr {
        @Override public String toString() {
            return qualifier != null ? qualifier + "." + column : column;
        }
    }
    record BinaryExpr(String op, Expr left, Expr right) implements Expr {
        @Override public String toString() { return "(" + left + " " + op + " " + right + ")"; }
    }
    record UnaryExpr(String op, Expr expr) implements Expr {
        @Override public String toString() { return op + "(" + expr + ")"; }
    }
    record IsNullExpr(Expr expr, boolean negated) implements Expr {
        @Override public String toString() { return expr + (negated ? " IS NOT NULL" : " IS NULL"); }
    }
    record AggExpr(String func, Expr arg, boolean star) implements Expr {
        @Override public String toString() {
            return func + "(" + (star ? "*" : arg) + ")";
        }
    }

    static final class Parser {
        private final List<Token> tokens;
        private int idx = 0;

        Parser(List<Token> tokens) { this.tokens = tokens; }

        private Token peek() { return tokens.get(idx); }
        private Token peek(int offset) {
            return idx + offset < tokens.size() ? tokens.get(idx + offset) : tokens.get(tokens.size() - 1);
        }
        private Token advance() { return tokens.get(idx++); }
        private boolean match(TokenType type) {
            if (peek().type() == type) { advance(); return true; }
            return false;
        }
        private Token expect(TokenType type) {
            Token t = peek();
            if (t.type() != type) {
                throw new SqlException("Expected " + type + " but got " + t.type() + " ('" + t.text() + "') at pos " + t.pos());
            }
            return advance();
        }
        private String expectIdent() {
            return expect(TokenType.IDENT).text();
        }

        Stmt parseStatement() {
            Stmt s = switch (peek().type()) {
                case CREATE -> parseCreate();
                case INSERT -> parseInsert();
                case UPDATE -> parseUpdate();
                case DELETE -> parseDelete();
                case SELECT -> parseSelect();
                case EXPLAIN -> { advance(); yield new ExplainStmt(parseSelect()); }
                case BEGIN -> { advance(); yield new TxStmt(TxOp.BEGIN); }
                case COMMIT -> { advance(); yield new TxStmt(TxOp.COMMIT); }
                case ROLLBACK -> { advance(); yield new TxStmt(TxOp.ROLLBACK); }
                default -> throw new SqlException("Unexpected token: " + peek().text());
            };
            match(TokenType.SEMICOLON);
            if (peek().type() != TokenType.EOF) {
                throw new SqlException("Unexpected trailing token: " + peek().text());
            }
            return s;
        }

        private Stmt parseCreate() {
            expect(TokenType.CREATE);
            if (match(TokenType.TABLE)) {
                String name = expectIdent();
                expect(TokenType.LPAREN);
                List<ColumnDef> cols = new ArrayList<>();
                do {
                    String colName = expectIdent();
                    DataType dt = DataType.parse(expectIdent());
                    boolean pk = false;
                    if (match(TokenType.PRIMARY)) {
                        expect(TokenType.KEY);
                        pk = true;
                    }
                    cols.add(new ColumnDef(colName, dt, pk));
                } while (match(TokenType.COMMA));
                expect(TokenType.RPAREN);
                return new CreateTableStmt(name, cols);
            }
            boolean unique = match(TokenType.UNIQUE);
            expect(TokenType.INDEX);
            String idxName = expectIdent();
            expect(TokenType.ON);
            String tblName = expectIdent();
            expect(TokenType.LPAREN);
            String colName = expectIdent();
            expect(TokenType.RPAREN);
            return new CreateIndexStmt(idxName, tblName, colName, unique);
        }

        private InsertStmt parseInsert() {
            expect(TokenType.INSERT);
            expect(TokenType.INTO);
            String table = expectIdent();
            List<String> cols = null;
            if (match(TokenType.LPAREN)) {
                cols = new ArrayList<>();
                do { cols.add(expectIdent()); } while (match(TokenType.COMMA));
                expect(TokenType.RPAREN);
            }
            expect(TokenType.VALUES);
            List<List<Expr>> rows = new ArrayList<>();
            do {
                expect(TokenType.LPAREN);
                List<Expr> vals = new ArrayList<>();
                do { vals.add(parseExpr()); } while (match(TokenType.COMMA));
                expect(TokenType.RPAREN);
                rows.add(vals);
            } while (match(TokenType.COMMA));
            return new InsertStmt(table, cols, rows);
        }

        private UpdateStmt parseUpdate() {
            expect(TokenType.UPDATE);
            String table = expectIdent();
            expect(TokenType.SET);
            List<SetClause> sets = new ArrayList<>();
            do {
                String col = expectIdent();
                expect(TokenType.EQ);
                Expr val = parseExpr();
                sets.add(new SetClause(col, val));
            } while (match(TokenType.COMMA));
            Expr where = match(TokenType.WHERE) ? parseExpr() : null;
            return new UpdateStmt(table, sets, where);
        }

        private DeleteStmt parseDelete() {
            expect(TokenType.DELETE);
            expect(TokenType.FROM);
            String table = expectIdent();
            Expr where = match(TokenType.WHERE) ? parseExpr() : null;
            return new DeleteStmt(table, where);
        }

        private SelectStmt parseSelect() {
            expect(TokenType.SELECT);
            List<SelectItem> items = new ArrayList<>();
            do {
                if (match(TokenType.STAR)) {
                    items.add(new SelectItem(null, null, true));
                } else {
                    Expr e = parseExpr();
                    String alias = null;
                    if (match(TokenType.AS)) {
                        alias = expectIdent();
                    } else if (peek().type() == TokenType.IDENT) {
                        alias = advance().text();
                    }
                    items.add(new SelectItem(e, alias, false));
                }
            } while (match(TokenType.COMMA));

            expect(TokenType.FROM);
            TableRef from = parseTableRef();

            List<JoinClause> joins = new ArrayList<>();
            while (peek().type() == TokenType.INNER || peek().type() == TokenType.JOIN) {
                match(TokenType.INNER);
                expect(TokenType.JOIN);
                TableRef right = parseTableRef();
                expect(TokenType.ON);
                Expr on = parseExpr();
                joins.add(new JoinClause(right, on));
            }

            Expr where = match(TokenType.WHERE) ? parseExpr() : null;

            List<Expr> groupBy = new ArrayList<>();
            if (match(TokenType.GROUP)) {
                expect(TokenType.BY);
                do { groupBy.add(parseExpr()); } while (match(TokenType.COMMA));
            }

            List<OrderByItem> orderBy = new ArrayList<>();
            if (match(TokenType.ORDER)) {
                expect(TokenType.BY);
                do {
                    Expr e = parseExpr();
                    boolean asc = true;
                    if (match(TokenType.ASC)) {
                        asc = true;
                    } else if (match(TokenType.DESC)) {
                        asc = false;
                    }
                    orderBy.add(new OrderByItem(e, asc));
                } while (match(TokenType.COMMA));
            }

            Integer limit = null;
            if (match(TokenType.LIMIT)) {
                limit = Integer.parseInt(expect(TokenType.INT_LIT).text());
            }

            return new SelectStmt(items, from, joins, where, groupBy, orderBy, limit);
        }

        private TableRef parseTableRef() {
            String name = expectIdent();
            String alias = null;
            if (match(TokenType.AS)) {
                alias = expectIdent();
            } else if (peek().type() == TokenType.IDENT) {
                alias = advance().text();
            }
            return new TableRef(name, alias);
        }

        private Expr parseExpr() { return parseOr(); }

        private Expr parseOr() {
            Expr left = parseAnd();
            while (match(TokenType.OR)) {
                left = new BinaryExpr("OR", left, parseAnd());
            }
            return left;
        }

        private Expr parseAnd() {
            Expr left = parseNot();
            while (match(TokenType.AND)) {
                left = new BinaryExpr("AND", left, parseNot());
            }
            return left;
        }

        private Expr parseNot() {
            if (match(TokenType.NOT)) {
                return new UnaryExpr("NOT", parseNot());
            }
            return parseComparison();
        }

        private Expr parseComparison() {
            Expr left = parseAdditive();
            if (match(TokenType.IS)) {
                boolean neg = match(TokenType.NOT);
                expect(TokenType.NULL);
                return new IsNullExpr(left, neg);
            }
            String op = switch (peek().type()) {
                case EQ -> "=";
                case NEQ -> "!=";
                case LT -> "<";
                case LTE -> "<=";
                case GT -> ">";
                case GTE -> ">=";
                default -> null;
            };
            if (op != null) {
                advance();
                return new BinaryExpr(op, left, parseAdditive());
            }
            return left;
        }

        private Expr parseAdditive() {
            Expr left = parseMultiplicative();
            while (peek().type() == TokenType.PLUS || peek().type() == TokenType.MINUS) {
                String op = advance().text();
                left = new BinaryExpr(op, left, parseMultiplicative());
            }
            return left;
        }

        private Expr parseMultiplicative() {
            Expr left = parsePrimary();
            while (peek().type() == TokenType.STAR || peek().type() == TokenType.SLASH) {
                String op = advance().text();
                left = new BinaryExpr(op, left, parsePrimary());
            }
            return left;
        }

        private Expr parsePrimary() {
            Token t = peek();
            return switch (t.type()) {
                case INT_LIT -> { advance(); yield new LiteralExpr(Long.parseLong(t.text())); }
                case DOUBLE_LIT -> { advance(); yield new LiteralExpr(Double.parseDouble(t.text())); }
                case STRING_LIT -> { advance(); yield new LiteralExpr(t.text()); }
                case TRUE -> { advance(); yield new LiteralExpr(Boolean.TRUE); }
                case FALSE -> { advance(); yield new LiteralExpr(Boolean.FALSE); }
                case NULL -> { advance(); yield new LiteralExpr(null); }
                case MINUS -> { advance(); yield new UnaryExpr("-", parsePrimary()); }
                case LPAREN -> {
                    advance();
                    Expr e = parseExpr();
                    expect(TokenType.RPAREN);
                    yield e;
                }
                case IDENT -> {
                    String name = advance().text();
                    String upper = name.toUpperCase(Locale.ROOT);
                    if (peek().type() == TokenType.LPAREN
                            && (upper.equals("COUNT") || upper.equals("SUM") || upper.equals("AVG")
                            || upper.equals("MIN") || upper.equals("MAX"))) {
                        advance();
                        if (match(TokenType.STAR)) {
                            expect(TokenType.RPAREN);
                            yield new AggExpr(upper, null, true);
                        }
                        Expr arg = parseExpr();
                        expect(TokenType.RPAREN);
                        yield new AggExpr(upper, arg, false);
                    }
                    if (match(TokenType.DOT)) {
                        String col = expectIdent();
                        yield new ColumnExpr(name, col);
                    }
                    yield new ColumnExpr(null, name);
                }
                default -> throw new SqlException("Unexpected expression token: " + t.text() + " at pos " + t.pos());
            };
        }
    }

    // =========================================================================
    // 4. Storage Layer, MVCC Version Chains, and SSI Transaction Manager
    // =========================================================================

    static final class RowVersion {
        final long xmin;
        volatile long xmax; // 0 if live; > 0 if deleted/superseded by tx `xmax`
        final Object[] values;

        RowVersion(long xmin, Object[] values) {
            this.xmin = xmin;
            this.xmax = 0L;
            this.values = values;
        }
    }

    static final class RowSlot {
        final long rowId;
        final List<RowVersion> versions = new ArrayList<>(2);

        RowSlot(long rowId) {
            this.rowId = rowId;
        }
    }

    record IndexMeta(String name, String tableName, String columnName, int columnIndex,
                     boolean unique, BPlusTree<SqlValue, Long> tree) {}

    static final class Table {
        final String name;
        final List<ColumnDef> columns;
        final Map<String, Integer> colIndexMap = new HashMap<>();
        final Map<Long, RowSlot> rows = new LinkedHashMap<>();
        final AtomicLong nextRowId = new AtomicLong(1);
        final Map<String, IndexMeta> indexes = new LinkedHashMap<>();

        Table(String name, List<ColumnDef> columns) {
            this.name = name;
            this.columns = List.copyOf(columns);
            for (int i = 0; i < columns.size(); i++) {
                colIndexMap.put(columns.get(i).name().toLowerCase(Locale.ROOT), i);
            }
        }

        int columnIndex(String colName) {
            Integer idx = colIndexMap.get(colName.toLowerCase(Locale.ROOT));
            if (idx == null) {
                throw new SqlException("Unknown column '" + colName + "' on table '" + name + "'");
            }
            return idx;
        }

        IndexMeta findIndexOnColumn(String colName) {
            String lc = colName.toLowerCase(Locale.ROOT);
            for (IndexMeta idx : indexes.values()) {
                if (idx.columnName().toLowerCase(Locale.ROOT).equals(lc)) {
                    return idx;
                }
            }
            return null;
        }
    }

    enum TxStatus { ACTIVE, COMMITTED, ABORTED }

    record Snapshot(long txId, long xmaxBound, Set<Long> activeTxIds) {}

    /** SIREAD predicate lock recorded during table/index scans for phantom & write-skew detection. */
    record PredicateLock(
        String tableName,
        Integer columnIndex, // null for whole-table scan
        SqlValue low,
        boolean lowInclusive,
        SqlValue high,
        boolean highInclusive
    ) {
        boolean matchesRow(Object[] values) {
            if (columnIndex == null) return true;
            Object v = values[columnIndex];
            if (v == null) return false;
            SqlValue sv = new SqlValue(v);
            if (low != null) {
                int c = sv.compareTo(low);
                if (c < 0 || (c == 0 && !lowInclusive)) return false;
            }
            if (high != null) {
                int c = sv.compareTo(high);
                if (c > 0 || (c == 0 && !highInclusive)) return false;
            }
            return true;
        }
    }

    record RowLockKey(String tableName, long rowId) {}

    record WriteAction(Table table, RowSlot slot, RowVersion created, RowVersion deleted) {}

    public static final class Transaction {
        final long id;
        final long startSeq;
        volatile long commitSeq = Long.MAX_VALUE;
        volatile TxStatus status = TxStatus.ACTIVE;
        final Snapshot snapshot;

        final List<WriteAction> writeLog = new ArrayList<>();
        final Set<RowLockKey> sireadRows = new HashSet<>();
        final List<PredicateLock> sireadPredicates = new ArrayList<>();

        /** rw-antidependencies: `Tr --rw--> this` (Tr read a version overwritten/created by this). */
        final Set<Long> inConflicts = new HashSet<>();
        /** rw-antidependencies: `this --rw--> Tw` (this read a version overwritten/created by Tw). */
        final Set<Long> outConflicts = new HashSet<>();

        Transaction(long id, long startSeq, Snapshot snapshot) {
            this.id = id;
            this.startSeq = startSeq;
            this.snapshot = snapshot;
        }

        public long id() { return id; }
    }

    static final class TransactionManager {
        private long nextTxId = 1;
        private long globalSeq = 1;
        private final Map<Long, Transaction> transactions = new HashMap<>();
        private final Set<Long> activeTxIds = new HashSet<>();

        synchronized Transaction begin() {
            long txId = nextTxId++;
            long startSeq = globalSeq;
            Snapshot snap = new Snapshot(txId, nextTxId, new HashSet<>(activeTxIds));
            Transaction tx = new Transaction(txId, startSeq, snap);
            transactions.put(txId, tx);
            activeTxIds.add(txId);
            return tx;
        }

        synchronized TxStatus statusOf(long txId) {
            if (txId == 0) return TxStatus.ABORTED;
            Transaction tx = transactions.get(txId);
            return tx != null ? tx.status : TxStatus.ABORTED;
        }

        synchronized boolean isCommittedBeforeSnapshot(long writerTxId, Snapshot snap) {
            if (writerTxId == 0) return false;
            if (writerTxId >= snap.xmaxBound()) return false;
            if (snap.activeTxIds().contains(writerTxId)) return false;
            return statusOf(writerTxId) == TxStatus.COMMITTED;
        }

        /** MVCC Snapshot Visibility check for a single RowVersion. */
        synchronized boolean isVisible(RowVersion v, Transaction tx) {
            boolean createdVisible = (v.xmin == tx.id)
                    || isCommittedBeforeSnapshot(v.xmin, tx.snapshot);
            if (!createdVisible) return false;

            if (v.xmax == 0) return true;
            if (v.xmax == tx.id) return false;
            return !isCommittedBeforeSnapshot(v.xmax, tx.snapshot);
        }

        /** True if `other` overlaps concurrently with `tx` (active or committed after `tx` started). */
        private boolean isConcurrentWith(Transaction other, Transaction tx) {
            if (other.id == tx.id || other.status == TxStatus.ABORTED) return false;
            if (other.status == TxStatus.ACTIVE) return true;
            // `other` is COMMITTED: concurrent iff `other` committed after `tx` took its snapshot!
            return other.commitSeq > tx.startSeq;
        }

        /** Records SIREAD row lock and rw-antidependencies against concurrent versions in `slot`. */
        synchronized void recordRowRead(Transaction reader, String tableName, RowSlot slot) {
            reader.sireadRows.add(new RowLockKey(tableName, slot.rowId));
            // Check if any concurrent transaction created or deleted a version in this slot
            // that is NOT visible to `reader` -> `reader --rw--> writer`.
            for (RowVersion v : slot.versions) {
                if (v.xmin != reader.id && !isCommittedBeforeSnapshot(v.xmin, reader.snapshot)) {
                    Transaction writer = transactions.get(v.xmin);
                    if (writer != null && isConcurrentWith(writer, reader)) {
                        addRwConflict(reader, writer);
                    }
                }
                if (v.xmax != 0 && v.xmax != reader.id && !isCommittedBeforeSnapshot(v.xmax, reader.snapshot)) {
                    Transaction deleter = transactions.get(v.xmax);
                    if (deleter != null && isConcurrentWith(deleter, reader)) {
                        addRwConflict(reader, deleter);
                    }
                }
            }
        }

        synchronized void recordPredicateRead(Transaction reader, PredicateLock lock) {
            reader.sireadPredicates.add(lock);
        }

        /**
         * First-Committer-Wins check before modifying/deleting `targetVersion`.
         * Also checks for any newer committed/active version in the same `RowSlot`.
         */
        synchronized void checkWriteWriteConflict(Transaction writer, RowSlot slot, RowVersion targetVersion) {
            if (targetVersion.xmax != 0 && targetVersion.xmax != writer.id) {
                TxStatus otherStatus = statusOf(targetVersion.xmax);
                if (otherStatus != TxStatus.ABORTED) {
                    rollback(writer);
                    throw new SerializationException(
                        "Write-write conflict (First-Committer-Wins) on row " + slot.rowId
                        + " between tx " + writer.id + " and tx " + targetVersion.xmax
                        + " (" + otherStatus + ")"
                    );
                }
            }
            // Check if a concurrent transaction already created a newer non-aborted version.
            for (RowVersion v : slot.versions) {
                if (v != targetVersion && v.xmin != writer.id
                        && !isCommittedBeforeSnapshot(v.xmin, writer.snapshot)
                        && statusOf(v.xmin) != TxStatus.ABORTED) {
                    rollback(writer);
                    throw new SerializationException(
                        "Write-write conflict (First-Committer-Wins) on row " + slot.rowId
                        + " with concurrent tx " + v.xmin
                    );
                }
            }
        }

        /**
         * Checks all concurrent transactions' SIREAD row &amp; predicate locks against `writer`'s
         * modification of `(tableName, rowId)` with `oldVals` / `newVals`, adding rw-edges
         * `reader --rw--> writer`.
         */
        synchronized void recordWriteConflicts(Transaction writer, String tableName, long rowId,
                                               Object[] oldVals, Object[] newVals) {
            RowLockKey key = new RowLockKey(tableName, rowId);
            for (Transaction other : transactions.values()) {
                if (!isConcurrentWith(other, writer)) continue;
                boolean overlaps = other.sireadRows.contains(key);
                if (!overlaps) {
                    for (PredicateLock pl : other.sireadPredicates) {
                        if (!pl.tableName().equals(tableName)) continue;
                        if ((oldVals != null && pl.matchesRow(oldVals))
                                || (newVals != null && pl.matchesRow(newVals))) {
                            overlaps = true;
                            break;
                        }
                    }
                }
                if (overlaps) {
                    addRwConflict(other, writer);
                }
            }
        }

        private void addRwConflict(Transaction reader, Transaction writer) {
            if (reader.id == writer.id) return;
            reader.outConflicts.add(writer.id);
            writer.inConflicts.add(reader.id);
        }

        /**
         * Cahill's Serializable Snapshot Isolation (SSI) dangerous-structure check on COMMIT.
         * Aborts `tx` if committing `tx` would complete a dangerous structure
         * `T1 --rw--> T2 --rw--> T3` (including 2-cycles `T1 --rw--> T2 --rw--> T1`)
         * involving an already-committed transaction.
         */
        synchronized void commit(Transaction tx) {
            if (tx.status != TxStatus.ACTIVE) {
                throw new SqlException("Transaction " + tx.id + " is not active (" + tx.status + ")");
            }

            // Rule 1: `tx` is the pivot (T2) with non-aborted T1 --rw--> tx --rw--> T3 (committed).
            if (hasNonAborted(tx.inConflicts) && hasCommitted(tx.outConflicts)) {
                rollback(tx);
                throw new SerializationException(
                    "SSI Write Skew detected (dangerous structure pivot tx=" + tx.id
                    + ", in=" + tx.inConflicts + ", out=" + tx.outConflicts + ")"
                );
            }

            // Rule 2: `tx` is T3 with T1 (non-aborted) --rw--> T2 (committed) --rw--> tx.
            for (long t2Id : tx.inConflicts) {
                Transaction t2 = transactions.get(t2Id);
                if (t2 != null && t2.status == TxStatus.COMMITTED && hasNonAborted(t2.inConflicts)) {
                    rollback(tx);
                    throw new SerializationException(
                        "SSI Write Skew detected (T1 --rw--> committed T2=" + t2Id
                        + " --rw--> tx=" + tx.id + ")"
                    );
                }
            }

            // Rule 3: `tx` is T1 with tx --rw--> T2 (committed) --rw--> T3 (committed).
            for (long t2Id : tx.outConflicts) {
                Transaction t2 = transactions.get(t2Id);
                if (t2 != null && t2.status == TxStatus.COMMITTED && hasCommitted(t2.outConflicts)) {
                    rollback(tx);
                    throw new SerializationException(
                        "SSI Write Skew detected (tx=" + tx.id
                        + " --rw--> committed T2=" + t2Id + " --rw--> committed T3)"
                    );
                }
            }

            tx.commitSeq = ++globalSeq;
            tx.status = TxStatus.COMMITTED;
            activeTxIds.remove(tx.id);
        }

        synchronized void rollback(Transaction tx) {
            if (tx.status != TxStatus.ACTIVE) return;
            // Undo uncommitted version marks cleanly so aborted writes leave no lingering xmax locks.
            for (int i = tx.writeLog.size() - 1; i >= 0; i--) {
                WriteAction act = tx.writeLog.get(i);
                if (act.deleted() != null && act.deleted().xmax == tx.id) {
                    act.deleted().xmax = 0;
                }
                if (act.created() != null) {
                    act.slot().versions.remove(act.created());
                }
            }
            tx.writeLog.clear();
            tx.status = TxStatus.ABORTED;
            activeTxIds.remove(tx.id);
        }

        private boolean hasNonAborted(Set<Long> ids) {
            for (long id : ids) {
                if (statusOf(id) != TxStatus.ABORTED) return true;
            }
            return false;
        }

        private boolean hasCommitted(Set<Long> ids) {
            for (long id : ids) {
                if (statusOf(id) == TxStatus.COMMITTED) return true;
            }
            return false;
        }
    }

    // =========================================================================
    // 5. Tuple, Schema, and Expression Evaluator
    // =========================================================================

    static final class Tuple {
        final Object[] values;
        final List<String> colNames; // qualified "alias.col" or plain "col"
        final Map<String, Integer> lookup;

        Tuple(Object[] values, List<String> colNames, Map<String, Integer> lookup) {
            this.values = values;
            this.colNames = colNames;
            this.lookup = lookup;
        }

        Object get(String qualifier, String column) {
            String colLc = column.toLowerCase(Locale.ROOT);
            if (qualifier != null) {
                Integer i = lookup.get(qualifier.toLowerCase(Locale.ROOT) + "." + colLc);
                if (i != null) return values[i];
                throw new SqlException("Unknown column: " + qualifier + "." + column);
            }
            Integer i = lookup.get(colLc);
            if (i != null) return values[i];
            throw new SqlException("Unknown or ambiguous column: " + column);
        }

        static Map<String, Integer> buildLookup(List<String> qualifiedCols) {
            Map<String, Integer> map = new HashMap<>();
            Map<String, Integer> unqualifiedCounts = new HashMap<>();
            for (int i = 0; i < qualifiedCols.size(); i++) {
                String q = qualifiedCols.get(i).toLowerCase(Locale.ROOT);
                map.put(q, i);
                int dot = q.indexOf('.');
                String plain = (dot >= 0) ? q.substring(dot + 1) : q;
                unqualifiedCounts.merge(plain, 1, Integer::sum);
                map.putIfAbsent(plain, i);
            }
            for (Map.Entry<String, Integer> e : unqualifiedCounts.entrySet()) {
                if (e.getValue() > 1) {
                    map.remove(e.getKey()); // ambiguous without qualifier
                }
            }
            return map;
        }
    }

    static Object evalExpr(Expr expr, Tuple tuple) {
        if (expr instanceof LiteralExpr lit) {
            return lit.value();
        }
        if (expr instanceof ColumnExpr col) {
            return tuple.get(col.qualifier(), col.column());
        }
        if (expr instanceof IsNullExpr isNull) {
            Object v = evalExpr(isNull.expr(), tuple);
            return isNull.negated() ? (v != null) : (v == null);
        }
        if (expr instanceof UnaryExpr u) {
            Object v = evalExpr(u.expr(), tuple);
            return switch (u.op()) {
                case "NOT" -> v == null ? Boolean.FALSE : !isTruthy(v);
                case "-" -> {
                    if (v instanceof Long l) yield -l;
                    if (v instanceof Double d) yield -d;
                    throw new SqlException("Cannot negate " + v);
                }
                default -> throw new SqlException("Unknown unary op: " + u.op());
            };
        }
        if (expr instanceof BinaryExpr b) {
            if (b.op().equals("AND")) {
                return isTruthy(evalExpr(b.left(), tuple)) && isTruthy(evalExpr(b.right(), tuple));
            }
            if (b.op().equals("OR")) {
                return isTruthy(evalExpr(b.left(), tuple)) || isTruthy(evalExpr(b.right(), tuple));
            }
            Object l = evalExpr(b.left(), tuple);
            Object r = evalExpr(b.right(), tuple);
            return switch (b.op()) {
                case "=" -> (l != null && r != null) && compareValues(l, r) == 0;
                case "!=" -> (l != null && r != null) && compareValues(l, r) != 0;
                case "<" -> (l != null && r != null) && compareValues(l, r) < 0;
                case "<=" -> (l != null && r != null) && compareValues(l, r) <= 0;
                case ">" -> (l != null && r != null) && compareValues(l, r) > 0;
                case ">=" -> (l != null && r != null) && compareValues(l, r) >= 0;
                case "+", "-", "*", "/" -> evalArith(b.op(), l, r);
                default -> throw new SqlException("Unknown binary op: " + b.op());
            };
        }
        if (expr instanceof AggExpr agg) {
            // Post-aggregation lookup by canonical aggregate expression key.
            Integer i = tuple.lookup.get(agg.toString().toLowerCase(Locale.ROOT));
            if (i != null) return tuple.values[i];
            throw new SqlException("Aggregate " + agg + " evaluated outside aggregation context");
        }
        throw new SqlException("Unsupported expr: " + expr);
    }

    private static Object evalArith(String op, Object l, Object r) {
        if (l == null || r == null) return null;
        if (l instanceof Long la && r instanceof Long lb) {
            return switch (op) {
                case "+" -> la + lb;
                case "-" -> la - lb;
                case "*" -> la * lb;
                case "/" -> lb == 0 ? null : la / lb;
                default -> throw new SqlException("Bad arith op: " + op);
            };
        }
        double da = ((Number) l).doubleValue();
        double db = ((Number) r).doubleValue();
        return switch (op) {
            case "+" -> da + db;
            case "-" -> da - db;
            case "*" -> da * db;
            case "/" -> db == 0.0 ? null : da / db;
            default -> throw new SqlException("Bad arith op: " + op);
        };
    }

    // =========================================================================
    // 6. Volcano Iterator Execution Operators
    // =========================================================================

    interface Operator {
        void open();
        Tuple next();
        void close();
        List<String> outputColumns();
        double estimatedRows();
        double estimatedCost();
        String explain(int indent);
    }

    private static String pad(int indent) {
        return "  ".repeat(Math.max(0, indent));
    }

    static final class SeqScanOperator implements Operator {
        private final Table table;
        private final String alias;
        private final Transaction tx;
        private final TransactionManager txMgr;
        private final List<String> outCols;
        private final Map<String, Integer> lookup;
        private final double estRows;
        private final double estCost;
        private Iterator<RowSlot> iter;

        SeqScanOperator(Table table, String alias, Transaction tx, TransactionManager txMgr) {
            this.table = table;
            this.alias = alias;
            this.tx = tx;
            this.txMgr = txMgr;
            this.outCols = table.columns.stream()
                    .map(c -> alias + "." + c.name())
                    .toList();
            this.lookup = Tuple.buildLookup(outCols);
            this.estRows = Math.max(1.0, table.rows.size());
            this.estCost = estRows * 1.0;
        }

        @Override
        public void open() {
            // Acquire table-level SIREAD predicate lock for SSI phantom/write-skew tracking.
            txMgr.recordPredicateRead(tx, new PredicateLock(table.name, null, null, true, null, true));
            this.iter = new ArrayList<>(table.rows.values()).iterator();
        }

        @Override
        public Tuple next() {
            while (iter.hasNext()) {
                RowSlot slot = iter.next();
                txMgr.recordRowRead(tx, table.name, slot);
                RowVersion vis = findVisibleVersion(slot, tx, txMgr);
                if (vis != null) {
                    return new Tuple(vis.values, outCols, lookup);
                }
            }
            return null;
        }

        @Override public void close() { iter = null; }
        @Override public List<String> outputColumns() { return outCols; }
        @Override public double estimatedRows() { return estRows; }
        @Override public double estimatedCost() { return estCost; }

        @Override
        public String explain(int indent) {
            return String.format(Locale.ROOT, "%sSeqScan(table=%s as %s) [est_rows=%.1f, est_cost=%.1f]",
                    pad(indent), table.name, alias, estRows, estCost);
        }
    }

    static final class IndexScanOperator implements Operator {
        private final Table table;
        private final String alias;
        private final IndexMeta index;
        private final SqlValue low;
        private final boolean lowInc;
        private final SqlValue high;
        private final boolean highInc;
        private final Transaction tx;
        private final TransactionManager txMgr;
        private final List<String> outCols;
        private final Map<String, Integer> lookup;
        private final double estRows;
        private final double estCost;
        private Iterator<Long> rowIdIter;

        IndexScanOperator(Table table, String alias, IndexMeta index,
                          SqlValue low, boolean lowInc, SqlValue high, boolean highInc,
                          double estRows, double estCost,
                          Transaction tx, TransactionManager txMgr) {
            this.table = table;
            this.alias = alias;
            this.index = index;
            this.low = low;
            this.lowInc = lowInc;
            this.high = high;
            this.highInc = highInc;
            this.estRows = estRows;
            this.estCost = estCost;
            this.tx = tx;
            this.txMgr = txMgr;
            this.outCols = table.columns.stream()
                    .map(c -> alias + "." + c.name())
                    .toList();
            this.lookup = Tuple.buildLookup(outCols);
        }

        @Override
        public void open() {
            // Acquire range SIREAD predicate lock on the indexed column for SSI.
            txMgr.recordPredicateRead(tx, new PredicateLock(
                table.name, index.columnIndex(), low, lowInc, high, highInc
            ));
            List<Long> candidateIds = index.tree().rangeScan(low, lowInc, high, highInc);
            // Deduplicate rowIds (a row updated multiple times can appear in multiple keys or buckets).
            Set<Long> uniqueIds = new HashSet<>(candidateIds);
            this.rowIdIter = uniqueIds.iterator();
        }

        @Override
        public Tuple next() {
            while (rowIdIter.hasNext()) {
                long rid = rowIdIter.next();
                RowSlot slot = table.rows.get(rid);
                if (slot == null) continue;
                txMgr.recordRowRead(tx, table.name, slot);
                RowVersion vis = findVisibleVersion(slot, tx, txMgr);
                if (vis != null && matchesBounds(vis.values[index.columnIndex()])) {
                    return new Tuple(vis.values, outCols, lookup);
                }
            }
            return null;
        }

        private boolean matchesBounds(Object raw) {
            if (raw == null) return false;
            SqlValue sv = new SqlValue(raw);
            if (low != null) {
                int c = sv.compareTo(low);
                if (c < 0 || (c == 0 && !lowInc)) return false;
            }
            if (high != null) {
                int c = sv.compareTo(high);
                if (c > 0 || (c == 0 && !highInc)) return false;
            }
            return true;
        }

        @Override public void close() { rowIdIter = null; }
        @Override public List<String> outputColumns() { return outCols; }
        @Override public double estimatedRows() { return estRows; }
        @Override public double estimatedCost() { return estCost; }

        @Override
        public String explain(int indent) {
            String loStr = low == null ? "-inf" : (lowInc ? "[" : "(") + low;
            String hiStr = high == null ? "+inf" : high + (highInc ? "]" : ")");
            return String.format(Locale.ROOT,
                    "%sIndexScan(table=%s as %s, index=%s(%s), range=%s..%s) [est_rows=%.1f, est_cost=%.1f]",
                    pad(indent), table.name, alias, index.name(), index.columnName(),
                    loStr, hiStr, estRows, estCost);
        }
    }

    static final class FilterOperator implements Operator {
        private final Operator child;
        private final Expr predicate;
        private final double estRows;
        private final double estCost;

        FilterOperator(Operator child, Expr predicate, double selectivity) {
            this.child = child;
            this.predicate = predicate;
            this.estRows = Math.max(1.0, child.estimatedRows() * selectivity);
            this.estCost = child.estimatedCost() + child.estimatedRows() * 0.1;
        }

        @Override public void open() { child.open(); }

        @Override
        public Tuple next() {
            Tuple t;
            while ((t = child.next()) != null) {
                if (isTruthy(evalExpr(predicate, t))) {
                    return t;
                }
            }
            return null;
        }

        @Override public void close() { child.close(); }
        @Override public List<String> outputColumns() { return child.outputColumns(); }
        @Override public double estimatedRows() { return estRows; }
        @Override public double estimatedCost() { return estCost; }

        @Override
        public String explain(int indent) {
            return String.format(Locale.ROOT, "%sFilter(pred=%s) [est_rows=%.1f, est_cost=%.1f]\n%s",
                    pad(indent), predicate, estRows, estCost, child.explain(indent + 1));
        }
    }

    static final class HashJoinOperator implements Operator {
        private final Operator buildSide;
        private final Operator probeSide;
        private final Expr buildKey;
        private final Expr probeKey;
        private final Expr residualCond;
        private final boolean swapped;
        private final List<String> outCols;
        private final Map<String, Integer> lookup;
        private final double estRows;
        private final double estCost;

        private Map<SqlValue, List<Tuple>> hashTable;
        private Tuple currentProbe;
        private Iterator<Tuple> matchIter;

        HashJoinOperator(Operator left, Operator right, Expr leftKey, Expr rightKey, Expr residualCond) {
            // Build hash table on the smaller estimated input!
            this.swapped = right.estimatedRows() < left.estimatedRows();
            this.buildSide = swapped ? right : left;
            this.probeSide = swapped ? left : right;
            this.buildKey = swapped ? rightKey : leftKey;
            this.probeKey = swapped ? leftKey : rightKey;
            this.residualCond = residualCond;

            List<String> cols = new ArrayList<>();
            cols.addAll(left.outputColumns());
            cols.addAll(right.outputColumns());
            this.outCols = Collections.unmodifiableList(cols);
            this.lookup = Tuple.buildLookup(outCols);
            this.estRows = Math.max(1.0, Math.min(left.estimatedRows(), right.estimatedRows()) * 1.2);
            this.estCost = left.estimatedCost() + right.estimatedCost()
                    + buildSide.estimatedRows() * 1.5 + probeSide.estimatedRows() * 1.2;
        }

        @Override
        public void open() {
            hashTable = new HashMap<>();
            buildSide.open();
            Tuple bt;
            while ((bt = buildSide.next()) != null) {
                Object kv = evalExpr(buildKey, bt);
                if (kv != null) {
                    hashTable.computeIfAbsent(new SqlValue(kv), k -> new ArrayList<>(2)).add(bt);
                }
            }
            buildSide.close();
            probeSide.open();
            currentProbe = null;
            matchIter = Collections.emptyIterator();
        }

        @Override
        public Tuple next() {
            while (true) {
                while (matchIter.hasNext()) {
                    Tuple bt = matchIter.next();
                    Tuple combined = combine(swapped ? currentProbe : bt, swapped ? bt : currentProbe);
                    if (residualCond == null || isTruthy(evalExpr(residualCond, combined))) {
                        return combined;
                    }
                }
                currentProbe = probeSide.next();
                if (currentProbe == null) return null;
                Object kv = evalExpr(probeKey, currentProbe);
                if (kv == null) {
                    matchIter = Collections.emptyIterator();
                } else {
                    List<Tuple> matches = hashTable.get(new SqlValue(kv));
                    matchIter = (matches != null) ? matches.iterator() : Collections.emptyIterator();
                }
            }
        }

        private Tuple combine(Tuple left, Tuple right) {
            Object[] vals = new Object[left.values.length + right.values.length];
            System.arraycopy(left.values, 0, vals, 0, left.values.length);
            System.arraycopy(right.values, 0, vals, left.values.length, right.values.length);
            return new Tuple(vals, outCols, lookup);
        }

        @Override
        public void close() {
            probeSide.close();
            hashTable = null;
        }

        @Override public List<String> outputColumns() { return outCols; }
        @Override public double estimatedRows() { return estRows; }
        @Override public double estimatedCost() { return estCost; }

        @Override
        public String explain(int indent) {
            String keyStr = swapped ? (probeKey + " = " + buildKey) : (buildKey + " = " + probeKey);
            String resStr = residualCond != null ? ", residual=" + residualCond : "";
            return String.format(Locale.ROOT,
                    "%sHashJoin(on=%s%s) [est_rows=%.1f, est_cost=%.1f]\n%s\n%s",
                    pad(indent), keyStr, resStr, estRows, estCost,
                    buildSide.explain(indent + 1), probeSide.explain(indent + 1));
        }
    }

    static final class NestedLoopJoinOperator implements Operator {
        private final Operator left;
        private final Operator right;
        private final Expr condition;
        private final List<String> outCols;
        private final Map<String, Integer> lookup;
        private final double estRows;
        private final double estCost;

        private List<Tuple> rightMaterialized;
        private Tuple currentLeft;
        private int rightIdx;

        NestedLoopJoinOperator(Operator left, Operator right, Expr condition) {
            this.left = left;
            this.right = right;
            this.condition = condition;
            List<String> cols = new ArrayList<>();
            cols.addAll(left.outputColumns());
            cols.addAll(right.outputColumns());
            this.outCols = Collections.unmodifiableList(cols);
            this.lookup = Tuple.buildLookup(outCols);
            this.estRows = Math.max(1.0, left.estimatedRows() * right.estimatedRows() * 0.2);
            this.estCost = left.estimatedCost() + right.estimatedCost()
                    + left.estimatedRows() * right.estimatedRows() * 0.6;
        }

        @Override
        public void open() {
            rightMaterialized = new ArrayList<>();
            right.open();
            Tuple rt;
            while ((rt = right.next()) != null) {
                rightMaterialized.add(rt);
            }
            right.close();
            left.open();
            currentLeft = left.next();
            rightIdx = 0;
        }

        @Override
        public Tuple next() {
            while (currentLeft != null) {
                while (rightIdx < rightMaterialized.size()) {
                    Tuple rt = rightMaterialized.get(rightIdx++);
                    Object[] vals = new Object[currentLeft.values.length + rt.values.length];
                    System.arraycopy(currentLeft.values, 0, vals, 0, currentLeft.values.length);
                    System.arraycopy(rt.values, 0, vals, currentLeft.values.length, rt.values.length);
                    Tuple combined = new Tuple(vals, outCols, lookup);
                    if (condition == null || isTruthy(evalExpr(condition, combined))) {
                        return combined;
                    }
                }
                currentLeft = left.next();
                rightIdx = 0;
            }
            return null;
        }

        @Override
        public void close() {
            left.close();
            rightMaterialized = null;
        }

        @Override public List<String> outputColumns() { return outCols; }
        @Override public double estimatedRows() { return estRows; }
        @Override public double estimatedCost() { return estCost; }

        @Override
        public String explain(int indent) {
            return String.format(Locale.ROOT,
                    "%sNestedLoopJoin(on=%s) [est_rows=%.1f, est_cost=%.1f]\n%s\n%s",
                    pad(indent), condition, estRows, estCost,
                    left.explain(indent + 1), right.explain(indent + 1));
        }
    }

    static final class AggregateOperator implements Operator {
        private final Operator child;
        private final List<Expr> groupBy;
        private final List<AggExpr> aggregates;
        private final List<String> outCols;
        private final Map<String, Integer> lookup;
        private final double estRows;
        private final double estCost;
        private Iterator<Tuple> resultIter;

        private static final class AggState {
            long count = 0;
            double sum = 0.0;
            boolean hasLongOnly = true;
            long longSum = 0;
            Object min = null;
            Object max = null;

            void add(AggExpr agg, Tuple t) {
                if (agg.star()) {
                    count++;
                    return;
                }
                Object val = evalExpr(agg.arg(), t);
                if (val == null) return;
                count++;
                if (val instanceof Long l) {
                    longSum += l;
                    sum += l;
                } else if (val instanceof Number n) {
                    hasLongOnly = false;
                    sum += n.doubleValue();
                }
                if (min == null || compareValues(val, min) < 0) min = val;
                if (max == null || compareValues(val, max) > 0) max = val;
            }

            Object result(String func) {
                return switch (func) {
                    case "COUNT" -> count;
                    case "SUM" -> count == 0 ? null : (hasLongOnly ? longSum : sum);
                    case "AVG" -> count == 0 ? null : (sum / count);
                    case "MIN" -> min;
                    case "MAX" -> max;
                    default -> throw new SqlException("Unknown aggregate: " + func);
                };
            }
        }

        AggregateOperator(Operator child, List<Expr> groupBy, List<AggExpr> aggregates) {
            this.child = child;
            this.groupBy = groupBy;
            this.aggregates = aggregates;
            List<String> cols = new ArrayList<>();
            for (Expr g : groupBy) cols.add(g.toString());
            for (AggExpr a : aggregates) cols.add(a.toString());
            this.outCols = Collections.unmodifiableList(cols);
            this.lookup = Tuple.buildLookup(outCols);
            this.estRows = groupBy.isEmpty() ? 1.0 : Math.max(1.0, child.estimatedRows() * 0.25);
            this.estCost = child.estimatedCost() + child.estimatedRows() * 1.2;
        }

        @Override
        public void open() {
            Map<List<SqlValue>, AggState[]> groups = new LinkedHashMap<>();
            child.open();
            Tuple t;
            while ((t = child.next()) != null) {
                List<SqlValue> key = new ArrayList<>(groupBy.size());
                for (Expr g : groupBy) {
                    key.add(new SqlValue(evalExpr(g, t)));
                }
                AggState[] states = groups.computeIfAbsent(key, k -> {
                    AggState[] arr = new AggState[aggregates.size()];
                    for (int i = 0; i < arr.length; i++) arr[i] = new AggState();
                    return arr;
                });
                for (int i = 0; i < aggregates.size(); i++) {
                    states[i].add(aggregates.get(i), t);
                }
            }
            child.close();

            List<Tuple> out = new ArrayList<>();
            if (groups.isEmpty() && groupBy.isEmpty()) {
                // Global aggregate over 0 rows returns 1 row (e.g. COUNT(*) = 0).
                Object[] vals = new Object[aggregates.size()];
                for (int i = 0; i < aggregates.size(); i++) {
                    vals[i] = new AggState().result(aggregates.get(i).func());
                }
                out.add(new Tuple(vals, outCols, lookup));
            } else {
                for (Map.Entry<List<SqlValue>, AggState[]> e : groups.entrySet()) {
                    Object[] vals = new Object[groupBy.size() + aggregates.size()];
                    for (int i = 0; i < groupBy.size(); i++) {
                        vals[i] = e.getKey().get(i).raw;
                    }
                    for (int i = 0; i < aggregates.size(); i++) {
                        vals[groupBy.size() + i] = e.getValue()[i].result(aggregates.get(i).func());
                    }
                    out.add(new Tuple(vals, outCols, lookup));
                }
            }
            this.resultIter = out.iterator();
        }

        @Override public Tuple next() { return resultIter.hasNext() ? resultIter.next() : null; }
        @Override public void close() { resultIter = null; }
        @Override public List<String> outputColumns() { return outCols; }
        @Override public double estimatedRows() { return estRows; }
        @Override public double estimatedCost() { return estCost; }

        @Override
        public String explain(int indent) {
            return String.format(Locale.ROOT,
                    "%sAggregate(group_by=%s, aggs=%s) [est_rows=%.1f, est_cost=%.1f]\n%s",
                    pad(indent), groupBy, aggregates, estRows, estCost, child.explain(indent + 1));
        }
    }

    static final class SortOperator implements Operator {
        private final Operator child;
        private final List<OrderByItem> orderBy;
        private final double estRows;
        private final double estCost;
        private Iterator<Tuple> sortedIter;

        SortOperator(Operator child, List<OrderByItem> orderBy) {
            this.child = child;
            this.orderBy = orderBy;
            this.estRows = child.estimatedRows();
            double n = Math.max(1.0, estRows);
            this.estCost = child.estimatedCost() + n * (Math.log(n + 1) / Math.log(2));
        }

        @Override
        public void open() {
            List<Tuple> rows = new ArrayList<>();
            child.open();
            Tuple t;
            while ((t = child.next()) != null) rows.add(t);
            child.close();

            Comparator<Tuple> cmp = (a, b) -> {
                for (OrderByItem item : orderBy) {
                    Object va = evalExpr(item.expr(), a);
                    Object vb = evalExpr(item.expr(), b);
                    int c = compareValues(va, vb);
                    if (c != 0) return item.ascending() ? c : -c;
                }
                return 0;
            };
            rows.sort(cmp);
            this.sortedIter = rows.iterator();
        }

        @Override public Tuple next() { return sortedIter.hasNext() ? sortedIter.next() : null; }
        @Override public void close() { sortedIter = null; }
        @Override public List<String> outputColumns() { return child.outputColumns(); }
        @Override public double estimatedRows() { return estRows; }
        @Override public double estimatedCost() { return estCost; }

        @Override
        public String explain(int indent) {
            String desc = orderBy.stream()
                    .map(o -> o.expr() + (o.ascending() ? " ASC" : " DESC"))
                    .reduce((a, b) -> a + ", " + b).orElse("");
            return String.format(Locale.ROOT, "%sSort(%s) [est_rows=%.1f, est_cost=%.1f]\n%s",
                    pad(indent), desc, estRows, estCost, child.explain(indent + 1));
        }
    }

    static final class LimitOperator implements Operator {
        private final Operator child;
        private final int limit;
        private final double estRows;
        private final double estCost;
        private int emitted;

        LimitOperator(Operator child, int limit) {
            this.child = child;
            this.limit = limit;
            this.estRows = Math.min(limit, child.estimatedRows());
            this.estCost = child.estimatedCost();
        }

        @Override public void open() { emitted = 0; child.open(); }

        @Override
        public Tuple next() {
            if (emitted >= limit) return null;
            Tuple t = child.next();
            if (t != null) emitted++;
            return t;
        }

        @Override public void close() { child.close(); }
        @Override public List<String> outputColumns() { return child.outputColumns(); }
        @Override public double estimatedRows() { return estRows; }
        @Override public double estimatedCost() { return estCost; }

        @Override
        public String explain(int indent) {
            return String.format(Locale.ROOT, "%sLimit(%d) [est_rows=%.1f, est_cost=%.1f]\n%s",
                    pad(indent), limit, estRows, estCost, child.explain(indent + 1));
        }
    }

    static final class ProjectOperator implements Operator {
        private final Operator child;
        private final List<SelectItem> items;
        private final List<String> outCols;
        private final Map<String, Integer> lookup;
        private final boolean passThroughStar;

        ProjectOperator(Operator child, List<SelectItem> items) {
            this.child = child;
            this.items = items;
            this.passThroughStar = items.size() == 1 && items.get(0).isStar();
            if (passThroughStar) {
                this.outCols = child.outputColumns();
            } else {
                List<String> cols = new ArrayList<>();
                for (SelectItem item : items) {
                    if (item.isStar()) {
                        cols.addAll(child.outputColumns());
                    } else if (item.alias() != null) {
                        cols.add(item.alias());
                    } else {
                        cols.add(item.expr().toString());
                    }
                }
                this.outCols = Collections.unmodifiableList(cols);
            }
            this.lookup = Tuple.buildLookup(outCols);
        }

        @Override public void open() { child.open(); }

        @Override
        public Tuple next() {
            Tuple t = child.next();
            if (t == null) return null;
            if (passThroughStar) return t;

            List<Object> vals = new ArrayList<>(outCols.size());
            for (SelectItem item : items) {
                if (item.isStar()) {
                    vals.addAll(Arrays.asList(t.values));
                } else {
                    vals.add(evalExpr(item.expr(), t));
                }
            }
            return new Tuple(vals.toArray(), outCols, lookup);
        }

        @Override public void close() { child.close(); }
        @Override public List<String> outputColumns() { return outCols; }
        @Override public double estimatedRows() { return child.estimatedRows(); }
        @Override public double estimatedCost() { return child.estimatedCost() + child.estimatedRows() * 0.05; }

        @Override
        public String explain(int indent) {
            return String.format(Locale.ROOT, "%sProject(%s) [est_rows=%.1f, est_cost=%.1f]\n%s",
                    pad(indent), outCols, estimatedRows(), estimatedCost(), child.explain(indent + 1));
        }
    }

    static RowVersion findVisibleVersion(RowSlot slot, Transaction tx, TransactionManager txMgr) {
        for (int i = slot.versions.size() - 1; i >= 0; i--) {
            RowVersion v = slot.versions.get(i);
            if (txMgr.isVisible(v, tx)) {
                return v;
            }
        }
        return null;
    }

    // =========================================================================
    // 7. Cost-Based Query Optimizer (Predicate Pushdown, Index & Join Selection)
    // =========================================================================

    static final class QueryOptimizer {
        private final Map<String, Table> catalog;
        private final TransactionManager txMgr;

        QueryOptimizer(Map<String, Table> catalog, TransactionManager txMgr) {
            this.catalog = catalog;
            this.txMgr = txMgr;
        }

        Operator planSelect(SelectStmt stmt, Transaction tx) {
            // Map every table alias in FROM + JOINs to its Table metadata.
            Map<String, Table> scopeTables = new LinkedHashMap<>();
            Table fromTable = resolveTable(stmt.from().tableName());
            scopeTables.put(stmt.from().effectiveName().toLowerCase(Locale.ROOT), fromTable);
            for (JoinClause jc : stmt.joins()) {
                Table jt = resolveTable(jc.right().tableName());
                scopeTables.put(jc.right().effectiveName().toLowerCase(Locale.ROOT), jt);
            }

            // Decompose WHERE into AND-conjuncts for predicate pushdown!
            List<Expr> conjuncts = new ArrayList<>();
            if (stmt.where() != null) {
                splitConjuncts(stmt.where(), conjuncts);
            }

            // Partition predicates by which table alias(es) they reference.
            Map<String, List<Expr>> pushedToTable = new HashMap<>();
            for (String alias : scopeTables.keySet()) {
                pushedToTable.put(alias, new ArrayList<>());
            }
            List<Expr> residualPredicates = new ArrayList<>();

            for (Expr pred : conjuncts) {
                Set<String> refs = referencedAliases(pred, scopeTables);
                if (refs.size() == 1) {
                    pushedToTable.get(refs.iterator().next()).add(pred);
                } else {
                    residualPredicates.add(pred);
                }
            }

            // Build optimal base scan for FROM table (IndexScan vs SeqScan + pushed-down filters).
            String fromAlias = stmt.from().effectiveName();
            Operator plan = buildBaseScan(
                fromTable, fromAlias, pushedToTable.get(fromAlias.toLowerCase(Locale.ROOT)), tx
            );

            Set<String> joinedAliases = new HashSet<>();
            joinedAliases.add(fromAlias.toLowerCase(Locale.ROOT));

            // Plan each JOIN with cost-based HashJoin vs NestedLoopJoin selection.
            for (JoinClause jc : stmt.joins()) {
                Table rightTable = resolveTable(jc.right().tableName());
                String rightAlias = jc.right().effectiveName();
                String rightAliasLc = rightAlias.toLowerCase(Locale.ROOT);

                // Also extract any single-table conjuncts from the ON clause!
                List<Expr> onConjuncts = new ArrayList<>();
                splitConjuncts(jc.onCondition(), onConjuncts);
                List<Expr> joinPreds = new ArrayList<>();
                for (Expr c : onConjuncts) {
                    Set<String> refs = referencedAliases(c, scopeTables);
                    if (refs.size() == 1 && refs.contains(rightAliasLc)) {
                        pushedToTable.get(rightAliasLc).add(c);
                    } else {
                        joinPreds.add(c);
                    }
                }

                // Pull any WHERE predicates that reference only `joinedAliases U {rightAlias}` into join!
                Iterator<Expr> resIt = residualPredicates.iterator();
                Set<String> combinedAliases = new HashSet<>(joinedAliases);
                combinedAliases.add(rightAliasLc);
                while (resIt.hasNext()) {
                    Expr rp = resIt.next();
                    Set<String> refs = referencedAliases(rp, scopeTables);
                    if (!refs.isEmpty() && combinedAliases.containsAll(refs)) {
                        joinPreds.add(rp);
                        resIt.remove();
                    }
                }

                Operator rightScan = buildBaseScan(
                    rightTable, rightAlias, pushedToTable.get(rightAliasLc), tx
                );

                plan = buildJoin(plan, rightScan, joinPreds, joinedAliases, rightAliasLc, scopeTables);
                joinedAliases.add(rightAliasLc);
            }

            // Apply any remaining cross-table residual filters.
            if (!residualPredicates.isEmpty()) {
                plan = new FilterOperator(plan, combineConjuncts(residualPredicates), 0.3);
            }

            // Detect aggregate functions in SELECT or GROUP BY.
            List<AggExpr> aggs = new ArrayList<>();
            for (SelectItem item : stmt.projections()) {
                if (!item.isStar()) collectAggs(item.expr(), aggs);
            }
            for (OrderByItem ob : stmt.orderBy()) {
                collectAggs(ob.expr(), aggs);
            }

            boolean hasAggregation = !stmt.groupBy().isEmpty() || !aggs.isEmpty();
            if (hasAggregation) {
                // Deduplicate aggregate expressions preserving order.
                List<AggExpr> uniqueAggs = new ArrayList<>(new HashSet<>(aggs));
                uniqueAggs.sort(Comparator.comparing(Expr::toString));
                plan = new AggregateOperator(plan, stmt.groupBy(), uniqueAggs);
            }

            // Determine if ORDER BY references projection aliases -> sort after Project if so,
            // otherwise sort before Project (so ORDER BY can reference unprojected columns).
            Set<String> aliases = new HashSet<>();
            for (SelectItem item : stmt.projections()) {
                if (item.alias() != null) aliases.add(item.alias().toLowerCase(Locale.ROOT));
            }
            boolean orderUsesAlias = false;
            for (OrderByItem ob : stmt.orderBy()) {
                if (ob.expr() instanceof ColumnExpr ce && ce.qualifier() == null
                        && aliases.contains(ce.column().toLowerCase(Locale.ROOT))) {
                    orderUsesAlias = true;
                }
            }

            if (orderUsesAlias) {
                plan = new ProjectOperator(plan, stmt.projections());
                if (!stmt.orderBy().isEmpty()) {
                    plan = new SortOperator(plan, stmt.orderBy());
                }
            } else {
                if (!stmt.orderBy().isEmpty()) {
                    plan = new SortOperator(plan, stmt.orderBy());
                }
                plan = new ProjectOperator(plan, stmt.projections());
            }

            if (stmt.limit() != null) {
                plan = new LimitOperator(plan, stmt.limit());
            }

            return plan;
        }

        private Table resolveTable(String name) {
            Table t = catalog.get(name.toLowerCase(Locale.ROOT));
            if (t == null) throw new SqlException("Table does not exist: " + name);
            return t;
        }

        /**
         * Chooses between B+Tree {@code IndexScan} and {@code SeqScan} by estimating I/O + CPU cost
         * for every candidate index that matches pushed-down equality/range predicates.
         */
        private Operator buildBaseScan(Table table, String alias, List<Expr> preds, Transaction tx) {
            double totalRows = Math.max(1.0, table.rows.size());
            double seqCost = totalRows * 1.0;

            IndexMeta bestIndex = null;
            SqlValue bestLow = null, bestHigh = null;
            boolean bestLowInc = true, bestHighInc = true;
            double bestIdxCost = Double.POSITIVE_INFINITY;
            double bestEstRows = totalRows;
            List<Expr> bestConsumed = Collections.emptyList();

            for (IndexMeta idx : table.indexes.values()) {
                SqlValue low = null, high = null;
                boolean lowInc = true, highInc = true;
                List<Expr> consumed = new ArrayList<>();
                DataType colType = table.columns.get(idx.columnIndex()).type();

                for (Expr p : preds) {
                    if (p instanceof BinaryExpr b) {
                        ColumnExpr col = null;
                        LiteralExpr lit = null;
                        String op = b.op();
                        if (b.left() instanceof ColumnExpr c && b.right() instanceof LiteralExpr l) {
                            col = c; lit = l;
                        } else if (b.right() instanceof ColumnExpr c && b.left() instanceof LiteralExpr l) {
                            col = c; lit = l;
                            op = flipOp(op);
                        }
                        if (col != null && lit != null && lit.value() != null
                                && col.column().equalsIgnoreCase(idx.columnName())) {
                            SqlValue sv = new SqlValue(colType.coerce(lit.value()));
                            switch (op) {
                                case "=" -> {
                                    low = sv; lowInc = true;
                                    high = sv; highInc = true;
                                    consumed.add(p);
                                }
                                case ">" -> {
                                    if (low == null || sv.compareTo(low) > 0) { low = sv; lowInc = false; }
                                    consumed.add(p);
                                }
                                case ">=" -> {
                                    if (low == null || sv.compareTo(low) > 0) { low = sv; lowInc = true; }
                                    consumed.add(p);
                                }
                                case "<" -> {
                                    if (high == null || sv.compareTo(high) < 0) { high = sv; highInc = false; }
                                    consumed.add(p);
                                }
                                case "<=" -> {
                                    if (high == null || sv.compareTo(high) < 0) { high = sv; highInc = true; }
                                    consumed.add(p);
                                }
                                default -> {}
                            }
                        }
                    }
                }

                if (!consumed.isEmpty()) {
                    // Estimate selectivity: exact point lookup vs bounded range vs half-open range.
                    double selectivity;
                    if (low != null && high != null && low.compareTo(high) == 0 && lowInc && highInc) {
                        selectivity = idx.unique() ? (1.0 / totalRows) : Math.min(0.05, 5.0 / totalRows);
                    } else if (low != null && high != null) {
                        selectivity = 0.08;
                    } else {
                        selectivity = 0.25;
                    }
                    double estRows = Math.max(1.0, totalRows * selectivity);
                    double treeHeightCost = (Math.log(totalRows + 1) / Math.log(2)) * 2.0;
                    double idxCost = treeHeightCost + estRows * 1.5;

                    if (idxCost < bestIdxCost) {
                        bestIdxCost = idxCost;
                        bestIndex = idx;
                        bestLow = low;
                        bestLowInc = lowInc;
                        bestHigh = high;
                        bestHighInc = highInc;
                        bestEstRows = estRows;
                        bestConsumed = consumed;
                    }
                }
            }

            Operator scan;
            List<Expr> remaining = new ArrayList<>(preds);
            if (bestIndex != null && bestIdxCost < seqCost) {
                scan = new IndexScanOperator(
                    table, alias, bestIndex, bestLow, bestLowInc, bestHigh, bestHighInc,
                    bestEstRows, bestIdxCost, tx, txMgr
                );
                remaining.removeAll(bestConsumed);
            } else {
                scan = new SeqScanOperator(table, alias, tx, txMgr);
            }

            if (!remaining.isEmpty()) {
                scan = new FilterOperator(scan, combineConjuncts(remaining), 0.35);
            }
            return scan;
        }

        private Operator buildJoin(Operator left, Operator right, List<Expr> joinPreds,
                                   Set<String> leftAliases, String rightAliasLc,
                                   Map<String, Table> scopeTables) {
            Expr equiLeftKey = null;
            Expr equiRightKey = null;
            Expr equiPred = null;

            for (Expr p : joinPreds) {
                if (p instanceof BinaryExpr b && b.op().equals("=")) {
                    Set<String> lRefs = referencedAliases(b.left(), scopeTables);
                    Set<String> rRefs = referencedAliases(b.right(), scopeTables);
                    if (!lRefs.isEmpty() && !rRefs.isEmpty()) {
                        if (leftAliases.containsAll(lRefs) && rRefs.size() == 1 && rRefs.contains(rightAliasLc)) {
                            equiLeftKey = b.left();
                            equiRightKey = b.right();
                            equiPred = p;
                            break;
                        }
                        if (leftAliases.containsAll(rRefs) && lRefs.size() == 1 && lRefs.contains(rightAliasLc)) {
                            equiLeftKey = b.right();
                            equiRightKey = b.left();
                            equiPred = p;
                            break;
                        }
                    }
                }
            }

            if (equiPred != null) {
                List<Expr> rest = new ArrayList<>(joinPreds);
                rest.remove(equiPred);
                Expr residual = rest.isEmpty() ? null : combineConjuncts(rest);

                double lRows = left.estimatedRows();
                double rRows = right.estimatedRows();
                double hashCost = Math.min(lRows, rRows) * 1.5 + Math.max(lRows, rRows) * 1.2;
                double nlCost = lRows * rRows * 0.6;

                if (hashCost <= nlCost || (lRows >= 3 && rRows >= 3)) {
                    return new HashJoinOperator(left, right, equiLeftKey, equiRightKey, residual);
                }
            }

            Expr allCond = joinPreds.isEmpty() ? null : combineConjuncts(joinPreds);
            return new NestedLoopJoinOperator(left, right, allCond);
        }

        private static String flipOp(String op) {
            return switch (op) {
                case "<" -> ">";
                case "<=" -> ">=";
                case ">" -> "<";
                case ">=" -> "<=";
                default -> op;
            };
        }

        private static void splitConjuncts(Expr e, List<Expr> out) {
            if (e instanceof BinaryExpr b && b.op().equals("AND")) {
                splitConjuncts(b.left(), out);
                splitConjuncts(b.right(), out);
            } else {
                out.add(e);
            }
        }

        private static Expr combineConjuncts(List<Expr> list) {
            Expr cur = list.get(0);
            for (int i = 1; i < list.size(); i++) {
                cur = new BinaryExpr("AND", cur, list.get(i));
            }
            return cur;
        }

        private static Set<String> referencedAliases(Expr e, Map<String, Table> scopeTables) {
            Set<String> out = new HashSet<>();
            collectAliases(e, scopeTables, out);
            return out;
        }

        private static void collectAliases(Expr e, Map<String, Table> scopeTables, Set<String> out) {
            if (e instanceof ColumnExpr c) {
                if (c.qualifier() != null) {
                    out.add(c.qualifier().toLowerCase(Locale.ROOT));
                } else {
                    String colLc = c.column().toLowerCase(Locale.ROOT);
                    for (Map.Entry<String, Table> entry : scopeTables.entrySet()) {
                        if (entry.getValue().colIndexMap.containsKey(colLc)) {
                            out.add(entry.getKey());
                        }
                    }
                }
            } else if (e instanceof BinaryExpr b) {
                collectAliases(b.left(), scopeTables, out);
                collectAliases(b.right(), scopeTables, out);
            } else if (e instanceof UnaryExpr u) {
                collectAliases(u.expr(), scopeTables, out);
            } else if (e instanceof IsNullExpr n) {
                collectAliases(n.expr(), scopeTables, out);
            } else if (e instanceof AggExpr a && a.arg() != null) {
                collectAliases(a.arg(), scopeTables, out);
            }
        }

        private static void collectAggs(Expr e, List<AggExpr> out) {
            if (e instanceof AggExpr a) {
                out.add(a);
            } else if (e instanceof BinaryExpr b) {
                collectAggs(b.left(), out);
                collectAggs(b.right(), out);
            } else if (e instanceof UnaryExpr u) {
                collectAggs(u.expr(), out);
            } else if (e instanceof IsNullExpr n) {
                collectAggs(n.expr(), out);
            }
        }
    }

    // =========================================================================
    // 8. Database Session & Execution Engine
    // =========================================================================

    public record QueryResult(List<String> columns, List<Object[]> rows, String message) {
        public int rowCount() { return rows.size(); }

        public String formatTable() {
            if (columns.isEmpty()) return message != null ? message : "OK";
            StringBuilder sb = new StringBuilder();
            sb.append(String.join(" | ", columns)).append("\n");
            sb.append("-".repeat(Math.max(10, columns.size() * 14))).append("\n");
            for (Object[] r : rows) {
                for (int i = 0; i < r.length; i++) {
                    if (i > 0) sb.append(" | ");
                    sb.append(r[i]);
                }
                sb.append("\n");
            }
            return sb.toString();
        }
    }

    public static final class Database {
        private final Map<String, Table> catalog = new HashMap<>();
        private final TransactionManager txMgr = new TransactionManager();
        private final QueryOptimizer optimizer = new QueryOptimizer(catalog, txMgr);

        public Session openSession() {
            return new Session(this);
        }

        public QueryResult execute(String sql) {
            return openSession().execute(sql);
        }

        private QueryResult executeInTx(Stmt stmt, Transaction tx) {
            if (stmt instanceof CreateTableStmt ct) {
                String key = ct.tableName().toLowerCase(Locale.ROOT);
                if (catalog.containsKey(key)) {
                    throw new SqlException("Table already exists: " + ct.tableName());
                }
                Table tbl = new Table(ct.tableName(), ct.columns());
                // Automatically create a unique B+Tree index for any PRIMARY KEY column.
                for (int i = 0; i < ct.columns().size(); i++) {
                    ColumnDef cd = ct.columns().get(i);
                    if (cd.primaryKey()) {
                        String idxName = "pk_" + ct.tableName() + "_" + cd.name();
                        tbl.indexes.put(idxName.toLowerCase(Locale.ROOT),
                            new IndexMeta(idxName, tbl.name, cd.name(), i, true, new BPlusTree<>(32)));
                    }
                }
                catalog.put(key, tbl);
                return new QueryResult(List.of(), List.of(), "CREATED TABLE " + ct.tableName());
            }

            if (stmt instanceof CreateIndexStmt ci) {
                Table tbl = getTable(ci.tableName());
                int colIdx = tbl.columnIndex(ci.columnName());
                BPlusTree<SqlValue, Long> tree = new BPlusTree<>(32);
                // Populate B+Tree from existing visible rows.
                for (RowSlot slot : tbl.rows.values()) {
                    RowVersion vis = findVisibleVersion(slot, tx, txMgr);
                    if (vis != null && vis.values[colIdx] != null) {
                        tree.insert(new SqlValue(vis.values[colIdx]), slot.rowId);
                    }
                }
                IndexMeta meta = new IndexMeta(ci.indexName(), tbl.name, ci.columnName(), colIdx, ci.unique(), tree);
                tbl.indexes.put(ci.indexName().toLowerCase(Locale.ROOT), meta);
                return new QueryResult(List.of(), List.of(), "CREATED INDEX " + ci.indexName());
            }

            if (stmt instanceof InsertStmt ins) {
                Table tbl = getTable(ins.tableName());
                int inserted = 0;
                for (List<Expr> rowExprs : ins.rows()) {
                    Object[] vals = new Object[tbl.columns.size()];
                    Tuple emptyTuple = new Tuple(new Object[0], List.of(), Map.of());
                    if (ins.columns() == null) {
                        if (rowExprs.size() != tbl.columns.size()) {
                            throw new SqlException("Column count mismatch on INSERT into " + tbl.name);
                        }
                        for (int i = 0; i < vals.length; i++) {
                            vals[i] = tbl.columns.get(i).type().coerce(evalExpr(rowExprs.get(i), emptyTuple));
                        }
                    } else {
                        if (rowExprs.size() != ins.columns().size()) {
                            throw new SqlException("Value count mismatch on INSERT into " + tbl.name);
                        }
                        for (int i = 0; i < ins.columns().size(); i++) {
                            int colIdx = tbl.columnIndex(ins.columns().get(i));
                            vals[colIdx] = tbl.columns.get(colIdx).type().coerce(evalExpr(rowExprs.get(i), emptyTuple));
                        }
                    }

                    long rowId = tbl.nextRowId.getAndIncrement();
                    RowSlot slot = new RowSlot(rowId);
                    RowVersion v = new RowVersion(tx.id, vals);
                    slot.versions.add(v);
                    tbl.rows.put(rowId, slot);
                    tx.writeLog.add(new WriteAction(tbl, slot, v, null));

                    // Update B+Tree indexes (stale/aborted entries are filtered out via MVCC visibility).
                    for (IndexMeta idx : tbl.indexes.values()) {
                        Object kv = vals[idx.columnIndex()];
                        if (kv != null) {
                            idx.tree().insert(new SqlValue(kv), rowId);
                        }
                    }

                    // Notify SSI of INSERT against concurrent predicate locks!
                    txMgr.recordWriteConflicts(tx, tbl.name, rowId, null, vals);
                    inserted++;
                }
                return new QueryResult(List.of(), List.of(), "INSERTED " + inserted);
            }

            if (stmt instanceof UpdateStmt upd) {
                Table tbl = getTable(upd.tableName());
                List<String> cols = tbl.columns.stream().map(c -> tbl.name + "." + c.name()).toList();
                Map<String, Integer> lookup = Tuple.buildLookup(cols);
                List<RowSlot> snapshotSlots = new ArrayList<>(tbl.rows.values());
                int updated = 0;

                // Acquire predicate read lock when scanning for WHERE matches.
                if (upd.where() != null) {
                    txMgr.recordPredicateRead(tx, new PredicateLock(tbl.name, null, null, true, null, true));
                }

                for (RowSlot slot : snapshotSlots) {
                    RowVersion vis = findVisibleVersion(slot, tx, txMgr);
                    if (vis == null) continue;
                    Tuple t = new Tuple(vis.values, cols, lookup);
                    if (upd.where() != null) {
                        txMgr.recordRowRead(tx, tbl.name, slot);
                        if (!isTruthy(evalExpr(upd.where(), t))) continue;
                    }

                    // First-Committer-Wins write-write conflict detection!
                    txMgr.checkWriteWriteConflict(tx, slot, vis);

                    Object[] newVals = Arrays.copyOf(vis.values, vis.values.length);
                    for (SetClause sc : upd.sets()) {
                        int colIdx = tbl.columnIndex(sc.column());
                        newVals[colIdx] = tbl.columns.get(colIdx).type().coerce(evalExpr(sc.value(), t));
                    }

                    // Mark old version deleted by `tx.id` and append new version with `xmin = tx.id`.
                    vis.xmax = tx.id;
                    RowVersion newVer = new RowVersion(tx.id, newVals);
                    slot.versions.add(newVer);
                    tx.writeLog.add(new WriteAction(tbl, slot, newVer, vis));

                    for (IndexMeta idx : tbl.indexes.values()) {
                        Object kv = newVals[idx.columnIndex()];
                        if (kv != null) {
                            idx.tree().insert(new SqlValue(kv), slot.rowId);
                        }
                    }

                    // Record rw-antidependencies against concurrent SIREAD locks.
                    txMgr.recordWriteConflicts(tx, tbl.name, slot.rowId, vis.values, newVals);
                    updated++;
                }
                return new QueryResult(List.of(), List.of(), "UPDATED " + updated);
            }

            if (stmt instanceof DeleteStmt del) {
                Table tbl = getTable(del.tableName());
                List<String> cols = tbl.columns.stream().map(c -> tbl.name + "." + c.name()).toList();
                Map<String, Integer> lookup = Tuple.buildLookup(cols);
                List<RowSlot> snapshotSlots = new ArrayList<>(tbl.rows.values());
                int deleted = 0;

                if (del.where() != null) {
                    txMgr.recordPredicateRead(tx, new PredicateLock(tbl.name, null, null, true, null, true));
                }

                for (RowSlot slot : snapshotSlots) {
                    RowVersion vis = findVisibleVersion(slot, tx, txMgr);
                    if (vis == null) continue;
                    Tuple t = new Tuple(vis.values, cols, lookup);
                    if (del.where() != null) {
                        txMgr.recordRowRead(tx, tbl.name, slot);
                        if (!isTruthy(evalExpr(del.where(), t))) continue;
                    }

                    txMgr.checkWriteWriteConflict(tx, slot, vis);
                    vis.xmax = tx.id;
                    tx.writeLog.add(new WriteAction(tbl, slot, null, vis));
                    txMgr.recordWriteConflicts(tx, tbl.name, slot.rowId, vis.values, null);
                    deleted++;
                }
                return new QueryResult(List.of(), List.of(), "DELETED " + deleted);
            }

            if (stmt instanceof ExplainStmt exp) {
                Operator plan = optimizer.planSelect(exp.query(), tx);
                String tree = plan.explain(0);
                List<Object[]> rows = new ArrayList<>();
                for (String line : tree.split("\n")) {
                    rows.add(new Object[]{line});
                }
                return new QueryResult(List.of("QUERY PLAN"), rows, tree);
            }

            if (stmt instanceof SelectStmt sel) {
                Operator plan = optimizer.planSelect(sel, tx);
                List<Object[]> out = new ArrayList<>();
                plan.open();
                try {
                    Tuple t;
                    while ((t = plan.next()) != null) {
                        out.add(Arrays.copyOf(t.values, t.values.length));
                    }
                } finally {
                    plan.close();
                }
                return new QueryResult(plan.outputColumns(), out, null);
            }

            throw new SqlException("Unsupported statement: " + stmt);
        }

        private Table getTable(String name) {
            Table t = catalog.get(name.toLowerCase(Locale.ROOT));
            if (t == null) throw new SqlException("Table not found: " + name);
            return t;
        }
    }

    public static final class Session {
        private final Database db;
        private Transaction activeTx;

        Session(Database db) { this.db = db; }

        public QueryResult execute(String sql) {
            List<Token> tokens = new Lexer(sql).tokenize();
            Stmt stmt = new Parser(tokens).parseStatement();

            if (stmt instanceof TxStmt txStmt) {
                return switch (txStmt.op()) {
                    case BEGIN -> {
                        if (activeTx != null) throw new SqlException("Transaction already active");
                        activeTx = db.txMgr.begin();
                        yield new QueryResult(List.of(), List.of(), "BEGIN tx=" + activeTx.id);
                    }
                    case COMMIT -> {
                        if (activeTx == null) throw new SqlException("No active transaction to COMMIT");
                        Transaction t = activeTx;
                        activeTx = null;
                        db.txMgr.commit(t);
                        yield new QueryResult(List.of(), List.of(), "COMMIT tx=" + t.id);
                    }
                    case ROLLBACK -> {
                        if (activeTx == null) throw new SqlException("No active transaction to ROLLBACK");
                        Transaction t = activeTx;
                        activeTx = null;
                        db.txMgr.rollback(t);
                        yield new QueryResult(List.of(), List.of(), "ROLLBACK tx=" + t.id);
                    }
                };
            }

            if (activeTx != null) {
                try {
                    return db.executeInTx(stmt, activeTx);
                } catch (SerializationException se) {
                    activeTx = null; // already rolled back by TransactionManager
                    throw se;
                }
            } else {
                // Auto-commit single statement in an implicit transaction.
                Transaction autoTx = db.txMgr.begin();
                try {
                    QueryResult res = db.executeInTx(stmt, autoTx);
                    db.txMgr.commit(autoTx);
                    return res;
                } catch (RuntimeException e) {
                    db.txMgr.rollback(autoTx);
                    throw e;
                }
            }
        }
    }

    // =========================================================================
    // 9. Built-in Verification & Benchmark Suite
    // =========================================================================

    private static void check(boolean cond, String msg) {
        if (!cond) throw new AssertionError("ASSERTION FAILED: " + msg);
    }

    private static void testComplexSql() {
        System.out.println("=== [Test 1] Complex SQL: JOIN, GROUP BY, Aggregates, ORDER BY, LIMIT, DML ===");
        Database db = new Database();
        db.execute("CREATE TABLE departments (id INT PRIMARY KEY, name TEXT, budget DOUBLE)");
        db.execute("CREATE TABLE employees (id INT PRIMARY KEY, name TEXT, dept_id INT, salary DOUBLE, active BOOLEAN)");
        db.execute("CREATE INDEX idx_emp_dept ON employees (dept_id)");

        db.execute("""
            INSERT INTO departments VALUES
            (1, 'Engineering', 500000.0),
            (2, 'Research',    300000.0),
            (3, 'Operations',  200000.0)
        """);

        db.execute("""
            INSERT INTO employees VALUES
            (1, 'Alice',   1, 180000.0, true),
            (2, 'Bob',     1, 160000.0, true),
            (3, 'Charlie', 1, 140000.0, false),
            (4, 'Diana',   2, 175000.0, true),
            (5, 'Eve',     2, 165000.0, true),
            (6, 'Frank',   3, 110000.0, true),
            (7, 'Grace',   3, 120000.0, true)
        """);

        // Multi-table INNER JOIN + WHERE (AND/NOT) + GROUP BY + COUNT/SUM/AVG/MIN/MAX + ORDER BY + LIMIT
        QueryResult r1 = db.execute("""
            SELECT d.name AS dept,
                   COUNT(*) AS headcount,
                   SUM(e.salary) AS total_sal,
                   AVG(e.salary) AS avg_sal,
                   MIN(e.salary) AS min_sal,
                   MAX(e.salary) AS max_sal
            FROM employees e
            INNER JOIN departments d ON e.dept_id = d.id
            WHERE e.active = true AND NOT (e.salary < 100000.0)
            GROUP BY d.name
            ORDER BY total_sal DESC, dept ASC
            LIMIT 2
        """);

        System.out.print(r1.formatTable());
        check(r1.rowCount() == 2, "Expected 2 rows due to LIMIT 2");
        check(r1.rows().get(0)[0].equals("Engineering"), "Top dept should be Engineering");
        check(((Long) r1.rows().get(0)[1]) == 2L, "Engineering active headcount = 2");
        check(Math.abs(((Double) r1.rows().get(0)[2]) - 340000.0) < 1e-6, "Engineering total_sal = 340000");
        check(Math.abs(((Double) r1.rows().get(0)[3]) - 170000.0) < 1e-6, "Engineering avg_sal = 170000");
        check(r1.rows().get(1)[0].equals("Research"), "Second dept should be Research");
        check(Math.abs(((Double) r1.rows().get(1)[2]) - 340000.0) < 1e-6, "Research total_sal = 340000");

        // UPDATE + DELETE verification
        db.execute("UPDATE employees SET salary = salary + 10000.0 WHERE dept_id = 3");
        db.execute("DELETE FROM employees WHERE active = false");

        QueryResult r2 = db.execute("SELECT COUNT(*), SUM(salary) FROM employees");
        check(((Long) r2.rows().get(0)[0]) == 6L, "6 active employees remain after DELETE");
        check(Math.abs(((Double) r2.rows().get(0)[1]) - 930000.0) < 1e-6, "Updated total salary = 930000");

        System.out.println("  PASS: Multi-table JOIN, GROUP BY, aggregates, ORDER BY, LIMIT, UPDATE, DELETE verified.\n");
    }

    private static void testExplainOptimizer() {
        System.out.println("=== [Test 2] Cost-Based Query Optimizer & EXPLAIN Plan Verification ===");
        Database db = new Database();
        db.execute("CREATE TABLE orders (id INT PRIMARY KEY, customer_id INT, amount DOUBLE)");
        db.execute("CREATE TABLE customers (id INT PRIMARY KEY, tier TEXT)");
        db.execute("CREATE INDEX idx_orders_amount ON orders (amount)");

        // Populate enough rows so IndexScan cost < SeqScan cost and HashJoin cost < NestedLoopJoin cost.
        Session s = db.openSession();
        s.execute("BEGIN");
        for (int i = 1; i <= 50; i++) {
            s.execute("INSERT INTO customers VALUES (" + i + ", '" + (i % 2 == 0 ? "GOLD" : "SILVER") + "')");
        }
        for (int i = 1; i <= 500; i++) {
            s.execute("INSERT INTO orders VALUES (" + i + ", " + ((i % 50) + 1) + ", " + (i * 10.0) + ")");
        }
        s.execute("COMMIT");

        // Plan A: Selective indexed range + equi-join -> Predicate Pushdown + IndexScan + HashJoin
        QueryResult planA = db.execute("""
            EXPLAIN
            SELECT c.tier, o.amount
            FROM orders o
            INNER JOIN customers c ON o.customer_id = c.id
            WHERE o.amount >= 4500.0 AND o.amount <= 4800.0 AND c.tier = 'GOLD'
            ORDER BY o.amount DESC
        """);
        System.out.println("  Plan A (Indexed Range + Equi-Join + Predicate Pushdown):");
        for (Object[] row : planA.rows()) System.out.println("    " + row[0]);
        check(planA.message().contains("IndexScan(table=orders as o, index=idx_orders_amount"), "Must select B+Tree IndexScan");
        check(planA.message().contains("HashJoin"), "Must select HashJoin for equi-join");
        check(planA.message().contains("Filter(pred=(c.tier = 'GOLD'))"), "Must push c.tier predicate down to customers scan");

        // Plan B: Unindexed scan + non-equi join -> SeqScan + NestedLoopJoin
        QueryResult planB = db.execute("""
            EXPLAIN
            SELECT c.id, o.id
            FROM customers c
            INNER JOIN orders o ON c.id < o.customer_id
            WHERE c.tier = 'GOLD'
            LIMIT 10
        """);
        System.out.println("\n  Plan B (Unindexed Filter + Non-Equi Join):");
        for (Object[] row : planB.rows()) System.out.println("    " + row[0]);
        check(planB.message().contains("SeqScan(table=customers as c)"), "Must use SeqScan on unindexed tier");
        check(planB.message().contains("NestedLoopJoin"), "Must use NestedLoopJoin for non-equi join");

        System.out.println("  PASS: Cost-based IndexScan/SeqScan, HashJoin/NestedLoopJoin, and Predicate Pushdown verified.\n");
    }

    private static void testBPlusTreeBenchmark() {
        System.out.println("=== [Test 3] B+Tree 10,000-Row Range-Query Correctness & Speedup Benchmark ===");
        Database db = new Database();
        db.execute("CREATE TABLE metrics (id INT PRIMARY KEY, score INT, score_unindexed INT)");
        db.execute("CREATE INDEX idx_metrics_score ON metrics (score)");

        final int NUM_ROWS = 10_000;
        Session loader = db.openSession();
        loader.execute("BEGIN");
        // Deterministic pseudo-random permutation so B+Tree performs real splits across keys.
        long state = 0x1234_5678_9ABC_DEF0L;
        for (int i = 1; i <= NUM_ROWS; i++) {
            state ^= (state << 13);
            state ^= (state >>> 7);
            state ^= (state << 17);
            long score = Math.floorMod(state, 100_000L);
            loader.execute("INSERT INTO metrics VALUES (" + i + ", " + score + ", " + score + ")");
        }
        loader.execute("COMMIT");

        // Verify EXPLAIN chooses IndexScan on `score` and SeqScan on `score_unindexed`.
        String expIdx = db.execute("EXPLAIN SELECT id FROM metrics WHERE score >= 50000 AND score <= 51000").message();
        String expSeq = db.execute("EXPLAIN SELECT id FROM metrics WHERE score_unindexed >= 50000 AND score_unindexed <= 51000").message();
        check(expIdx.contains("IndexScan"), "Indexed query must use IndexScan");
        check(expSeq.contains("SeqScan") && !expSeq.contains("IndexScan"), "Unindexed query must use SeqScan");

        final int NUM_QUERIES = 150;
        // Warmup JIT
        for (int q = 0; q < 20; q++) {
            long lo = (q * 400L) % 95_000L;
            long hi = lo + 500L;
            db.execute("SELECT id, score FROM metrics WHERE score >= " + lo + " AND score <= " + hi);
            db.execute("SELECT id, score_unindexed FROM metrics WHERE score_unindexed >= " + lo + " AND score_unindexed <= " + hi);
        }

        // Benchmark IndexScan
        long tIdx0 = System.nanoTime();
        long idxTotalRows = 0;
        List<Long> idxChecksums = new ArrayList<>(NUM_QUERIES);
        for (int q = 0; q < NUM_QUERIES; q++) {
            long lo = (q * 600L) % 98_000L;
            long hi = lo + 500L;
            QueryResult res = db.execute(
                "SELECT id, score FROM metrics WHERE score >= " + lo + " AND score <= " + hi
            );
            idxTotalRows += res.rowCount();
            long csum = 0;
            for (Object[] r : res.rows()) csum += (Long) r[0] * 31L + (Long) r[1];
            idxChecksums.add(csum);
        }
        double idxMs = (System.nanoTime() - tIdx0) / 1e6;

        // Benchmark SeqScan
        long tSeq0 = System.nanoTime();
        long seqTotalRows = 0;
        for (int q = 0; q < NUM_QUERIES; q++) {
            long lo = (q * 600L) % 98_000L;
            long hi = lo + 500L;
            QueryResult res = db.execute(
                "SELECT id, score_unindexed FROM metrics WHERE score_unindexed >= " + lo + " AND score_unindexed <= " + hi
            );
            seqTotalRows += res.rowCount();
            long csum = 0;
            for (Object[] r : res.rows()) csum += (Long) r[0] * 31L + (Long) r[1];
            check(csum == idxChecksums.get(q), "IndexScan vs SeqScan mismatch on query " + q);
        }
        double seqMs = (System.nanoTime() - tSeq0) / 1e6;

        check(idxTotalRows == seqTotalRows, "Total matched row count must match exactly");
        double speedup = seqMs / idxMs;
        System.out.printf(Locale.ROOT,
            "  10,000 rows | %d range queries | Matched rows: %d (exact match)\n"
            + "  SeqScan:   %7.2f ms\n"
            + "  IndexScan: %7.2f ms (B+Tree height=%d)\n"
            + "  Speedup:   %.2fx\n",
            NUM_QUERIES, idxTotalRows, seqMs, idxMs,
            db.catalog.get("metrics").indexes.get("idx_metrics_score").tree().height(),
            speedup
        );
        check(speedup > 2.0, "Expected B+Tree IndexScan speedup > 2x over SeqScan");
        System.out.println("  PASS: B+Tree 10,000-row range-query correctness & speedup verified.\n");
    }

    private static void testAcidMvccSsi() {
        System.out.println("=== [Test 4] ACID / MVCC / Serializable Snapshot Isolation (SSI) Suite ===");

        // --- 4a. Dirty Reads Prevented ---
        {
            Database db = new Database();
            db.execute("CREATE TABLE accounts (id INT PRIMARY KEY, balance INT)");
            db.execute("INSERT INTO accounts VALUES (1, 1000)");

            Session t1 = db.openSession();
            Session t2 = db.openSession();
            t1.execute("BEGIN");
            t1.execute("UPDATE accounts SET balance = 9999 WHERE id = 1");

            // T2 reads while T1 is uncommitted -> must see 1000, NOT 9999!
            t2.execute("BEGIN");
            long seen = (Long) t2.execute("SELECT balance FROM accounts WHERE id = 1").rows().get(0)[0];
            check(seen == 1000L, "Dirty read occurred! Saw " + seen);

            t1.execute("ROLLBACK");
            long seenAfterRollback = (Long) t2.execute("SELECT balance FROM accounts WHERE id = 1").rows().get(0)[0];
            check(seenAfterRollback == 1000L, "Post-rollback balance must remain 1000");
            t2.execute("COMMIT");
            System.out.println("  4a. Dirty Reads Prevented: PASS (uncommitted 9999 hidden, rollback restored 1000)");
        }

        // --- 4b. Non-Repeatable Reads & Phantom Reads Prevented ---
        {
            Database db = new Database();
            db.execute("CREATE TABLE inventory (id INT PRIMARY KEY, qty INT)");
            db.execute("INSERT INTO inventory VALUES (1, 50), (2, 75)");

            Session t1 = db.openSession();
            Session t2 = db.openSession();

            t1.execute("BEGIN");
            long qty1 = (Long) t1.execute("SELECT qty FROM inventory WHERE id = 1").rows().get(0)[0];
            long cnt1 = (Long) t1.execute("SELECT COUNT(*) FROM inventory WHERE qty >= 50").rows().get(0)[0];
            check(qty1 == 50L && cnt1 == 2L, "Initial T1 snapshot mismatch");

            // T2 modifies row 1 AND inserts a new phantom row 3, then commits.
            t2.execute("BEGIN");
            t2.execute("UPDATE inventory SET qty = 200 WHERE id = 1");
            t2.execute("INSERT INTO inventory VALUES (3, 300)");
            t2.execute("COMMIT");

            // T1 re-reads inside the SAME transaction -> must see identical snapshot!
            long qty2 = (Long) t1.execute("SELECT qty FROM inventory WHERE id = 1").rows().get(0)[0];
            long cnt2 = (Long) t1.execute("SELECT COUNT(*) FROM inventory WHERE qty >= 50").rows().get(0)[0];
            check(qty2 == 50L, "Non-repeatable read occurred! Saw " + qty2);
            check(cnt2 == 2L, "Phantom read occurred! Saw count " + cnt2);
            t1.execute("COMMIT");

            // New transaction T3 now sees T2's committed updates & insert.
            long cnt3 = (Long) db.execute("SELECT COUNT(*) FROM inventory WHERE qty >= 50").rows().get(0)[0];
            check(cnt3 == 3L, "Fresh tx should see committed row 3");
            System.out.println("  4b. Non-Repeatable & Phantom Reads Prevented: PASS (T1 snapshot isolated: qty=50, count=2)");
        }

        // --- 4c. Lost Updates (First-Committer-Wins Write-Write Conflict) Aborted ---
        {
            Database db = new Database();
            db.execute("CREATE TABLE accounts (id INT PRIMARY KEY, balance INT)");
            db.execute("INSERT INTO accounts VALUES (1, 1000)");

            Session t1 = db.openSession();
            Session t2 = db.openSession();

            t1.execute("BEGIN");
            t2.execute("BEGIN");

            long b1 = (Long) t1.execute("SELECT balance FROM accounts WHERE id = 1").rows().get(0)[0];
            long b2 = (Long) t2.execute("SELECT balance FROM accounts WHERE id = 1").rows().get(0)[0];
            check(b1 == 1000L && b2 == 1000L, "Both read 1000");

            t1.execute("UPDATE accounts SET balance = 1200 WHERE id = 1");
            t1.execute("COMMIT");

            boolean wwAborted = false;
            try {
                t2.execute("UPDATE accounts SET balance = 1500 WHERE id = 1");
                t2.execute("COMMIT");
            } catch (SerializationException ex) {
                wwAborted = true;
            }
            check(wwAborted, "Write-write conflict (Lost Update) MUST abort T2!");
            long finalBal = (Long) db.execute("SELECT balance FROM accounts WHERE id = 1").rows().get(0)[0];
            check(finalBal == 1200L, "Final balance must remain T1's 1200, got " + finalBal);
            System.out.println("  4c. Lost Update (Write-Write Conflict) Prevented: PASS (T2 aborted via First-Committer-Wins, balance=1200)");
        }

        // --- 4d. Classic Doctor On-Call Write Skew Detected & Aborted by SSI! ---
        {
            Database db = new Database();
            db.execute("CREATE TABLE doctors (id INT PRIMARY KEY, name TEXT, on_call BOOLEAN)");
            db.execute("INSERT INTO doctors VALUES (1, 'Alice', true), (2, 'Bob', true)");

            Session t1 = db.openSession();
            Session t2 = db.openSession();

            // Both transactions begin concurrently under Snapshot Isolation.
            t1.execute("BEGIN");
            t2.execute("BEGIN");

            // Both verify the invariant: at least 2 doctors currently on call, so 1 can leave.
            long onCallT1 = (Long) t1.execute("SELECT COUNT(*) FROM doctors WHERE on_call = true").rows().get(0)[0];
            long onCallT2 = (Long) t2.execute("SELECT COUNT(*) FROM doctors WHERE on_call = true").rows().get(0)[0];
            check(onCallT1 == 2L && onCallT2 == 2L, "Both doctors must initially be on call");

            // T1 takes Alice off call; T2 takes Bob off call (disjoint rows! Standard SI would allow both!).
            t1.execute("UPDATE doctors SET on_call = false WHERE name = 'Alice'");
            t2.execute("UPDATE doctors SET on_call = false WHERE name = 'Bob'");

            // T1 commits first -> succeeds!
            t1.execute("COMMIT");

            // T2 attempts to commit -> SSI detects rw-antidependency cycle (T1 --rw--> T2 --rw--> T1) and ABORTS T2!
            boolean writeSkewAborted = false;
            String abortReason = "";
            try {
                t2.execute("COMMIT");
            } catch (SerializationException ex) {
                writeSkewAborted = true;
                abortReason = ex.getMessage();
            }

            check(writeSkewAborted, "SSI MUST detect and abort Doctor On-Call Write Skew!");
            long remainingOnCall = (Long) db.execute("SELECT COUNT(*) FROM doctors WHERE on_call = true").rows().get(0)[0];
            check(remainingOnCall == 1L, "Hospital invariant violated! Expected 1 doctor on call, got " + remainingOnCall);
            String who = (String) db.execute("SELECT name FROM doctors WHERE on_call = true").rows().get(0)[0];
            check(who.equals("Bob"), "Bob must remain on call after T2 abort");

            System.out.println("  4d. Doctor On-Call Write Skew Prevented by SSI: PASS");
            System.out.println("      Aborted T2 reason: " + abortReason);
            System.out.println("      Invariant preserved: remaining on_call = " + remainingOnCall + " (" + who + ")");
        }

        // --- 4e. Predicate-Insert Write Skew Prevented by SSI SIREAD Predicate Locks ---
        {
            Database db = new Database();
            db.execute("CREATE TABLE bookings (id INT PRIMARY KEY, room INT, slot INT)");

            Session t1 = db.openSession();
            Session t2 = db.openSession();
            t1.execute("BEGIN");
            t2.execute("BEGIN");

            // Both check room 101 slot 9 is empty.
            long c1 = (Long) t1.execute("SELECT COUNT(*) FROM bookings WHERE room = 101 AND slot = 9").rows().get(0)[0];
            long c2 = (Long) t2.execute("SELECT COUNT(*) FROM bookings WHERE room = 101 AND slot = 9").rows().get(0)[0];
            check(c1 == 0L && c2 == 0L, "Room should be empty initially");

            // Both insert disjoint primary keys for the same room/slot!
            t1.execute("INSERT INTO bookings VALUES (1, 101, 9)");
            t2.execute("INSERT INTO bookings VALUES (2, 101, 9)");

            t1.execute("COMMIT");
            boolean phantomSkewAborted = false;
            try {
                t2.execute("COMMIT");
            } catch (SerializationException ex) {
                phantomSkewAborted = true;
            }
            check(phantomSkewAborted, "SSI predicate lock MUST abort concurrent double-booking INSERT write skew!");
            long finalBookings = (Long) db.execute("SELECT COUNT(*) FROM bookings WHERE room = 101 AND slot = 9").rows().get(0)[0];
            check(finalBookings == 1L, "Exactly 1 booking must survive, got " + finalBookings);
            System.out.println("  4e. Phantom-Insert Write Skew Prevented by SSI Predicate Locks: PASS (1 booking survived)");
        }

        System.out.println("  PASS: All MVCC & Serializable Snapshot Isolation guarantees verified.\n");
    }

    public static void main(String[] args) {
        System.out.println("MVCC + Serializable Snapshot Isolation SQL Engine (Java 21 stdlib only)\n");
        testComplexSql();
        testExplainOptimizer();
        testBPlusTreeBenchmark();
        testAcidMvccSsi();
        System.out.println("All SQL, Optimizer, B+Tree, MVCC, and SSI tests PASSED!");
    }
}
