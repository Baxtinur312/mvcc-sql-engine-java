# MVCC + Serializable Snapshot Isolation SQL Database Engine (Zero-Dependency Java 21)

A single-file (`MvccSqlEngine.java`), zero-dependency transactional relational SQL database engine built strictly with the Java 21 standard library.

## Architecture

1. **SQL Lexer & Recursive-Descent Parser**
   - DDL: `CREATE TABLE` (`INT`, `DOUBLE`, `TEXT`, `BOOLEAN`, `PRIMARY KEY`), `CREATE [UNIQUE] INDEX`
   - DML: `INSERT INTO ... VALUES`, `UPDATE ... SET ... WHERE`, `DELETE FROM ... WHERE`
   - Queries: `SELECT` (projections, `AS` aliases, `WHERE` with `AND`/`OR`/`NOT`/`IS [NOT] NULL`/comparisons/arithmetic, `INNER JOIN ... ON`, `GROUP BY`, `COUNT`/`SUM`/`AVG`/`MIN`/`MAX`, `ORDER BY ... ASC|DESC`, `LIMIT`), `EXPLAIN`
   - Transactions: `BEGIN`, `COMMIT`, `ROLLBACK` (plus implicit auto-commit outside explicit transactions)

2. **Generic B+Tree Index (`BPlusTree<K extends Comparable<K>, V>`)**
   - Configurable order (default order 32), automatic leaf & internal node splitting with parent promotion, multi-value key buckets for non-unique indexes, and linked leaf chains (`LeafNode.next`) for `O(log N + K)` range scans.

3. **Cost-Based Query Optimizer (`QueryOptimizer`)**
   - **Predicate Pushdown**: decomposes `WHERE` and `ON` clauses into conjunctive terms and pushes single-table predicates directly to base scans.
   - **Cost-Based Access Path Selection**: compares estimated `SeqScan` cost against B+Tree `IndexScan` cost (tree height + selectivity-adjusted leaf traversal) for equality and range predicates.
   - **Cost-Based Join Selection**: chooses `HashJoin` (building the hash table on the smaller estimated input) for equi-joins when cheaper than `NestedLoopJoin`, and falls back to `NestedLoopJoin` for non-equi predicates.
   - **`EXPLAIN` Plan Trees**: outputs the full physical operator tree with estimated rows, estimated cost, pushed-down filters, and B+Tree range bounds.

4. **Volcano Iterator Execution Engine (`Operator`)**
   - Pull-based `open()` / `next()` / `close()` execution pipeline:
     `SeqScanOperator`, `IndexScanOperator`, `FilterOperator`, `HashJoinOperator`, `NestedLoopJoinOperator`, `AggregateOperator`, `SortOperator`, `LimitOperator`, `ProjectOperator`.

5. **MVCC & Serializable Snapshot Isolation (SSI)**
   - **Version Chains (`xmin` / `xmax`)**: every row slot maintains version history; snapshot visibility filters uncommitted, aborted, and post-snapshot concurrent transactions (preventing dirty reads, non-repeatable reads, and phantom reads).
   - **First-Committer-Wins**: detects concurrent write-write conflicts on row modification/deletion and aborts conflicting updates to prevent lost updates.
   - **Cahill SSI Write-Skew Prevention**: tracks SIREAD row locks and SIREAD table/range predicate locks across concurrent overlapping transactions, builds the `rw`-antidependency conflict graph (`inConflicts` / `outConflicts`), and aborts on `COMMIT` whenever a dangerous structure (`T1 --rw--> T2 --rw--> T3`, including 2-cycles) would commit — preventing both classic Doctor On-Call Write Skew and Phantom-Insert Write Skew.

## Build & Run

Zero Maven/Gradle or external JARs required (Java 21+):

```bash
javac -Xlint:all MvccSqlEngine.java
java MvccSqlEngine
```

## Verified Output & Benchmarks

Measured on OpenJDK 21 (`javac -Xlint:all -Werror`, zero warnings):

```text
MVCC + Serializable Snapshot Isolation SQL Engine (Java 21 stdlib only)

=== [Test 1] Complex SQL: JOIN, GROUP BY, Aggregates, ORDER BY, LIMIT, DML ===
dept | headcount | total_sal | avg_sal | min_sal | max_sal
------------------------------------------------------------------------------------
Engineering | 2 | 340000.0 | 170000.0 | 160000.0 | 180000.0
Research | 2 | 340000.0 | 170000.0 | 165000.0 | 175000.0
  PASS: Multi-table JOIN, GROUP BY, aggregates, ORDER BY, LIMIT, UPDATE, DELETE verified.

=== [Test 2] Cost-Based Query Optimizer & EXPLAIN Plan Verification ===
  Plan A (Indexed Range + Equi-Join + Predicate Pushdown):
    Project([c.tier, o.amount]) [est_rows=21.0, est_cost=301.9]
      Sort(o.amount DESC) [est_rows=21.0, est_cost=300.8]
        HashJoin(on=o.customer_id = c.id) [est_rows=21.0, est_cost=207.2]
          Filter(pred=(c.tier = 'GOLD')) [est_rows=17.5, est_cost=55.0]
            SeqScan(table=customers as c) [est_rows=50.0, est_cost=50.0]
          IndexScan(table=orders as o, index=idx_orders_amount(amount), range=[4500.0..4800.0]) [est_rows=40.0, est_cost=77.9]

  Plan B (Unindexed Filter + Non-Equi Join):
    Limit(10) [est_rows=10.0, est_cost=5892.5]
      Project([c.id, o.id]) [est_rows=1750.0, est_cost=5892.5]
        NestedLoopJoin(on=(c.id < o.customer_id)) [est_rows=1750.0, est_cost=5805.0]
          Filter(pred=(c.tier = 'GOLD')) [est_rows=17.5, est_cost=55.0]
            SeqScan(table=customers as c) [est_rows=50.0, est_cost=50.0]
          SeqScan(table=orders as o) [est_rows=500.0, est_cost=500.0]
  PASS: Cost-based IndexScan/SeqScan, HashJoin/NestedLoopJoin, and Predicate Pushdown verified.

=== [Test 3] B+Tree 10,000-Row Range-Query Correctness & Speedup Benchmark ===
  10,000 rows | 150 range queries | Matched rows: 7554 (exact match)
  SeqScan:    399.62 ms
  IndexScan:   17.32 ms (B+Tree height=3)
  Speedup:   23.08x
  PASS: B+Tree 10,000-row range-query correctness & speedup verified.

=== [Test 4] ACID / MVCC / Serializable Snapshot Isolation (SSI) Suite ===
  4a. Dirty Reads Prevented: PASS (uncommitted 9999 hidden, rollback restored 1000)
  4b. Non-Repeatable & Phantom Reads Prevented: PASS (T1 snapshot isolated: qty=50, count=2)
  4c. Lost Update (Write-Write Conflict) Prevented: PASS (T2 aborted via First-Committer-Wins, balance=1200)
  4d. Doctor On-Call Write Skew Prevented by SSI: PASS
      Aborted T2 reason: SSI Write Skew detected (dangerous structure pivot tx=4, in=[3], out=[3])
      Invariant preserved: remaining on_call = 1 (Bob)
  4e. Phantom-Insert Write Skew Prevented by SSI Predicate Locks: PASS (1 booking survived)
  PASS: All MVCC & Serializable Snapshot Isolation guarantees verified.

All SQL, Optimizer, B+Tree, MVCC, and SSI tests PASSED!
```

## Directory Contents

- `MvccSqlEngine.java` — Complete SQL engine + built-in verification & benchmark suite
- `README.md` — Architecture overview and verified results
