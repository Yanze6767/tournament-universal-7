# Independent audit of compact SAT receipts

The producer and auditor generate placement families by different methods.
The producer enumerates every seven-subset and every orientation consistent
with its fixed arcs, then checks the orientation's isomorphism class. The
auditor constructs all injective label maps of a given seven-vertex pattern
into the thirteen vertices, rejecting a map only when it violates a fixed
arc. Each valid map gives the term on precisely its free arcs. Collecting
distinct terms produces the set of all possible occurrence witnesses.

The SAT encoder takes a finite list of real seven-vertex types. Each type is
necessary for 7-universality, so a universal host would satisfy the resulting
formula. Choosing which types to use is a heuristic and requires no
mathematical promise about the other types. The auditor binds the actual
codes in each receipt and regenerates the exact DIMACS byte sequence, both
for direct selectors and for the factored selector trie.

For a factored selector trie, a model satisfying a term can set only the
selectors along that term's path. Each active node then has a realizing child,
and the selected edge literals hold. If a term ends at a node, all longer
terms with the same prefix are redundant. Conversely, satisfying the positive
selector clause gives a realizing child at each active branching node and so
gives one realizing term. Fixed arcs are individual unit clauses.

## Coverage

A partition record contains the guard pattern and all its compatible
placements. Every universal completion has that pattern, so it extends at
least one guard. The audit verifies that the declared lists contain exactly
the placements it independently found. In the uniform-trace outside-cycle
cases, rotating the three outside vertices preserves all fixed arcs, so it
is sufficient to retain one guard per rotation orbit. The audit independently
constructs and tests all three host permutations.

If a guard is subdivided, the split variables are distinct free arcs. The
binary part word fixes their orientations. Each possible choice is covered
when the union of the certified part words is universally true. The merger
checks this by recursively assigning both possible values of one split arc,
allowing campaigns that refined different prefixes. It uses the identifiers
and exact cubes in the receipts to bind the proof to the right subpart.

## Calls

Use the same Python environment as the producer. Supply the actual path of
the built executable to rerun LRAT checking. Pass all intended retry
directories with the extra campaign option.

~~~sh
python -B audit_partition.py audit ../p2-02-cert --also ../p2-02-retry --gaps
python -B audit_partition.py audit ../p2-02-retry --also ../p2-02-cert \
  --limit 2 --checker ../checker/.lake/build/bin/check-lrat
python -B audit_partition.py inventory all_partition_inventory.json
~~~

The gaps mode checks declared guard coverage from receipt statuses. The
content audit checks each selected formula and decompressed proof digest and
can run the Lean LRAT checker again. Request complete auditing after every
leaf of the listed cases has a verified receipt. The coverage conclusion
applies to those cases. The inventory mode uses NumPy to compute parent guard
ranks by a separate vectorized projection calculation.
