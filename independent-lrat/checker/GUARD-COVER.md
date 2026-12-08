# Guard coverage

A guard is the list of free arc literals needed for a placement of one chosen
seven-vertex tournament in a parent cube. Every seven-universal completion of
the parent realizes the chosen tournament. Lean enumerates the compatible
injections, drops the fixed arcs from each placement, and deduplicates the
resulting guard list. The executable `checkSigned` checks that each such guard
is listed in the supplied archive. Its theorem `checkSigned_sound` gives a
listed leaf respected by the same host.

An orbit-reduced archive supplies candidate relabelings and optionally a global
converse. `checkSignedOrbit` checks each usable relabeling for injectivity and
preservation of the parent. For every generated guard it then finds a listed
guard whose literals pull back to literals of the generated guard. The theorem
`checkSignedOrbit_sound` gives an equivalent oriented seven-universal host
respecting the listed leaf. This check needs neither a minimal-representative
rule nor a certificate about the full automorphism group.

`checkLeafWord_sound` identifies a parsed child cube with its parent plus a
signed guard. `exclude_of_covers` and `exclude_of_coversOrbit` turn exclusions
for all listed leaves into an exclusion for the parent. These theorems use
standard Lean axioms. Checking a partition supplies the coverage hypotheses.
The exclusions for individual leaves are separate proof inputs.

## Replay chosen archived manifests

From `independent-lrat`, use Python 3.11 or newer and Lean 4.36's `lake`. Supply
one `--case` pair per chosen case to check. The driver builds in a temporary
directory, processes the supplied cases in order, and prints the case, count of
listed leaves, and elapsed checker time.

```text
python -B checker/guard_check.py --case p2-02 p2-02-cert/partition.json --case p4-03-c000 rotation-cert/partition.json
```

With `GuardCover` already built, run `lake env lean GuardReplay.lean` in the
checker directory for direct replay. Set `TOURNAMENT_GUARD_ARCHIVE` to the
partition JSON path and `TOURNAMENT_GUARD_CASE` to the case name.
For a case reduced by converse, set `TOURNAMENT_GUARD_REVERSAL` to an array of
13 decimal labels. The driver supplies the archived `p3-01-t` witness
`[2,1,0,6,5,4,3,10,9,8,7,12,11]`, and Lean independently verifies its action.

Direct replay also accepts an optional zero-based `TOURNAMENT_GUARD_LEAF_INDEX`
and its `TOURNAMENT_GUARD_LEAF_CUBE` to check the exact parsed leaf word. The
`p2-02` test used leaf 6 and the following archived cube from
`p2-02-cert/results.jsonl`.

```text
11010011000?1101001110?1101??????110??????111??00110??0001??00011000111?11?110
```

The tested partitions include the unquotiented `p2-02` case with 883 listed
guards, the rotation-reduced `p4-03-c000` case with 295, and the
converse-reduced `p3-01-t` case with 971. Together these exercise both proof
paths and the two orbit actions used by the archived campaign.

## Replay the overlap-one dossier

The `p1-01` summary stores each guard as two masks numbered over the 36 free
arcs. `R1GuardCover` converts each mask pair to signed one-based IDs over all
78 host arcs. Lean checks all 78 distinct listed guards using the required
tournament word 65538. The six transformations multiply Paley labels by 1, 2
or 4 modulo 7, with or without simultaneous negation of both anchor labelings
and global converse. Lean checks their injectivity and preservation of the
parent cube. Their pullbacks cover every one of the 234 distinct generated
placement terms exactly as a term, and each listed guard has a pullback in
that family.

```text
python -B checker/guard_check.py --r1-summary portfolio/r1-campaign/summary.json
```

To run with already-built libraries, set `TOURNAMENT_R1_SUMMARY` to the
summary JSON path and use `lake env lean R1GuardReplay.lean` in the checker
directory. The `R1GuardCover.check_sound` theorem supplies coverage of the
overlap-one parent. Each archival leaf's exclusion is a separate input.
