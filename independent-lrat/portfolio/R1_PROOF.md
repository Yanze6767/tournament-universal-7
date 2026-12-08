# The overlap-one case

Assume a host on thirteen vertices has an induced Paley tournament and an
induced carousel tournament with exactly one common vertex. Both tournaments
are vertex-transitive, so place the common vertex at label 0 in each. Give
the Paley vertices the labels 0 through 6. Give the carousel labels 1 through
6 the host labels 7 through 12, respectively. The fixed arc directions in each
anchor are defined by the directed differences \(\{1,2,4\}\) and \(\{1,2,3\}\)
modulo seven. This leaves 36 free arcs, all of them between the two sets of
exclusive vertices.

## Covering the fixed-anchor template

The orientation code of a seven-vertex tournament uses the 21 pairs
\((i,j)\), \(i<j\), in lexicographic order. The first pair gets the least
significant bit. A set bit gives an arc from \(i\) to \(j\). Take the required
tournament of code 65538 and its converse, canonically labeled as code
524416. Universality implies the occurrence of each.

Each embedding that agrees with the fixed arcs specifies a conjunction of
signed literals on the free arcs. There are 234 distinct such conjunctions
for each of these two types. This count concerns conjunctions, independently
of how many labeled embeddings give the same conjunction. The two lists
have disjoint contents and give 468 guards in total.

Consider the following two transformations of the host.

- Multiply the Paley labels by 2 modulo seven and fix the vertices exclusive
  to the carousel. Multiplication by 2 preserves the difference set of the
  Paley tournament and fixes the common vertex.
- Reverse every arc and negate the labels of both anchors modulo seven.
  Negation takes each of the two defining difference sets to its negative.
  The combined action therefore preserves both fixed anchors. It exchanges
  the two target types.

The transformations preserve universality and map the union of the 468
guards to itself. Enumerating the orbits under both generators gives 78
representatives. Two of them fix 9 free arcs. The other 76 fix 12 free arcs.
Every universal host in this template extends one of the 468 guards, so some
transformed universal host would extend one of the 78 representatives.

## Excluding the guards

For each guard, the DIMACS formula fixes the indicated arc variables and
requires 60 actual seven-vertex types. For each type, enumerate every
compatible embedding and form the set of its conjunctions on the free arcs.
Discard the conjunctions that conflict with the guard and remove their
literals already fixed by that guard. Each retained conjunction has a fresh
selector. The selector implies every literal of the conjunction. One clause
requires at least one selector for the given type. Thus a universal host
extending the guard would give a satisfying assignment to the formula.

CaDiCaL 2.1.2 returned UNSAT for all 78 instances and generated a binary LRAT
proof for each. The separate Lean 4.36 LRAT executable checked all 78 proofs.
On the test machine this took 8.18 seconds wall time in six lanes, with 37.38
seconds summed over the recorded per-branch wall times. The sum of the file
sizes is 144,669,752 bytes for DIMACS and 84,659,228 bytes for LRAT.

The independent audit regenerates the candidate embeddings via host subsets
and labeled target words. The producer enumerates them by extending partial
injective maps. The audit also computes the guards by traversing the two
generators, then checks each clause in each DIMACS file against the
independently reconstructed placements and guard literals. It checks the
SHA-256 hashes of the formulae and proofs against the ledger. Neither
placement generator reads the original C++ type table or search outputs.

## Replay

Run the following commands in this directory with Python and the parent
project's Python dependencies available. Supply the actual paths of the two
executables.

~~~sh
python -B portfolio.py prepare --prepare-count 85 --prepare-seconds 60 whole.json
python -B certify_r1.py whole.json r1-campaign --cadical /path/to/cadical --checker /path/to/check-lrat
python -B audit_r1.py whole.json r1-campaign --checker /path/to/check-lrat
~~~

The certification driver is bounded. On a slower host, increase the solver
and checker limits or reduce concurrency. The audit requires every guard to
have a successful proof check.
