# Lean LRAT certificate checker

Build with `lake build` in this directory. Use the executable in
`.lake/build/bin` named `check-lrat` or `check-lrat.exe`.

```text
check-lrat instance.cnf certificate.lrat
```

Exit status zero and `s VERIFIED UNSAT` indicate that Lean's LRAT checker
accepted the certificate for the input formula. Status one indicates a rejected
inference. Status two indicates a parsing, argument, or file error. A timeout
provides no verdict.

The wrapper parses DIMACS into Lean's `Std.Sat.CNF Nat`, with a literal `N`
or `-N` referring to variable `N-1`. Clause numbering and order are preserved.
Lean's standard parser reads text or binary LRAT. The wrapper compacts sparse
proof IDs when necessary and sends the resulting proof, with deletion steps
retained, to `Std.Tactic.BVDecide.LRAT.check`. The theorem `checkBytes_sound`
states that an accepted input has an unsatisfiable parsed formula. Its checked
axiom list is `[propext, Classical.choice, Quot.sound]`.

The executable relies on Lean's compiler and runtime. The correspondence
between the input DIMACS and the intended combinatorial constraints is a
separate verification obligation. The checker does not rely on the solver or
the tournament project's C++ enumerator for UNSAT soundness.

The separate command `lake build Encoding` checks the abstract combinatorial
encoding. Its theorems give the extension of a host assignment to the
one-way selector CNF, the preservation of actual witnesses under pairwise
support pruning, the factoring law for grouping by first literals, the
soundness of extra clauses that meet every placement of a required type,
and exhaustiveness of placement and binary-variable partitions.

Run `lake build OverlapAudit` to check the overlap and normalization audit.
It proves the overlap enumerator complete for compatible injections and
checks the orbit witnesses against the defining arcs of the anchors.
`all_anchor_hosts_covered` starts from two induced anchor embeddings in
a thirteen-vertex host and proves the host can be relabeled and, where
needed, reversed to extend one of the 23 SAT cubes.
The finite checks that use compilation expose those dependencies in the
printed axiom list. The concrete DIMACS inputs are independently rebuilt
and audited separately.

## Verify split coverage

Build the standalone coverage executable with the pinned Lean toolchain and
its C driver. Run these commands from `checker`.

```sh
lean --c=SplitCover.c SplitCover.lean
leanc -O2 -o check-split-cover SplitCover.c
```

Use `check-split-cover.exe` for the output name on Windows. Build with
`leanc -O2 -leanshared` for a smaller executable that loads libraries from
the pinned Lean installation. On Windows, add the installation's `bin`
directory to `PATH` before running this build.

A JSON input is a nonempty array of guards. Each guard is an array of receipt
regions, each region an array of signed, nonzero integer arc IDs. For example,
`[[[-19],[19,-55],[19,55]],[[]]]` gives two guards, one with a mixed-depth
cover and one with a single unsplit receipt. An empty region imposes no
additional arc values. The command prints `s VERIFIED SPLIT COVER N` when
all `N` input guards are covered. It exits 1 for rejected coverage and 2 for
invalid input or an input error.

```sh
python -B ../export_split_covers.py MANIFEST.json --case p4-03-c000 > splits.json
./check-split-cover splits.json
```

The exporter validates the selected manifest and orders the guards by case ID
and guard index. An explicit `--case` limits export to that case. The `--guard`
option selects one index within the named case. The theorem `checkJson_sound`
connects acceptance to coverage of the parsed regions for every input guard.
Use the archive manifest validation to establish the guard inventory and the
correspondence between regions and formula recipes. The separate LRAT replay
checks the corresponding UNSAT claims without re-running SAT.

The Lean 4.36.0 toolchain ships CaDiCaL 2.1.2, which writes LRAT directly.

```text
cadical --lrat --binary=1 instance.cnf certificate.lrat
python smoke.py .lake/build/bin/check-lrat /path/to/cadical
```

The smoke check tests text and binary certificates, substitutes satisfiable
formulas, and probes sparse proof IDs, invalid hints, and malformed DIMACS.
The certificate checker is documented in the Lean standard library.
[Lean 4.36.0 LRAT checker source](https://github.com/leanprover/lean4/blob/v4.36.0/src/Std/Tactic/BVDecide/LRAT/Checker.lean)
