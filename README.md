# Minimum order of a 7-universal tournament

The minimum is **14**. The package supplies a reproducible exhaustive exclusion at 13 vertices, the published 14-vertex witness, and Lean formalizations of specified parts of the proof. The primary computational proof covered all 11 overlap cases, using 23 subcases after reductions. It checked 35,687,451 orientations that survived the necessary-type filters.

[Mathematical argument](PROOF.md) · [Primary audit](main_audit.json) · [Replay audit](main_replay_audit.json) · [Lean project](lean-verify/)

[References and attribution](REFERENCES.md) · [BibTeX bibliography](references.bib) · [How to cite this project](CITATION.cff)

## Independent SAT and LRAT verification

The independent SAT implementation derives the order-13 cases from the two anchors, generates the necessary placement constraints, and certifies unsatisfiability with LRAT. A separate implementation reconstructs the input formulas for replay with Lean. The Lean development also checks the theorem reducing a hypothetical universal host to the 23 cases, the mandatory placement covers, and the Boolean split covers.

[Independent verification and replay](independent-lrat/README.md) · [Verification records](independent-lrat/results/) · [LRAT certificate release](https://github.com/Yanze6767/tournament-universal-7/releases/tag/lrat-certificates-v1) · [Manuscript and LaTeX sources](paper/)

## Verify the witness and rebuild the catalogue

Run these commands in this directory using Python 3.10 or later. The catalogue data are generated locally.

~~~sh
python check_tournament.py known14.txt --require-universal --delete-vertices
python make_catalog.py .
~~~

The verifier should report 456 of 456 types and 3,432 induced seven-vertex subsets. The generated binary catalogue has SHA‑256 `160031371f672bc6fee565e102c0a139edfd71204c54e8373b28ae3fc28b7a69`.

## Replay the 13-vertex exclusion

The enumerator requires a C++20 compiler. The optimized x86 build uses BMI2 when supported. Omit `-march=native` for a portable build that also supports other architectures.

~~~sh
g++ -std=c++20 -O3 -march=native -Wall -Wextra anchor_enumeration.cpp -o anchor_enumeration.exe
python run_anchor_enumeration.py --normalize-outside --fix-converse --sieve 24 0 0 20 --sieve-batch 768 --workers 8 --seconds 180 --output replay.jsonl
python audit_enumeration.py --labels --require-complete replay.jsonl
~~~

The last command should report 11 of 11 closed templates and 2,097,152 audited labelled words. The separately completed replay used these settings and evaluated 11,894,948 surviving orientations. Its additional symmetry reductions in smaller cases and its choice of 20 necessary types account for the different count.

If a shard times out, replay it with the same inputs and a larger time limit. To resume with a separate output, use `--resume replay.jsonl --output replay-retry.jsonl` and give the audit both ledgers. Only completed shards contribute to the coverage check. Total runtime depends on the machine and number of workers.

Use the bundled ledgers to check the recorded runs without repeating the enumeration. The differential audit also compares the native dense and sparse modes with a direct literal evaluation on small faces of all 15 cases with overlap four.

~~~sh
python audit_enumeration.py --labels --require-complete main_overlap1_sieve.jsonl main_overlap2_sieve.jsonl main_overlap3_sieve.jsonl main_overlap3_retry.jsonl main_overlap4_reduced.jsonl
python audit_enumeration.py --labels --require-complete main_independent_shards.jsonl
python local_audit_r4.py --output differential-replay.json
~~~

The source-only exclusion and conditional structure theorems provide supplementary checks outside the main proof. The source-only run requires all 400 seven-vertex types without a vertex that beats all the others.

~~~sh
python run_anchor_enumeration.py --source-free --workers 4 --seconds 60 --output source-replay.jsonl
python audit_enumeration.py --source-free --labels source-replay.jsonl
~~~

[Additional structure results](structure_asymmetry.md)

## Lean

The Lean project is built separately from the C++ run using the version pinned in `lean-verify/lean-toolchain`.

~~~sh
cd lean-verify
lake build
~~~

- `TournamentUniversal.known14_universal` verifies the 14-vertex witness. Lean checks the construction of the catalogue and the semantics of its certificate. One `decide +native` computation checks the finite relabeling and embedding data. The theorem depends on Lean's standard axioms and the generated axiom `checksPass._native.decide.ax_1_1`.
- `TournamentUniversal.Lower` proves the Paley/carousel overlap bound, outside-vertex normal forms, preservation of universality under relabeling, and the semantics of the masked-assignment filters. These use ordinary kernel-checked proofs.
- `TournamentUniversal.minimum_order7_of_no13` derives the exact minimum from the 13-vertex exclusion. That exclusion is its explicit premise. It is supplied by the documented native exhaustive search. The Lean build verifies the stated reductions and upper bound.

Regenerate the supplied upper-bound data with `python generate_upper.py` from the Lean project directory. The checked array data are shipped so a Lean build requires only the pinned toolchain.
