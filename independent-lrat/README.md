# Independent SAT certification of the order-13 exclusion

The task and acceptance criteria are in [OBJECTIVE.txt](OBJECTIVE.txt). The SAT chain uses no data from the original C++ enumeration. It builds mathematical cases and CNFs from definitions, runs an external SAT solver, and checks each UNSAT proof with Lean.

## Verification chain

1. [sat_cases.py](sat_cases.py) derives the 23 normalized anchor cases directly from the arcs of the Paley and carousel tournaments. Its audit checks 2,107 admissible joins and their relabeling witnesses. [Coverage argument](CASE_DECOMPOSITION.md) · [Lean overlap and normalization audit](checker/OverlapAudit.lean)
2. [encode.py](encode.py) generates compatible placements of required seven-vertex tournaments. A selector implies the edge literals in its placement. One disjunction per required type demands at least one valid placement. Any universal tournament extending the case satisfies the formula by choosing witnesses for those types.
3. [partition.py](partition.py) splits an anchor case by the placements of one further required tournament. The uniform outer triangles admit the checked rotation action in [guard_rotation.py](guard_rotation.py). Hard cases can be subdivided along individual free edges. The journal retains the exact cube of each successful check, including the values of both polarities where a binary split is used.
4. CaDiCaL 2.1.2 writes binary LRAT. [The Lean checker](checker/README.md) reads the exact DIMACS and LRAT, and its soundness theorem gives UNSAT for the parsed formula on acceptance. [Encoding.lean](checker/Encoding.lean) proves the abstract selector encoding and split coverage. The concrete Python encoding and case cover have separate independent audits.
5. [audit_partition.py](portfolio/audit_partition.py) regenerates the placements by extending injective vertex maps, rebuilds DIMACS, checks the recorded hashes, and can replay Lean. [Audit instructions](portfolio/PARTITION_AUDIT.md)

The complete overlap-one case uses a smaller, separately audited cover of 78 guards under residual anchor symmetries. [Overlap-one proof](portfolio/R1_PROOF.md)

## Reproduce an example

From this directory with Lean 4.36.0 installed through elan, build the checker and its abstract encoding lemmas.

~~~sh
cd checker
lake build
lake build Encoding OverlapAudit
cd ..
python -B sat_cases.py --audit
python -B partition.py --ids p2-02 --sample 4 --workers 4 --output sample
~~~

The core producer and auditor use Python 3.11 or newer and the standard library. The Python producer defaults to the CaDiCaL executable distributed in that Lean toolchain and the newly built checker. If that installation is elsewhere, supply the two paths with `--solver` and `--checker`. Optional pilot programs and the vectorized inventory command have their own Python package dependencies.

Use `--compact` to retain compressed LRAT with reproducible DIMACS inputs, rather than saving both raw files. Use `--campaign-seconds` for a wall-clock budget, `--resume` to skip covered subcubes, and `--max-free` to split harder leaves. For final coverage, run the independent auditor over all related ledgers with `--require-complete` and the path to the Lean checker.

## Continue a campaign

Keep each wave directory alongside its ledger and compressed certificates. The supervisor finds existing proof receipts, resumes outstanding cases, and changes the split depth for repeated timeouts. The audit monitor checks each newly closed case in full.

~~~sh
python -B continue_campaign.py --plan --guard-reversal
python -B -u continue_campaign.py --workers 12 --wave-seconds 480 --guard-reversal
python -B -u audit_completed.py --follow --workers 3 --guard-reversal
~~~

Run the solving and audit commands in separate terminals. Configure the installed executables with `--solver` and `--checker` when needed. The optional signed reversal partition for p3-01-t requires the same flag in both commands. To pause cleanly, create the configured stop file and wait for the current solve wave and any active audit to finish. The stop file defaults to `STOP-CAMPAIGN`; use `--stop-file` to override it. Remove that file before restarting the two commands. Preserve the overlap-one dossier separately. Final release manifests can select a smaller checked cover and replay it independently. [Proof archives](PROOF_ARCHIVE.md)

The completed run is recorded in [PROGRESS.md](PROGRESS.md). Its [verification results](results/) include the final coverage counts, archive checksums, and replayable samples. Download the full proof parts and replay metadata from the [certificate release](https://github.com/Yanze6767/tournament-universal-7/releases/tag/lrat-certificates-v1).
