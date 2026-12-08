# LRAT evidence archives

## Replay the published certificates

The [certificate release](https://github.com/Yanze6767/tournament-universal-7/releases/tag/lrat-certificates-v1) provides the ZIP parts, the [asset index](https://github.com/Yanze6767/tournament-universal-7/releases/download/lrat-certificates-v1/proof-assets.json), and the [replay metadata bundle](https://github.com/Yanze6767/tournament-universal-7/releases/download/lrat-certificates-v1/replay-metadata.zip). Extract the metadata bundle into `release-metadata/`. It contains `selected-sat-cover.json`, `selected-splits.json`, and the audit logs. Verify the metadata against [its recorded SHA-256 values](results/archive-metadata-SHA256SUMS) and the downloaded ZIPs against [the archive checksums](results/proof-archives-SHA256SUMS).

Build the [Lean checker](checker/README.md). Extract the generic `proofs-*.zip` files into a common `proof-root/`, keeping their internal paths. From `independent-lrat`, replay the selected cover for the 22 generic cases with the following command. On Windows use `check-lrat.exe`.

~~~sh
python -B select_archive.py replay release-metadata/selected-sat-cover.json \
  --root proof-root --checker checker/.lake/build/bin/check-lrat --workers 4
~~~

To replay a single generic case, run the following Python snippet from the same directory. It lists the ZIPs to download and writes a case manifest that retains its complete selected cover. Change `case_name` to select a different case.

~~~python
from pathlib import Path
import json

case_name = "p2-02"
metadata = Path("release-metadata")
index = json.loads((metadata / "proof-assets.json").read_bytes())
manifest = json.loads((metadata / "selected-sat-cover.json").read_bytes())
record, = [row for row in manifest["cases"] if row["case"] == case_name]
manifest["requested_cases"] = [case_name]
manifest["cases"] = [record]
manifest["audit_sources"] = {case_name: manifest["audit_sources"][case_name]}
Path(f"selected-{case_name}.json").write_text(json.dumps(manifest), encoding="utf-8")
for part in index["assets"]:
    if part["case"] == case_name:
        print(part["file"])
~~~

Extract the listed ZIPs into `proof-root/`. Use the case manifest in the replay command. Add `--limit 1` for a one-certificate smoke check and omit it for the whole case. Each replay independently rebuilds the DIMACS, verifies the archived LRAT, and runs the Lean checker. The metadata bundle also supplies the signed splits for the separate [Lean split-cover check](checker/README.md#verify-split-coverage).

Extract the [overlap-one dossier](https://github.com/Yanze6767/tournament-universal-7/releases/download/lrat-certificates-v1/overlap-one-r1.zip) into a separate `r1-root/`. Replay its 78 certificates from `independent-lrat` as follows.

~~~sh
python -B portfolio/audit_r1.py r1-root/portfolio/whole.json r1-root/portfolio/r1-campaign \
  --checker checker/.lake/build/bin/check-lrat
~~~

## Inventory a local campaign

To inventory the accepted artifacts, run the following from this directory.

~~~sh
python -B proof_archive.py
python -B proof_archive.py p2-02-cert p2-02-retry p2-02-tail --verify-first 2
~~~

The inventory includes successful entries from completed ledger rows. It checks the physical byte size of each cited archive. The optional sample check also reads the payload in bounded chunks and verifies the exact uncompressed length and SHA-256. The file count can include repeated proofs and refined leaves. The reported times are summed successful per-worker observations. Use the independent case-cover audit to establish mathematical coverage.

## Select and replay a local cover

The original campaign ledgers are required to compute a new selection.

~~~sh
python -B select_archive.py select p2-02-release.json p2-02-cert p2-02-retry p2-02-tail \
  --case p2-02 --require-complete
python -B select_archive.py replay p2-02-release.json --checker checker/.lake/build/bin/check-lrat --workers 4
~~~

Selection reads the ledgers and produces a new manifest. It groups receipts by the exact guard basis, prefers the smaller archive for duplicate assignments, and discards a split receipt only when the remaining receipts still cover its whole guard. The guard inventory is regenerated independently. Each selected guard retains a complete cover, even if some guards of its parent case are open. The option `--require-complete` requires every guard of every requested case.

The selector accepts explicitly unpruned recipes suitable for the independent CNF regenerator. Use default inputs to search the recognized generic partition journals and `--case` to narrow the scope. Overlap one has its separate [78-proof dossier](portfolio/R1_PROOF.md). Each manifest receipt records the relative proof path and both the CNF and raw LRAT SHA-256 identifiers. No proof files are moved or deleted.

Replay independently regenerates the guards and DIMACS, streams each proof with hash and length validation, and runs the Lean checker. Use `--limit 1` for a bounded sample. A whole-case replay requires all selected receipts. The parallelism of a full replay can be set with `--workers` to match available memory.

## Check campaign completion

~~~sh
python -B status_check.py
python -B status_check.py --require-final
~~~

Both commands report the expected and receipt-covered guards per case. A complete union of solver receipts still requires an independent persisted audit. For each audit, the status check matches the case and receipt recipes and recomputes exhaustive split coverage. Older rows without hashes or signed splits count toward coverage only when their available metadata determines a single split region. The status check uses ledger and file metadata. Full verification requires independent CNF regeneration, checking archived proof bytes, and replaying the Lean checker as above.

The finalization command independently regenerates the agreed inventory of 19,218 guards across 23 cases and exits unsuccessfully until every case has a structurally valid independent audit. It reads `p1-01-independent-audit.json` for the overlap-one dossier, `p2-02-independent-audit.jsonl` for the one-off overlap-two audit, and the other case logs from `completed-audits/`. For `p3-01-t`, it requires `p3-01-t.guard-reversal.jsonl` on the signed guard basis. Use `python -B status_check.py --derive-inventory` to print the independently regenerated inventory.

## Rebuild the release archives from a local campaign

~~~sh
python -B status_check.py --require-final
python -B select_archive.py select selected.json --audited-only
python -B export_split_covers.py selected.json > selected-splits.json
python -B package_proofs.py selected.json release-assets
~~~

1. Freeze a complete cover using `--audited-only`. It binds each selected receipt to a uniquely identified result from an independent replay and pins the agreed guard basis. Keep the case, guard, split values, required type codes, encoding options, generator and checker versions, and exact CNF and LRAT hashes with each record. The Lean [split-cover verifier](checker/README.md) can check the exported guard regions separately.
2. Keep each accepted LRAT under its selected archive path. The packer checks its raw size and hash and writes uncompressed ZIP parts strictly smaller than 1 GiB, preserving the bytes of each gzip proof. The asset index includes SHA-256 for the parts, their entries, and the selected manifest. A reviewer can fetch and verify one case at a time. GitHub accepts individual release attachments under 2 GiB. [GitHub release limits](https://docs.github.com/en/repositories/releasing-projects-on-github/about-releases)
3. Supply the manifest, generator, audit, and pinned Lean checker alongside the paper's source. Package the proofs by case in independently hashed archive parts for a versioned artifact deposit. Keep the exact catalogue and DIMACS inputs reproducible from the published recipe and auditable against their hashes. [arXiv ancillary-file documentation](https://info.arxiv.org/help/ancillary_files.html)
4. For replay, extract the parts under a common root and give that path to `select_archive.py replay` with `--root`. The replayer regenerates the DIMACS and streams each verified raw proof into a temporary file for the Lean checker. Replay the separate overlap-one dossier using its own manifest and proofs.

Current runs use gzip level 1 for inexpensive online storage. On two archived samples with 1.46 MB and 1.01 MB of raw LRAT, level 6 reduced the compressed sizes from 709,919 to 692,831 bytes and from 486,907 to 478,149 bytes. Level 9 took longer and yielded slightly larger files on both samples. The sample suggests keeping level 1 during the campaign and measuring any later repacking against the selected cover.

## Optional proof trimming

A structural trimmer such as `lrat-trim` can propose a different proof with the original DIMACS input. Keep the input CNF byte-for-byte identical. Check the candidate proof with the same Lean executable, then record its own raw and compressed lengths and hashes. Prefer the smaller accepted archive. A trim error or rejected candidate leaves the original artifact available. [Upstream LRAT trimmer](https://github.com/arminbiere/lrat-trim)

The trimmer at commit `423194927df747528d5b7364806b5b77b2660c12` was tested on three sample proofs. The accepted trimmed gzip sizes were 868,330, 2,363,062, and 518,331 bytes, compared with 709,919, 2,492,421, and 486,907 bytes for the original proofs. All three candidates passed Lean replay with their original CNFs. These mixed results support comparing the final stored sizes before choosing between proof files.

The Lean 4.36.0 verifier still materializes and parses each proof it checks. Streaming SHA-256 bounds the memory of the archive reader. Splitting the archive preserves per-leaf checking and avoids creating a monolithic proof input.
