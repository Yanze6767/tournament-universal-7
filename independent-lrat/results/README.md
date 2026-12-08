# Verification results

The smallest 7-universal tournament has **14 vertices**. The upper witness contains all 456 isomorphism types among its 3,432 seven-vertex subsets. The independently generated lower-bound proof covers all 23 order-13 anchor cases and all 19,218 initial guards. An independent placement enumerator regenerated the DIMACS inputs for 37,956 successful LRAT replays. Lean checked every one. The publication selection retains a complete cover using 37,944 certificates.

| Anchor overlap | Cases | Initial guards | Selected certificates |
| --- | ---: | ---: | ---: |
| 1 | 1 | 78 | 78 |
| 2 | 3 | 2,494 | 3,861 |
| 3 | 4 | 5,608 | 10,021 |
| 4 | 15 | 11,038 | 23,984 |
| Total | 23 | 19,218 | 37,944 |

Lean checked the anchor reduction, using the finite native decisions documented in the paper, the initial guard cover, the signed refinements for all 19,140 generic guards, and propositional unsatisfiability of the audited CNFs. The two implementations of placement enumeration and DIMACS generation were compared independently for the full run. Lean also checked the connection from a tournament completion to the parsed DIMACS for four representative flat certificates. The [checker documentation](../checker/README.md) describes the formal statements and the trusted code.

- [Status report](final-audit.json) checks the persisted audit records for exact coverage. [Audit log checksums](audit-logs-SHA256SUMS) identify the 23 underlying case logs.
- [Initial guard coverage](lean-initial-guards.txt), [split coverage](lean-split-report.txt), the [signed split data](selected-splits.json.gz), and [upper-witness replay](upper-witness-replay.json) record the completed checks. The SHA-256 list identifies the signed split data after gzip decompression.
- The [empty-clause sample](../p2-01-empty-cert/) and [larger flat sample](../p2-02-cert/) can be replayed with the published [sample runner](../checker/flat_smoke.py).
- The [certificate release](https://github.com/Yanze6767/tournament-universal-7/releases/tag/lrat-certificates-v1) contains all 88 proof ZIPs, totaling 86,098,232,276 bytes. The [asset index](https://github.com/Yanze6767/tournament-universal-7/releases/download/lrat-certificates-v1/proof-assets.json) lists the ZIPs by case. The [replay metadata bundle](https://github.com/Yanze6767/tournament-universal-7/releases/download/lrat-certificates-v1/replay-metadata.zip) contains the selected cover and the underlying audit logs. See the [archive inventory](archive-summary.json), [proof archive checksums](proof-archives-SHA256SUMS), and [replay metadata checksums](archive-metadata-SHA256SUMS).

The [replay instructions](../PROOF_ARCHIVE.md) explain how to extract the generic ZIPs into a common root, regenerate DIMACS from the selection manifest, and replay the overlap-one dossier separately. The [paper and TeX source](../../paper/) describe both computational routes and the verification boundary.
