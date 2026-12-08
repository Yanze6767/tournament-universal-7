# References and attribution

The prior literature gives the lower bound of 13 and the construction on 14 vertices. The mathematical argument in this repository supplies the remaining exclusion at order 13. See [PROOF.md](PROOF.md) for the proof and [references.bib](references.bib) for importable bibliographic entries.

## Universal tournaments

1. Tianwei Zhang and Stefan Szeider. *Searching for Smallest Universal Graphs and Tournaments with SAT*. CP 2023, LIPIcs 280, 39:1–39:20. Section 7.4.2 excludes order 12 and reports unresolved SAT runs at orders 13 and 14. [DOI](https://doi.org/10.4230/LIPIcs.CP.2023.39)
2. Harshit Verma. *A New Upper Bound for 7-Universal Tournaments*. arXiv:2610.06891v2, revised 30 October 2026. Table 1 is the explicit witness copied into [known14.txt](known14.txt) and checked in Python and Lean. [Preprint v2](https://arxiv.org/abs/2610.06891v2) · [Table 1](https://arxiv.org/html/2610.06891v2#S2)
3. Slop Dealer Research. *Machine-checked lower bound \(t(7)>12\) via fourteen amalgam cubes*. Technical report MF-197, 6 September 2026. It uses the same Paley and carousel anchor pair and reports 15 overlap classes at order 13. It certifies the order-12 exclusion. [MF-197](https://slopdealer.com/research/papers/mf-197/)
4. Slop Dealer Research. *Search wall for the smallest 7-universal tournament at order 13*. Technical report ML-090, 6 September 2026. Its two full SAT runs stopped at 1,800 seconds. It also records the incremental search and the limits of its smaller pattern sets. [ML-090](https://slopdealer.com/research/papers/ml-090/)
5. Slop Dealer Research. *Automorphism group structure of 7-universal tournaments on 13 vertices*. Technical report MF-198, 6 September 2026. Its automorphism restriction is prior work for the conditional structure results in [structure_asymmetry.md](structure_asymmetry.md). [MF-198](https://slopdealer.com/research/papers/mf-198/)

The computation in this repository starts from the two-anchor reduction. It further uses global arc reversal and outside-vertex relabeling. An exact bitset filter enumerates every surviving completion, and the native checker counts its induced types.

## Formal verification

6. Leonardo de Moura and Sebastian Ullrich. *The Lean 4 Theorem Prover and Programming Language*. CADE 28, LNCS 12699, pp. 625–635, 2021. The formalization uses Lean 4.36.0 as pinned in [lean-verify/lean-toolchain](lean-verify/lean-toolchain). [DOI](https://doi.org/10.1007/978-3-030-79876-5_37) · [Lean 4.36.0 release](https://github.com/leanprover/lean4/releases/tag/v4.36.0)

## Citing this repository

Use the repository citation in [CITATION.cff](CITATION.cff) and record the exact Git commit you used. Cite Zhang and Szeider for the published order-12 exclusion, Verma for the order-14 construction, and MF-197 when discussing the attribution of the two-anchor reduction.
