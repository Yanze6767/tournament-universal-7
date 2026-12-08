# The minimum order is fourteen

A tournament is 7-universal if every tournament of order seven occurs as an induced subtournament. Verma's published adjacency matrix gives a 7-universal tournament on fourteen vertices. A direct catalogue and subset calculation confirms that it contains all 456 isomorphism types. [Verma, *A New Upper Bound for 7-Universal Tournaments*, Table 1](https://arxiv.org/html/2610.06891v2#S2)

This proof rules out order thirteen by exhaustive case analysis. Adding vertices with arbitrary arc directions preserves universality, so excluding order thirteen also excludes every smaller order. The published SAT result at order twelve provides an independent lower bound. [Zhang and Szeider, CP 2023](https://doi.org/10.4230/LIPIcs.CP.2023.39)

Zhang and Szeider and the subsequent ML-090 report describe unresolved order-13 SAT runs. Full citations and attribution for the earlier results are collected in [References and attribution](REFERENCES.md). [Zhang and Szeider, §7.4.2](https://drops.dagstuhl.de/storage/00lipics/lipics-vol280-cp2023/LIPIcs.CP.2023.39/LIPIcs.CP.2023.39.pdf#page=16) · [ML-090](https://slopdealer.com/research/papers/ml-090/)

## Case reduction

Let \(P\) and \(C\) be the tournaments on \(\mathbb Z/7\mathbb Z\) with arc \(i\to j\) when \(j-i\) belongs to \(\{1,2,4\}\) and \(\{1,2,3\}\), respectively. Any universal tournament embeds both. Fix the labels of a copy of \(P\) as \(0,\ldots,6\). If the two copies overlap in \(r\) vertices, their union occupies \(14-r\) vertices, so \(r\geq 1\).

The overlap determines an arc-preserving bijection between an \(r\)-subset of \(P\) and an \(r\)-subset of \(C\). For each \(r\) between one and seven, the generator enumerates all \(r\)-subsets of \(P\) and every ordered \(r\)-tuple of distinct vertices of \(C\), keeping exactly the bijections that preserve all arcs on the overlap. Relabelings of each anchor act on these maps. Global arc reversal also preserves universality. The map \(x\mapsto-x\) takes each individual anchor to its converse, so this gives a further paired action on overlap maps. The orbit representative and the two anchors determine every arc internal to either anchor. The remaining arc directions are independent binary variables.

Enumerating all \(7!\) permutations gives 21 automorphisms of \(P\) and 7 of \(C\). MF-197 uses this anchor pair for the order-12 exclusion and already records 15 overlap classes at order 13 under anchor automorphisms. Including global reversal gives \(1,3,4,3\) representatives for \(r=1,2,3,4\), with none for \(r\geq5\). [MF-197](https://slopdealer.com/research/papers/mf-197/)

For \(r=4\) the three vertices outside the union can be freely relabelled. Their induced tournament can be made transitive with all three upper triangle bits equal to 1, or cyclic with bits \(101\) in lexicographic pair order. In the cyclic case rotate its labels so the relation from vertex 0 to these three vertices has one of the words \(000,100,110,111\). These are the four rotation orbits of binary triples.

In two of the three \(r=4\) cases a global reversal followed by a relabeling preserves the original anchor conditions and fixes both endpoints of a free arc inside the union. This operation reverses the chosen arc. The generator verifies its action on every fixed arc, then fixes that free arc to 1. Perform this normalization before splitting on the outside vertices. Relabeling the outside vertices leaves the chosen arc unchanged. Each of the three \(r=4\) cases has five resulting subcases.

## Exact elimination of a case

Write a labelled orientation as a bit word in lexicographic order of pairs \(i<j\). A 1 at a pair means the arc points from \(i\) to \(j\). The catalogue identifies all \(2^{21}\) labelled seven-vertex words by their least word under relabeling. The independent Python method generates the unlabelled types by extending each representative one vertex at a time, canonically ordering equal-outdegree blocks. It then expands each type by all vertex permutations. This verifies all 456 classes and independently checks the table for every labelled word.

For each seven-subset in a fixed case, enumerate every labelled word consistent with the already fixed arcs. For any selected type \(j\), each such word of type \(j\) determines a partial assignment to the free arcs. These are the placements for \(j\). A completion contains \(j\) exactly when it extends at least one of its placements.

Split the free arcs into upper and lower bits. A shard fixes the upper bits. For each selected type and shard, discard placements that disagree with the fixed upper bits. The union of the remaining placements on the lower bits is exactly the set of completions containing that type. Intersect these sets across the selected types. The selected types are only necessary conditions, so every universal completion survives the intersection. The native implementation uses dense bit vectors or explicitly listed assignments to represent the same finite sets.

Finally, for every surviving assignment, inspect all \(\binom{13}{7}=1716\) subsets and count their catalogue types. The exhaustive runs cover every shard of each case. The ledger audit validates the interval partition, case constraints, table entries, and highest-scoring witnesses. The ledger is a record of execution. Replaying the enumerator checks its exclusion claims.

## Checked result

| Shared anchor vertices | Overlap representatives | Subcases used | Completions surviving initial filters | Highest score among survivors |
| ---: | ---: | ---: | ---: | ---: |
| 1 | 1 | 1 | 77,487 | 439 |
| 2 | 3 | 3 | 8,785,424 | 446 |
| 3 | 4 | 4 | 13,487,783 | 448 |
| 4 | 3 | 15 | 13,336,757 | 449 |
| **Total** | **11** | **23** | **35,687,451** | **449** |

The recorded counts refer to the chosen necessary-type filters, which differ by case. A separate 13-vertex graph from a deletion of the published witness has 450 types. The global argument requires only that no universal completion was excluded by any filter and every survivor has fewer than 456 types.

The enumeration excludes every 13-vertex graph that could be universal. The independently checked 14-vertex witness gives \(t(7)=14\).
