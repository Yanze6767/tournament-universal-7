# Finite anchor cases for the independent SAT check

Let \(P\) and \(C\) be tournaments on \(\mathbb Z/7\mathbb Z\). The arc \(u\to v\)
exists if \(v-u\) is in \(\{1,2,4\}\) for \(P\), and in \(\{1,2,3\}\) for \(C\).
Every 7-universal tournament contains both. Fix one embedding of each. Their
intersection induces an arc-preserving partial bijection from \(P\) to \(C\).
The intersection is nonempty because each embedding uses seven vertices of
the same 13-vertex host.

`sat_cases.py` starts from those two arc definitions. Its first enumeration
indexes every ordered subset of \(C\) by its complete induced arc word and
looks up each increasing subset of \(P\) in that index. An independent
backtracking enumeration matches each new vertex against all earlier arcs
and compares its complete set of partial injections with the indexed set.
Both yield the counts in this table.

| Intersection size | Raw partial bijections | Up to relabeling | Up to relabeling and global reversal |
| ---: | ---: | ---: | ---: |
| 1 | 49 | 1 | 1 |
| 2 | 441 | 3 | 3 |
| 3 | 1,029 | 7 | 4 |
| 4 | 588 | 4 | 3 |
| 5, 6, 7 | 0 | 0 | 0 |

For a fixed orientation, independently relabel each anchor by any of its
automorphisms. Global arc reversal is also allowed because every seven-point
type reverses to another type in the universally required family. Following
a global reversal, apply an isomorphism from each reversed anchor to the
original. The enumerator finds all such maps and all automorphisms by testing
the \(7!\) permutations against the arc definitions. For each of the 2,107
compatible raw overlap maps, `--audit` checks an explicit permutation of all
13 labels, with a reversal indicator, carrying the complete fixed arcs of a
representative to those of the raw join.

For each representative place \(P\) on the first seven vertices and put the
vertices exclusive to \(C\) in the following labels. In some templates an
arc-reversing permutation of the union fixes both endpoints of a free arc in
that union. Then the corresponding reversed and relabeled copy has the
opposite direction on precisely that chosen arc, so one may prescribe its
direction. Each such restriction has its actual permutation and chosen arc
in the output. The generator tests that the permutation reverses and
preserves the set of fixed anchor arcs and fixes the two endpoints.

Every vertex outside the anchor union can be freely relabeled. On two such
vertices, choose the single arc to point forward. On three, there are two
possible induced tournaments up to isomorphism. Label them in transitive
order or as the directed 3-cycle with arcs \(u\to v\), \(v\to w\), \(w\to u\)
on increasing labels \(u<v<w\). In the cyclic case, rotate the three
vertices to put the arc trace from vertex 0 in the list
`000`, `001`, `011`, `111`. These are the four rotations classes, one for
each possible number of outgoing arcs. The audit checks every complete local
configuration under every permutation of the outside vertices. Outside
relabeling preserves every arc inside the union, including the prescribed
arc. The 11 overlap representatives thus give 23 normalized cases.

```sh
python -B sat_cases.py --audit
python -B sat_cases.py
```

Each output record includes the fixed arcs, actual embeddings, and
reversing permutation when used. The cube word uses the arc positions
\((u,v)\), \(u<v\), in lexicographic order, with 1 for \(u\to v\), 0 for
\(v\to u\), and ? for an unrestricted pair.
