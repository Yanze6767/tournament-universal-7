# Asymmetry of a 13-vertex 7-universal tournament

A 13-vertex tournament containing all 456 isomorphism classes of 7-vertex tournaments has a trivial automorphism group. The proof below excludes every prime-order automorphism. It leaves the existence of asymmetric 13-vertex hosts open.

Zhang and Szeider obtained the lower bound of 13 in CP 2023, and Verma gave a 14-vertex witness. The September 2026 MF-198 report previously restricted the automorphism group of a possible 13-vertex host to order 1 or 3. The four cases of order-3 automorphisms are excluded here. [Zhang and Szeider](https://doi.org/10.4230/LIPIcs.CP.2023.39) · [Verma](https://arxiv.org/abs/2610.06891) · [MF-198](https://slopdealer.com/research/papers/mf-198/)

## Prime-order automorphisms

An automorphism of order 2 would interchange two vertices and reverse the arc between them. For each prime $p\geq 5$ that can act nontrivially on 13 vertices, apply Burnside's lemma to the action on 7-subsets. If an element has $a$ cycles of length $p$ and $b=13-pa$ fixed vertices, its number of fixed 7-subsets is

$$
F_p(a,b)=\sum_{i=0}^a\binom{a}{i}\binom{b}{7-pi}.
$$

Every nonidentity power of this element has the same cycle lengths. For $p=5,7,11,13$, the respective maxima of $F_p$ are $36,1,0,0$. The corresponding orbit counts are at most $372,246,156,132$, all below 456. Each orbit contains only one induced isomorphism type. Cauchy's theorem now reduces the assertion to the four possible numbers of 3-cycles in an order-3 automorphism.

## One 3-cycle

Let the automorphism act on exactly three vertices. Their induced tournament is a directed triangle $M$. Every outside vertex is fixed, so it either beats all of $M$ or loses to all of $M$. Contract $M$ to a single vertex to obtain an 11-vertex tournament $Q$.

In any induced copy that includes exactly two vertices of $M$, those two vertices form a homogeneous pair. A copy that includes all of $M$ has a homogeneous directed triangle. A homogeneous subset is one whose vertices all have the same arc direction to each individual vertex outside the subset. Thus every 7-vertex type with neither a homogeneous pair nor a homogeneous directed triangle must already occur in $Q$. Direct enumeration gives 233 such types, including the two cyclic tournaments with directed differences $\{1,2,4\}$ and $\{1,2,3\}$ modulo 7, called Paley and carousel, respectively.

Fix these latter two patterns in $Q$. Their intersection contains at least three vertices. The verifier tries every pair of same-sized subsets of the anchors and every bijection between those subsets. It retains the arc-preserving bijections, up to the independent rotations of the carousel and affine permutations with square multiplier of the Paley tournament. These are automorphisms of the respective patterns, so every possible overlap has a representative. The generated match counts are 7 and 4 for intersections of sizes 3 and 4, and zero for larger intersections. This reproduces the relevant part of the September amalgam count. [MF-197](https://slopdealer.com/research/papers/mf-197/)

At intersection size $r$, the anchors fix $42-\binom{r}{2}$ arcs. The verifier independently completes every remaining arc of the 11-vertex quotient, for a total of $7\cdot 2^{16}+4\cdot 2^{19}=2{,}555{,}904$ completions. The maximum number of required types appearing in a completion is 168. Hence $Q$, and therefore the host with the three-vertex module, cannot meet the requirement.

## Two, three, or four 3-cycles

Fix the automorphism $g=(0\ 1\ 2)(3\ 4\ 5)\cdots$ with the specified number of cycles. The remaining vertices are fixed. Each orbit of unordered pairs supplies one binary orientation choice. Orient one ordered pair and propagate the direction by $g$. Its third power is the identity and neither nonidentity power can reverse an unordered pair. This parametrizes every $g$-invariant host.

In a transitive 7-subtournament each moving 3-cycle contributes at most two vertices, because the three vertices in an orbit form a directed triangle. The centralizer of $g$ can reorder the 3-cycles, rotate each cycle independently, and permute the fixed vertices. Therefore sort the cyclic occupancy counts in decreasing order, choose the first vertices in each occupied cycle, and choose a prefix of the fixed vertices. Every transitive witness has this form after some permissible relabeling. The verifier tries every transitive order on the seven selected vertices in which the fixed vertices appear in increasing label order, a further normalization by permuting those fixed vertices. It converts each order into the required orientations of the unordered-pair orbits, rejecting conflicting requirements.

When a second or third anchor is used, the verifier tries all 7-subsets up to the action of $g$ and all labelled orientations of the corresponding type. These enumerate all possible occurrences because applying $g$ to a host subset preserves its orientation up to relabeling. The program intersects the resulting sets of partial assignments by a bitwise consistency test. It subsequently tries every completion of every surviving partial assignment, deduplicates full assignments, and measures the number of observed 7-vertex isomorphism classes.

| Number of 3-cycles | Required anchors | Final partial assignments | Completions before deduplication | Distinct assignments checked | Maximum observed classes |
|---:|---|---:|---:|---:|---:|
| 2 | Transitive, Paley, carousel | 50,532 | 14,752,944 | 6,291,752 | 332 |
| 3 | Transitive, Paley, carousel | 38,392 | 256,024 | 107,032 | 310 |
| 4 | Transitive | 2,568 | 1,345,536 | 1,169,920 | 308 |

A separate run for three 3-cycles using only the transitive and Paley anchors checked 4,454,052 distinct assignments, with maximum 315. Each complete run stays below 456, so the listed automorphisms are impossible.

## Further consequences for homogeneous subsets

A homogeneous triple can be either a directed triangle or a transitive triple. In the transitive case, an induced copy using two of its vertices contains a homogeneous pair. If a copy uses all three, any consecutive pair in their transitive order is still homogeneous in the copy. Thus for either orientation of the triple, contracting it must preserve all the same 233 required types. The quotient calculation excludes every homogeneous triple.

For a homogeneous subset of size $s$ between 4 and 10, consider the 197 indecomposable types on seven vertices. An induced copy that uses two or more, but not all seven, vertices of the homogeneous subset contains a proper nontrivial homogeneous subset. Therefore each indecomposable type must occur either inside the homogeneous subset or in the tournament formed by contracting it. The two tournaments offer at most $\binom{s}{7}+\binom{14-s}{7}\le 120$ subsets of size seven, so this is impossible.

For a homogeneous subset of size 11, a copy using exactly one of the two outside vertices has a global source or a global sink. There are 56 types with a source and 56 with a sink, since deleting that vertex recovers an arbitrary 6-vertex type. Exactly 12 types have both, by deleting both to recover an arbitrary 5-vertex type. Copies using both outside vertices give at most another 12 types. The only free part of such a copy is the 5-vertex type inside the homogeneous subset, since the two outside vertices have fixed relations to the subset and to each other. This leaves at least $456-(56+56-12)-12=344$ types to be realized entirely inside the homogeneous subset of size 11, with only 330 available subsets of size seven.

Consequently, the only possible sizes of proper nontrivial homogeneous subsets in a 13-vertex 7-universal tournament are 2 and 12. A homogeneous subset of size 12 leaves a global source or sink. Both cannot coexist, because the 356 types with neither would have to occur in the other 11 vertices. The branch with a global source is exactly the question of whether a 12-vertex tournament contains all 400 source-free 7-vertex types, and the sink branch is its converse. Necessity follows by deleting the source. For sufficiency, the 12-vertex tournament containing all 400 source-free types is 6-universal. Any 6-vertex type extends to a source-free 7-vertex type by adding a vertex that beats its source, if it has one, and loses to some other vertex. Appending a global source then supplies all 7-vertex types with a source.

There can be at most one homogeneous pair. Two intersecting homogeneous pairs have a homogeneous union of size three, since every outside vertex has the same direction to all three vertices. For two disjoint homogeneous pairs, contracting both gives an 11-vertex tournament containing all 233 types from the quotient calculation. Each of those types can use at most one vertex from each pair. The same calculation excludes this quotient.

A hypothetical host with a global source or sink can have no homogeneous pair. A pair containing that vertex would beat or lose to the other 11 vertices uniformly, making the complement a homogeneous 11-vertex subset. For a disjoint pair, delete the source or sink and contract the pair. The 11-vertex quotient must contain Paley and carousel, and at least $233-56=177$ of the types from the quotient calculation. At most 56 of the 233 types can use the deleted vertex because any such induced copy has a source or sink of the specified kind. The quotient calculation bounds this coverage by 168, giving a contradiction.

Every tournament that is not strongly connected admits a split into two nonempty parts with all cross-arcs directed the same way, by ordering its strongly connected components. Both parts are homogeneous. In a hypothetical universal host, the only possible split sizes are $1+12$ and $12+1$, so the host must have a global source or sink in this case.

## Reproduction

`structure_order3.cpp` builds its own table of all $2^{21}$ binary orientation codes of labelled 7-vertex tournaments. It takes the first unclassified code and applies every vertex permutation to mark that code's orbit. The table has exactly 456 classes. The deterministic checks require a C++20 compiler and no external pattern data or solver.

```powershell
g++ -std=c++20 -O3 -Wall -Wextra structure_order3.cpp -o structure_order3.exe
.\structure_order3.exe 1 28 quotient
.\structure_order3.exe 2 55 carousel
.\structure_order3.exe 3 10 carousel
.\structure_order3.exe 4 35
```

Each command must report `CLOSED`. `OPEN` means the deadline interrupted the check. `FOUND` means an actual symmetric universal host was found. `QUOTIENT_FOUND` means the weaker quotient condition has a witness, which would leave the original three-vertex-module case unresolved. Increase a deadline if required by the machine.

### Recorded closed runs

The four decisive runs completed with MinGW-w64 GCC 13.2.0. This table records the executed runs and the decisive program outputs. Later additions to the source preserve the enumeration paths used in the earlier runs.

| Arguments | Verdict | Completions | Checked | Best | Required |
|---|---|---:|---:|---:|---:|
| `1 28 quotient` | `CLOSED` | 2,555,904 | 2,555,904 | 168 | 233 |
| `2 55 carousel` | `CLOSED` | 14,752,944 | 6,291,752 | 332 | 456 |
| `3 10 carousel` | `CLOSED` | 256,024 | 107,032 | 310 | 456 |
| `4 35` | `CLOSED` | 1,345,536 | 1,169,920 | 308 | 456 |

The current `structure_order3.cpp` has SHA-256 `2b2e3f84abbfea0ead7aba07bc3faa0ab3ce45c80b116a9bc27c26d5c14818ac`.
