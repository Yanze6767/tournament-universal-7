"""Complete Paley/carousel overlap representatives for thirteen vertices."""

from itertools import combinations, permutations
from functools import cache


SIZE = 7
QUADRATIC = {1,2,4}
CAROUSEL = {1,2,3}


def arc(i,j,differences):
    return (j-i) % SIZE in differences


@cache
def group(differences):
    return [p for p in permutations(range(SIZE))
            if all(arc(i,j,differences) == arc(p[i],p[j],differences)
                   for i,j in combinations(range(SIZE),2))]


def join_orbits(size, converse):
    pa = group(frozenset(QUADRATIC))
    ca = group(frozenset(CAROUSEL))
    assert len(pa) == 21 and len(ca) == 7
    all_orbits = []
    for r in range(14-size,7):
        candidates = set()
        for left in combinations(range(SIZE),r):
            target = tuple(arc(left[i],left[j],QUADRATIC) for i,j in combinations(range(r),2))
            for right in permutations(range(SIZE),r):
                actual = tuple(arc(right[i],right[j],CAROUSEL) for i,j in combinations(range(r),2))
                if target == actual:
                    candidates.add(tuple(zip(left,right)))
        while candidates:
            rep = min(candidates)
            orbit = set()
            for p in pa:
                for q in ca:
                    orbit.add(tuple(sorted((p[i],q[j]) for i,j in rep)))
                    # Reverse every host arc and apply a Paley and carousel converse map.
                    if converse:
                        orbit.add(tuple(sorted((-p[i]%SIZE,-q[j]%SIZE) for i,j in rep)))
            candidates.difference_update(orbit)
            all_orbits.append(rep)
    return all_orbits


def normalize_converse(values, edges, overlap, from_carousel, size, inside_union=False):
    """Fix one free arc when a relabelled reversal can flip it in place."""
    after_anchor = 14-len(overlap)
    for p in group(frozenset(QUADRATIC)):
        for q in group(frozenset(CAROUSEL)):
            if tuple(sorted((-p[i]%SIZE,-q[j]%SIZE) for i,j in overlap)) != overlap:
                continue
            mapping = {i:-p[i]%SIZE for i in range(SIZE)}
            mapping.update({from_carousel[j]:from_carousel[-q[j]%SIZE] for j in range(SIZE)})
            mapping.update({j:j for j in range(after_anchor,size)})
            assert len(set(mapping.values())) == size
            relabelled = dict(zip(edges,values))
            for (i,j), value in zip(edges,values):
                u,v = mapping[i],mapping[j]
                image = relabelled[min(u,v),max(u,v)]
                assert image == (str(1-int(value)) if u < v and value != "?" else value)
            for k in reversed(range(len(edges))):
                i,j = edges[k]
                if values[k] == "?" and mapping[i] == i and mapping[j] == j and (
                    not inside_union or j < after_anchor
                ):
                    values[k] = "1"
                    return


def regular_schedule(size, converse=True, fix_converse=False, normalize_outside=False):
    assert converse or not fix_converse
    plan = []
    edges = list(combinations(range(size),2))
    for index, overlap in enumerate(join_orbits(size, converse)):
        from_carousel = {c:p for p,c in overlap}
        from_carousel.update(zip([c for c in range(SIZE) if c not in from_carousel],
                                 range(7,14-len(overlap))))
        inverse = {host:source for source,host in from_carousel.items()}
        values = []
        for i,j in edges:
            fixed = []
            if j < SIZE:
                fixed.append(arc(i,j,QUADRATIC))
            if i in inverse and j in inverse:
                fixed.append(arc(inverse[i],inverse[j],CAROUSEL))
            assert len(set(fixed)) <= 1
            values.append(str(int(fixed[0])) if fixed else "?")
        if fix_converse:
            normalize_converse(values, edges, overlap, from_carousel, size, normalize_outside)
        name = f"reg-{len(overlap)}-{index:02}"
        outside = list(range(14-len(overlap),size))
        if not normalize_outside or len(outside) < 2:
            plan.append((name, "".join(values)))
            continue
        positions = [edges.index(pair) for pair in combinations(outside,2)]
        assert all(values[pos] == "?" for pos in positions)
        transitive = values.copy()
        for pos in positions:
            transitive[pos] = "1"
        plan.append((name+"-T", "".join(transitive)))
        if len(outside) == 3:
            cycle = transitive.copy()
            cycle[positions[1]] = "0"
            from_zero = [edges.index((0,v)) for v in outside]
            assert all(cycle[pos] == "?" for pos in from_zero)
            for word in ("000","100","110","111"):
                for pos, bit in zip(from_zero,word):
                    cycle[pos] = bit
                plan.append((name+"-C"+word, "".join(cycle)))
    return plan
