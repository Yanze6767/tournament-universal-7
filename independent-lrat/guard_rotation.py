"""Residual vertex symmetries of fixed 13-vertex anchor cases."""

from itertools import combinations


EDGES = tuple(combinations(range(13), 2))
ARC_IDS = {edge: index for index, edge in enumerate(EDGES, 1)}
REVERSAL_CASE = "p3-01-t"
REVERSAL_GUARD = 175
REVERSAL_PERMUTATION = (2, 1, 0, 6, 5, 4, 3, 10, 9, 8, 7, 12, 11)


def quotient_outside_rotation(cube, placements):
    """Return exact orbit representatives for the last three host labels.

    Check the full fixed/free pattern against the rotation, including all
    arcs inside the anchor union and the arcs from vertex 0 to the triangle.
    The caller can use an arbitrarily selected required seven-vertex type.
    """
    if len(cube) != len(EDGES):
        raise ValueError("expected an order-13 cube")
    action = {}
    for uid, (u, v) in enumerate(EDGES, 1):
        x = u if u < 10 else 10 + (u-9) % 3
        y = v if v < 10 else 10 + (v-9) % 3
        vid = ARC_IDS[min(x, y), max(x, y)]
        old = cube[uid-1]
        expected = str(1-int(old)) if x > y and old != "?" else old
        if cube[vid-1] != expected:
            raise ValueError("the outside rotation does not preserve the cube")
        action[uid] = vid if x < y else -vid
        action[-uid] = -action[uid]

    def rotate(term):
        return tuple(sorted((action[lit] for lit in term), key=abs))

    remaining = set(placements)
    if len(remaining) != len(placements):
        raise ValueError("duplicate placement terms")
    representatives = []
    for term in sorted(placements):
        if term not in remaining:
            continue
        one = rotate(term)
        two = rotate(one)
        orbit = {term, one, two}
        if rotate(two) != term or not orbit <= remaining:
            raise ValueError("placement family is not invariant under the outside rotation")
        representatives.append(term)
        remaining.difference_update(orbit)
    assert not remaining
    return representatives


def quotient_guard_reversal(cube, placements):
    """Pair all placements of the self-converse guard using a signed involution."""
    perm = REVERSAL_PERMUTATION
    if len(cube) != len(EDGES) or any(perm[perm[u]] != u for u in range(13)):
        raise ValueError("expected an order-13 cube and an involution")
    action = {}
    for variable, (u, v) in enumerate(EDGES, 1):
        x, y = perm[u], perm[v]
        image = ARC_IDS[min(x, y), max(x, y)]
        flip = x < y  # Reversal flips the sign unless permuting swaps the endpoints.
        original = cube[variable-1]
        expected = str(1-int(original)) if flip and original != "?" else original
        if cube[image-1] != expected:
            raise ValueError("the signed reversal does not preserve the cube")
        action[variable] = -image if flip else image
        action[-variable] = -action[variable]

    family = set(placements)
    if len(family) != len(placements):
        raise ValueError("duplicate placement terms")
    representatives = []
    for term in sorted(family):
        counterpart = tuple(sorted((action[lit] for lit in term), key=abs))
        if counterpart not in family:
            raise ValueError("placement family is not invariant under signed reversal")
        if term <= counterpart:
            representatives.append(term)
    return representatives
