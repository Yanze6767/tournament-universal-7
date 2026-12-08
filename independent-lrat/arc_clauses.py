"""Short clauses implied by every placement of a required tournament."""

from collections import defaultdict


def implied_arc_clauses(placements, max_width=5, beam_size=48, max_clauses=20):
    """Find clauses that contain a signed literal from each placement.

    The beam only limits which clauses are found. A returned clause is
    implied by the placement disjunction because it meets every term.
    """
    placements = sorted(placements, key=lambda term: (len(term), term))
    if not placements or not placements[0]:
        return []

    masks = defaultdict(int)
    for index, term in enumerate(placements):
        for literal in term:
            masks[literal] |= 1 << index

    if max_width > 6:
        return projected_clauses(placements, masks, max_width, max_clauses)

    found = []
    frontier = {(): (1 << len(placements)) - 1}
    for _ in range(max_width):
        candidates = {}
        for clause, missed in frontier.items():
            first = (missed & -missed).bit_length() - 1
            for literal in placements[first]:
                if -literal in clause:
                    continue
                enlarged = tuple(sorted((*clause, literal), key=abs))
                if enlarged in candidates or any(solution <= set(enlarged) for solution in found):
                    continue
                remaining = missed & ~masks[literal]
                if remaining:
                    candidates[enlarged] = remaining
                else:
                    found.append(frozenset(enlarged))
                    if len(found) == max_clauses:
                        break
            if len(found) == max_clauses:
                break
        if not candidates or len(found) == max_clauses:
            break
        frontier = dict(sorted(candidates.items(), key=lambda item: (item[1].bit_count(), item[0]))[:beam_size])
    return [tuple(sorted(clause, key=abs)) for clause in found]


def projected_clauses(placements, incidence, width, max_clauses):
    """Block absent assignments on a small set that meets every term."""
    all_terms = (1 << len(placements)) - 1
    footprints = {var: incidence[var] | incidence[-var] for var in {abs(lit) for lit in incidence}}
    shared = []
    uncovered = all_terms
    for _ in range(min(width, len(footprints))):
        variable = max(footprints, key=lambda v: (
            (footprints[v] & uncovered).bit_count(),
            footprints[v].bit_count(),
            -v,
        ))
        uncovered &= ~footprints.pop(variable)
        shared.append(variable)
    if uncovered:
        return []

    size = 1 << len(shared)
    all_assignments = (1 << size) - 1
    values = {}
    for index, variable in enumerate(shared):
        step = 1 << index
        positive = sum(((1 << step) - 1) << start for start in range(step, size, 2 * step))
        values[variable] = positive
        values[-variable] = all_assignments ^ positive

    possible = 0
    for term in placements:
        local = all_assignments
        for literal in term:
            local &= values.get(literal, all_assignments)
        possible |= local
        if possible == all_assignments:
            return []

    clauses = {}
    blocked = all_assignments ^ possible
    while blocked and len(clauses) < max_clauses:
        assignment = (blocked & -blocked).bit_length() - 1
        clause = [var if not assignment & (1 << index) else -var for index, var in enumerate(shared)]
        for removable in tuple(clause):
            hit = 0
            for literal in clause:
                if literal != removable:
                    hit |= incidence[literal]
            if hit == all_terms:
                clause.remove(removable)
        clauses[tuple(sorted(clause, key=abs))] = None
        falsifies = all_assignments
        for literal in clause:
            falsifies &= values[-literal]
        blocked &= ~falsifies
    return list(clauses)
