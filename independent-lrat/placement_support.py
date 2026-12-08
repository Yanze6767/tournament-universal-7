"""Enforce pairwise placement support for a small set of mandatory patterns."""


def forbidden_terms(family):
    """Index terms that conflict with a requested signed edge."""
    positions = {}
    length = (len(family)+7)//8
    for i, term in enumerate(family):
        for literal in term:
            bitmap = positions.get(-literal)
            if bitmap is None:
                bitmap = positions[-literal] = bytearray(length)
            bitmap[i//8] |= 1 << (i%8)
    all_terms = (1 << len(family))-1
    return {literal:int.from_bytes(bitmap,"little") for literal,bitmap in positions.items()},all_terms


def supported(term, constraints):
    for forbidden, full in constraints:
        incompatible = 0
        for literal in term:
            incompatible |= forbidden.get(literal,0)
        if incompatible == full:
            return False
    return True


def prune_support(families, chosen, width):
    """Discard placements with no compatible witness for a required type.

    In a complete model all required witnesses agree with one orientation of
    the host. None of those witnesses can be discarded in any pruning round.
    """
    guards = tuple(p for p in chosen if () not in families[p])[:width]
    for _ in range(2):
        indexed = {p:forbidden_terms(families[p]) for p in guards}
        for p in guards:
            others = [indexed[q] for q in guards if q != p]
            families[p] = [term for term in families[p] if supported(term,others)]
    indexed = [forbidden_terms(families[p]) for p in guards]
    for p in chosen:
        if p not in guards and () not in families[p]:
            families[p] = [term for term in families[p] if supported(term,indexed)]
    return families
