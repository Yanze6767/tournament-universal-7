"""Encode a union of placements using selectors for shared literal prefixes."""

from collections import Counter
from itertools import groupby


def add_factored(cnf, placements):
    """Satisfiability is equivalent to at least one placement being realized."""
    frequency = Counter(abs(lit) for term in placements for lit in term)
    order = lambda lit: (-frequency[abs(lit)],abs(lit),lit)
    terms = sorted(tuple(sorted(term,key=order)) for term in placements)

    def encode_branch(items, head):
        if any(not term for term in items):
            return
        buckets = [(literal,[term[1:] for term in remaining])
                   for literal,remaining in groupby(items,key=lambda term:term[0])]
        if len(buckets) == 1:
            literal,rest = buckets[0]
            cnf.add((literal,) if head is None else (-head,literal))
            encode_branch(rest,head)
            return
        children = []
        for literal,rest in buckets:
            branch = cnf.new()
            children.append(branch)
            cnf.add((-branch,literal))
            encode_branch(rest,branch)
        cnf.add(children if head is None else (-head,*children))

    encode_branch(terms,None)
