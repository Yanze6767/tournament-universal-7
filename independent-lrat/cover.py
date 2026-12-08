"""Whether a finite union of Boolean subcubes covers a proposed cube."""

from functools import cache


def covered_by(cube, proved):
    constraints = set()
    for known in proved:
        extra = []
        for i, (a,b) in enumerate(zip(known,cube,strict=True),1):
            if a != "?" and b != "?" and a != b:
                break
            if a != "?" and b == "?":
                extra.append(i if a == "1" else -i)
        else:
            if not extra:
                return True
            constraints.add(tuple(extra))

    @cache
    def covers(items):
        if not items:
            return False
        if () in items:
            return True
        pivot = abs(items[0][0])
        for value in (-pivot,pivot):
            retained = {tuple(x for x in term if x != value) for term in items if -value not in term}
            if not covers(tuple(sorted(retained))):
                return False
        return True

    return covers(tuple(sorted(constraints)))
