"""New neighbours for every course: checks from the rules alone.

n people sit at a round table. Between two courses some get up and sit down again on the chairs that became free, each
on a different one from before. Nobody may ever have the same neighbour twice.

    python3 dinner.py          a few seconds
"""
import sys
from itertools import combinations


def pairs(seats):
    """All pairs of neighbours; seats[c] is the person on chair c."""
    return {frozenset((seats[c - 1], seats[c])) for c in range(len(seats))}


def changes(seats, chairs, met):
    """All ways in which exactly the people on these chairs change places, and no pair in met sits together."""
    n, new = len(seats), list(seats)
    for c in chairs:
        new[c] = None
    for c in range(n):
        if new[c - 1] is not None and new[c] is not None:
            return                      # two neighbours stayed: they are neighbours again
    free = {seats[c] for c in chairs}

    def sit(i):
        if i == len(chairs):
            yield list(new)
            return
        c = chairs[i]
        for p in sorted(free):
            if p == seats[c]:
                continue
            if any(q is not None and frozenset((p, q)) in met for q in (new[c - 1], new[(c + 1) % n])):
                continue
            new[c] = p
            free.discard(p)
            yield from sit(i + 1)
            new[c] = None
            free.add(p)

    yield from sit(0)


def fewest(n):
    """The least number of people who must get up for a second course, or None."""
    first = list(range(n))
    for k in range(2, n + 1):
        for chairs in combinations(range(n), k):
            if next(changes(first, chairs, pairs(first)), None):
                return k
    return None


def longest(n, most):
    """The longest dinner in which at most 'most' people get up each time (all possibilities)."""
    top, best = (n - 1) // 2, 1

    def go(seats, met, courses):
        nonlocal best
        best = max(best, courses)
        for k in range(2, most + 1):
            for chairs in combinations(range(n), k):
                for new in changes(seats, chairs, met):
                    if best < top:
                        go(new, met | pairs(new), courses + 1)
                    if best == top:
                        return

    first = list(range(n))
    go(first, pairs(first), 1)
    return best


def four_on(seats, host):
    """Every second person moves four chairs on."""
    n, new = len(seats), list(seats)
    for c in range(0, n, 2):
        new[(c + 4) % n] = seats[c]
    return new


def with_host(seats, host):
    """The host, every second person from the host on, and the host's other neighbour (n odd: other two neighbours).
    n odd: the last two swap first. Then everybody goes back by two free chairs."""
    n, m, new = len(seats), len(seats) // 2, list(seats)
    h = seats.index(host)
    free = [(h + 2 * j) % n for j in range(m)] + [(h + c) % n for c in range(2 * m - 1, n)]
    people = [seats[c] for c in free]
    if n % 2:
        people[-1], people[-2] = people[-2], people[-1]
    for i, p in enumerate(people):
        new[free[i - 2]] = p
    return new


def play(n, rule):
    """Follow a rule until two people meet again. Gives the number of courses, and how many got up each time."""
    seats = list(range(n))
    met, courses, up = pairs(seats), 1, set()
    while True:
        new = rule(seats, 0)
        assert sorted(new) == list(range(n))
        if pairs(new) & met:
            return courses, up
        up.add(sum(a != b for a, b in zip(seats, new)))
        met |= pairs(new)
        seats, courses = new, courses + 1


if __name__ == "__main__":
    print("Second course: people, fewest who must get up")
    for n in range(3, 13):
        k = fewest(n)
        assert k == (None if n < 5 else 4 if n < 7 else (n + 1) // 2)
        print(f"  {n:2} {k}")
    print("Longest dinner: people, at most so many get up, courses")
    for n in range(5, 12):
        half = (n + 1) // 2
        for k in range(half, half + 2 if n < 11 or n % 2 else half + 1):
            if n == 11 and k > half:
                break
            c = longest(n, k)
            if n % 2 == 0:
                assert c == (n // 4 if k == half else (n - 2) // 2)
            else:
                assert c == (n - 1) // 2 - (k == half)
            print(f"  {n:2} {k:2} {c:2}", flush=True)
    for n in range(5, 61):
        c, up = play(n, with_host)
        assert c == (n - 1) // 2 and up == {n // 2 + 1 + n % 2}, (n, c, up)
        if n % 2 == 0 and n >= 8:
            assert play(n, four_on) == (n // 4, {n // 2}), n
    print("Both rules work as claimed for up to 60 people.")
