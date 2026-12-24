"""Seven people at the round table: every dinner of three courses, by trying all seatings.

It knows only the rules (see ../proof.md). In every dinner of three courses at least five people get up each time.
"""
from collections import Counter
from itertools import permutations

n = 7


def pairs(seats):
    return frozenset(frozenset((seats[i], seats[(i + 1) % n])) for i in range(n))


def up(a, b):
    return sum(x != y for x, y in zip(a, b))


first = tuple(range(n))
by_pairs = {}
for seats in permutations(range(n)):
    by_pairs.setdefault(pairs(seats), []).append(seats)

changes, second = Counter(), Counter()
for ring2, courses2 in by_pairs.items():
    if ring2 & pairs(first):
        continue
    for b in courses2:
        second[up(first, b)] += 1
    for ring3, courses3 in by_pairs.items():
        if ring3 & (ring2 | pairs(first)):
            continue
        for b in courses2:
            for c in courses3:
                changes[up(first, b), up(b, c)] += 1

assert min(second) == 4 and second[4] == 7
assert changes and min(min(k) for k in changes) == 5 and changes[5, 5] > 0
print(f"7 people: {second[4]} second courses with four on their feet, and none of them has a third course; "
      f"{sum(changes.values())} dinners of three courses, with at least five each time")
