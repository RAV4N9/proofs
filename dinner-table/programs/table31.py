"""Dinners for 31, 35 and 39 people in which only half of them, rounded up, get up, and everybody sits next to everybody.

The first course is a list of people, chair by chair: red ones 0 .. m-1, blue ones m .. 2m-1, and the guest 2m, where n = 2m + 1.
In the next course the chair c gets the next person of the same colour after the one who sat on chair c + turn.
The check knows only the rules of the dinner: everybody has a chair, no neighbours twice, count who gets up.
"""
FOUND = [
    (20, [22, 3, 0, 5, 15, 23, 9, 11, 27, 1, 19, 13, 4, 28, 6, 7, 24, 25, 12, 17, 2, 10, 14, 30, 29, 16, 8, 20, 26, 21, 18]),
    (10, [18, 10, 17, 24, 23, 14, 13, 30, 27, 19, 0, 34, 33, 28, 22, 7, 12, 3, 26, 6, 16, 1, 32, 5, 21, 8, 11, 29, 25, 4, 15, 2, 31, 9, 20]),
    (18, [16, 12, 19, 29, 14, 6, 31, 9, 8, 2, 11, 23, 4, 32, 25, 17, 34, 35, 0, 38, 37, 26, 13, 1, 30, 28, 7, 21, 10, 5, 3, 27, 24, 20, 33, 15, 18, 22, 36]),
]


def dinner(turn, first):
    n = len(first)
    m = n // 2
    after = lambda p: p if p == 2 * m else p // m * m + (p % m + 1) % m
    courses = [first]
    while len(courses) < m:
        courses.append([after(courses[-1][(c + turn) % n]) for c in range(n)])
    return courses


def check(courses):
    n = len(courses[0])
    met, up = set(), set()
    for t, course in enumerate(courses):
        assert sorted(course) == list(range(n)), "somebody has no chair"
        for c in range(n):
            pair = frozenset((course[c], course[(c + 1) % n]))
            assert pair not in met, "neighbours twice"
            met.add(pair)
        if t:
            up.add(sum(a != b for a, b in zip(courses[t - 1], course)))
    assert up == {(n + 1) // 2} and len(met) == n * (n - 1) // 2
    print(n, "people,", len(courses), "courses,", (n + 1) // 2, "get up each time, all", len(met), "pairs have met once")


for turn, first in FOUND:
    check(dinner(turn, first))
name = lambda p: "X" if p == 30 else "rb"[p // 15] + str(p % 15)
print("\nThe dinner for 31, course by course (red r0 to r14, blue b0 to b14, guest X):")
for course in dinner(*FOUND[0]):
    print(" ".join(name(p).rjust(3) for p in course))
