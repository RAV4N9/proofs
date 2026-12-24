"""A dinner for 17 people in which only nine get up each time, and in the end everybody has sat next to everybody.

One line for each course: who sits on the chairs 0 to 16. A search found it; the check knows only the rules of the dinner.
"""
COURSES = [
    [13, 1, 11, 16, 10, 9, 12, 2, 4, 3, 15, 5, 6, 0, 7, 14, 8],
    [12, 1, 14, 16, 15, 9, 13, 2, 0, 3, 5, 10, 6, 11, 7, 4, 8],
    [3, 9, 14, 10, 15, 11, 13, 12, 0, 4, 5, 16, 6, 1, 7, 2, 8],
    [0, 9, 1, 10, 2, 11, 3, 12, 4, 13, 5, 14, 6, 15, 7, 16, 8],
    [0, 15, 1, 16, 2, 14, 3, 10, 4, 9, 5, 8, 6, 13, 7, 12, 11],
    [4, 15, 12, 16, 0, 14, 13, 10, 8, 1, 5, 2, 6, 3, 7, 9, 11],
    [8, 15, 13, 16, 4, 14, 12, 10, 0, 1, 3, 2, 9, 6, 7, 5, 11],
    [14, 15, 2, 1, 4, 6, 12, 5, 0, 13, 3, 16, 9, 8, 7, 10, 11],
]

n = len(COURSES[0])
met = set()
for t, course in enumerate(COURSES):
    assert sorted(course) == list(range(n)), "somebody has no chair"
    for c in range(n):
        pair = frozenset((course[c], course[(c + 1) % n]))
        assert pair not in met, "neighbours twice"
        met.add(pair)
    if t:
        up = sum(a != b for a, b in zip(COURSES[t - 1], course))
        assert up == (n + 1) // 2, "more than half got up"
assert len(met) == n * (n - 1) // 2
print(n, "people,", len(COURSES), "courses,", (n + 1) // 2, "get up each time, all", len(met), "pairs have met once")
