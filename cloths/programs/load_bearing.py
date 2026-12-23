#!/usr/bin/env python3
"""Load-bearing crossings of a cloth that hangs together.

A cloth is an m x n matrix of 0s and 1s: 1 at (i, j) means warp i lies over
weft j, 0 means weft j lies over warp i. It hangs together when no nonempty
proper set of threads lies over all the other threads wherever they cross.
A crossing of such a cloth is load-bearing if flipping it alone makes the
cloth fall apart.

Claims checked, for m, n >= 3:
  1. the load-bearing crossings never close a loop (threads are points,
     crossings are lines between them), so there are at most m + n - 1;
  2. m + n - 1 is reached;
and with two warps (or two wefts) every crossing is load-bearing.

Method: straight from the definition. Decide for every matrix whether it hangs
together, flip every crossing of every one that does, and look for a loop by
stripping loose ends. Larger sizes are sampled, and searched for a failure.
Plain Python 3, no input, fixed seed. Exit code 0 only if every check passed.
"""
import random
import sys
import time
from collections import Counter

# s(m, n), the known number of cloths that hang together
KNOWN = {(2, 2): 2, (2, 3): 6, (2, 4): 14, (2, 5): 30, (2, 6): 62,
         (3, 3): 102, (3, 4): 906, (3, 5): 6510, (3, 6): 42666,
         (4, 4): 22730, (4, 5): 415650}
START = time.time()


def need(ok, what):
    if not ok:
        print("FAILED:", what)
        sys.exit(1)


# A cloth is one integer: bit i*n + j is the entry (i, j).

def hangs(a, m, n):
    """Follow 'lies over' down from warp 0, then up from it. The cloth hangs
    together exactly when both walks meet every thread."""
    full_row, full = (1 << n) - 1, (1 << m) - 1
    rows = [a >> (i * n) & full_row for i in range(m)]
    for turn in (0, full_row):            # turn = full_row reverses all crossings
        warps, wefts, new = 1, 0, [0]
        while new:
            for i in new:
                wefts |= rows[i] ^ turn
            new = []
            for i in range(m):
                # some reached weft lies over warp i
                if not warps >> i & 1 and wefts & ~(rows[i] ^ turn):
                    warps |= 1 << i
                    new.append(i)
        if warps != full or wefts != full_row:
            return False
    return True


def hangs_by_definition(a, m, n):
    """Try every nonempty proper set of threads as the set on top."""
    for top in range(1, (1 << (m + n)) - 1):
        if all((a >> (i * n + j) & 1) == (top >> i & 1)
               for i in range(m) for j in range(n)
               if (top >> i & 1) != (top >> (m + j) & 1)):
            return False
    return True


def loose_core(edges):
    """Strip threads that carry one marked crossing until none is left to
    strip. What remains is empty exactly when the crossings close no loop."""
    at = {}
    for i, j in edges:
        at.setdefault(("warp", i), set()).add(("weft", j))
        at.setdefault(("weft", j), set()).add(("warp", i))
    ends = [t for t in at if len(at[t]) == 1]
    while ends:
        t = ends.pop()
        if len(at[t]) != 1:
            continue
        u = at[t].pop()
        at[u].remove(t)
        if len(at[u]) == 1:
            ends.append(u)
    return {t for t in at if at[t]}


def has_loop(marked, m, n):
    return bool(loose_core([divmod(b, n) for b in range(m * n) if marked >> b & 1]))


def bearing(a, m, n, test=hangs):
    """Marked crossings of a cloth known to hang together."""
    return sum(1 << b for b in range(m * n) if not test(a ^ (1 << b), m, n))


def show(a, m, n):
    return " / ".join("".join(str(a >> (i * n + j) & 1) for j in range(n))
                      for i in range(m))


def planted_faults(rng):
    """The loop finder must find loops that are there, and only those."""
    for k in range(2, 7):                 # a loop through k warps and k wefts
        loop = [(i, i) for i in range(k)] + [(i, (i + 1) % k) for i in range(k)]
        tail = [(0, k), (k, k), (k, k + 1)]
        need(len(loose_core(loop + tail)) == 2 * k, "planted loop missed")
        for gone in loop:
            need(not loose_core([e for e in loop + tail if e != gone]),
                 "loop reported after it was cut")
    # Random sets of crossings against a different test: joining threads one
    # crossing at a time, a loop closes when both ends are already joined.
    seen = Counter()
    for _ in range(20000):
        m, n = rng.randint(2, 6), rng.randint(2, 6)
        marked = sum(1 << b for b in rng.sample(range(m * n),
                                                rng.randint(0, min(m * n, m + n - 1))))
        group, closed = list(range(m + n)), False
        for b in range(m * n):
            if marked >> b & 1:
                p, q = group[b // n], group[m + b % n]
                closed |= p == q
                group = [p if g == q else g for g in group]
        need(has_loop(marked, m, n) == closed, "loop finders disagree")
        seen[closed] += 1
    need(seen[True] > 1000 and seen[False] > 1000, "random sets too one-sided")
    print("planted faults: loops of 4 to 12 crossings found, none reported once cut;")
    print(f"  20000 random sets agree with a second finder ({seen[True]} with a loop, "
          f"{seen[False]} without)")


def every_cloth(m, n):
    """All 2^(mn) cloths. Returns (number hanging, distribution of the number
    of load-bearing crossings, number whose marked crossings close a loop)."""
    ok = bytearray(hangs(a, m, n) for a in range(1 << (m * n)))
    marks = Counter()
    bits = [1 << b for b in range(m * n)]
    for a, h in enumerate(ok):
        if h:
            marks[sum([b for b in bits if not ok[a ^ b]])] += 1
    dist, loops = Counter(), 0
    for marked, k in marks.items():
        dist[marked.bit_count()] += k
        if has_loop(marked, m, n):
            loops += k
    return sum(ok), dist, loops


def staircase(m, n):
    """A cloth with m + n - 1 load-bearing crossings (m <= n). Put the threads
    in the order warp 0, weft 0, warp 1, weft 1, ..., warp m-1, and then all
    remaining wefts. Each thread lies over the earlier ones it crosses, except
    that each is under the thread (or, at the end, the last warp) just before
    it. Every marked crossing is the only way down past its place."""
    a = 0
    for i in range(m):
        for j in range(n):
            place = min(j, m - 1)
            if place == i or place < i - 1:
                a |= 1 << (i * n + j)
    return a


def random_cloth(m, n, rng):
    """Fair coins, repeated until the cloth hangs together."""
    while True:
        a = rng.getrandbits(m * n)
        if hangs(a, m, n):
            return a


def lean_cloth(m, n, rng):
    """Random order of threads, later over earlier, then random flips until it
    hangs together: few ways down, so many load-bearing crossings."""
    place = list(range(m + n))
    rng.shuffle(place)
    a = sum(1 << (i * n + j) for i in range(m) for j in range(n)
            if place[i] > place[m + j])
    flips = list(range(m * n))
    rng.shuffle(flips)
    for b in flips:
        if hangs(a, m, n):
            return a
        a ^= 1 << b
    return a if hangs(a, m, n) else random_cloth(m, n, rng)


def sample(m, n, fair, walks, steps, rng):
    """Largest number of load-bearing crossings among fair random cloths, and
    along walks from lean cloths that never let the number drop."""
    def look(a):
        marked = bearing(a, m, n)
        need(not has_loop(marked, m, n),
             f"LOOP of load-bearing crossings in {m}x{n}: {show(a, m, n)}")
        need(marked.bit_count() <= m + n - 1, "more than m + n - 1")
        return marked.bit_count()

    top_fair = max(look(random_cloth(m, n, rng)) for _ in range(fair))
    top_walk, looked = 0, fair
    for _ in range(walks):
        a = lean_cloth(m, n, rng)
        now = look(a)
        looked += 1
        for _ in range(steps):
            c = a ^ (1 << rng.randrange(m * n))
            if rng.random() < 0.5:
                c ^= 1 << rng.randrange(m * n)
            if hangs(c, m, n):
                k = look(c)
                looked += 1
                if k >= now:
                    a, now = c, k
        top_walk = max(top_walk, now)
    return top_fair, top_walk, looked


def main():
    rng = random.Random(1222)
    planted_faults(rng)

    for m, n in ((2, 2), (2, 3), (3, 2), (2, 4), (3, 3)):
        for a in range(1 << (m * n)):
            need(hangs(a, m, n) == hangs_by_definition(a, m, n),
                 "walk and definition disagree")
    for _ in range(3000):
        m, n = rng.randint(3, 5), rng.randint(3, 5)
        a = rng.choice((random_cloth, lean_cloth))(m, n, rng) ^ (1 << rng.randrange(m * n))
        need(hangs(a, m, n) == hangs_by_definition(a, m, n),
             "walk and definition disagree")
    print("hanging together: the walk agrees with trying every set of threads "
          "(all cloths up to 2x4 and 3x3, 3000 up to 5x5)")

    print("\nTwo threads one way, every cloth: the exception")
    for m, n in ((2, 2), (2, 3), (2, 4), (2, 5), (2, 6), (3, 2), (4, 2), (5, 2)):
        total, dist, loops = every_cloth(m, n)
        need(total == KNOWN[min(m, n), max(m, n)], "count differs from s(m,n)")
        need(dist == {m * n: total}, "a crossing that is not load-bearing")
        need(loops == total, "a cloth without a loop")
        print(f"  {m}x{n}: {total:3} hang together; in each, all {m * n:2} crossings are "
              f"load-bearing and close a loop (m+n-1 = {m + n - 1})")

    print("\nThree or more threads each way, every cloth")
    print("  size  hang together  with a loop  most load-bearing  m+n-1")
    four = None
    for m, n in ((3, 3), (3, 4), (4, 3), (3, 5), (4, 4), (3, 6), (4, 5)):
        total, dist, loops = every_cloth(m, n)
        need(total == KNOWN[min(m, n), max(m, n)], "count differs from s(m,n)")
        print(f"  {m}x{n}  {total:13}  {loops:11}  {max(dist):17}  {m + n - 1:5}", flush=True)
        need(loops == 0, "load-bearing crossings close a loop")
        need(max(dist) == m + n - 1, "largest number is not m + n - 1")
        if (m, n) == (4, 4):
            four = dist
    print("\n4x4: number of load-bearing crossings, and cloths that have it")
    for k in range(max(four) + 1):
        print(f"  {k}: {four[k]}")
    print(f"  sum: {sum(four.values())}")

    print("\nLarger sizes, random cloths that hang together: no loop in any")
    print("  size   looked at  most, fair coins  most, searched  m+n-1")
    for m, n, walks, steps in ((3, 8, 20, 400), (4, 7, 20, 500), (5, 5, 20, 500),
                               (5, 6, 20, 600), (6, 6, 15, 800), (5, 9, 10, 1000),
                               (7, 7, 10, 1000), (8, 8, 8, 1200), (6, 12, 6, 1500)):
        fair, walk, looked = sample(m, n, 300, walks, steps, rng)
        print(f"  {m}x{n:<3} {looked:10} {fair:17} {walk:15} {m + n - 1:6}", flush=True)

    for m in range(3, 13):
        for n in range(m, 13):
            a = staircase(m, n)
            need(hangs(a, m, n), "staircase falls apart")
            marked = bearing(a, m, n)
            need(marked.bit_count() == m + n - 1, "staircase misses m + n - 1")
            need(not has_loop(marked, m, n), "staircase has a loop")
            for b in range(m * n):        # the bound is a spanning tree: one more closes a loop
                if not marked >> b & 1:
                    need(has_loop(marked | 1 << b, m, n), "planted crossing closed no loop")
    print("\nThe bound is reached: the staircase cloth has exactly m+n-1 for all "
          "3 <= m <= n <= 12;\n  marking any one further crossing there closes a loop, "
          "and the finder sees it")
    print(f"  e.g. 4x5: {show(staircase(4, 5), 4, 5)}")
    print(f"\n({time.time() - START:.0f} s)", file=sys.stderr)
    print("ALL CHECKS PASSED")


if __name__ == "__main__":
    main()
