"""Tests of the further claims about cloths, beside count_cloths.py (which it uses for the table and for walking a cloth).

Run:  python3 cloth_claims.py      Plain Python 3, no packages. Every "ok" is an assertion: the program stops if one fails.
All comparisons are between exact whole numbers or fractions; only what is printed is rounded.
P(m,n) = s(m,n)/2^(mn) is the share of the m x n cloths that hang together. LOOSE = over everything it crosses, or under everything.
"""
from fractions import Fraction as Q
from itertools import permutations, product
from math import comb, exp, factorial, gcd
from count_cloths import by_formula, hangs_together


def partitions(m, top=None):
    if m == 0:
        yield ()
        return
    for a in range(min(m, top or m), 0, -1):
        for rest in partitions(m - a, a):
            yield (a,) + rest


def row(m):
    """s(m,n) = sum of weight * base^n: the pairs {base: weight}, one term for each partition of m."""
    terms = {}
    for p in partitions(m):
        k, w = len(p), factorial(m) * factorial(len(p))
        for a in p:
            w //= factorial(a)
        for a in set(p):
            w //= factorial(p.count(a))
        base = sum(2 ** a for a in p) - k - 1
        terms[base] = terms.get(base, 0) - (-1) ** k * w
    return terms


def P_row(terms, m, n):
    return Q(sum(w * b ** n for b, w in terms.items()), 2 ** (m * n))


K = 40
s = by_formula(K, K)
P = lambda m, n: Q(s[m, n], 2 ** (m * n))
rows = {m: row(m) for m in range(2, 31)}


def main():
    print("s(8,8) =", s[8, 8])
    assert all(P_row(rows[m], m, n) == P(m, n) for m in range(2, 21) for n in range(1, K + 1))
    print("row formula = recurrence for 2 <= m <= 20, 1 <= n <= 40: ok")
    shifts(); swapping(); layers(); ways(); bounds(); best(); ten(); poisson()


# ---- patterns repeated over the plane, counted up to shifts ----------------------------------------------------------------

def shifts():
    phi = lambda k: sum(gcd(i, k) == 1 for i in range(1, k + 1))
    divisors = lambda k: [d for d in range(1, k + 1) if k % d == 0]
    memo = {}

    def fixed(d, g, h):
        """patterns of g warp cycles and h weft cycles that hang together, when a pair of cycles can cross in 2^d ways"""
        if (d, g, h) not in memo:
            t = 2 ** (d * g * h)
            t += sum((-1) ** i * comb(g, i) * 2 ** (d * (g - i) * h) for i in range(1, g + 1))
            t += sum((-1) ** j * comb(h, j) * 2 ** (d * g * (h - j)) for j in range(1, h + 1))
            t -= sum(comb(g, i) * comb(h, j) * fixed(d, i, j) * 2 ** (d * (g - i) * (h - j))
                     for i in range(1, g + 1) for j in range(1, h + 1) if (i, j) != (g, h))
            memo[d, g, h] = t
        return memo[d, g, h]

    def N(m, n):
        t = sum(phi(p) * phi(q) * fixed(gcd(p, q), m // p, n // q) for p in divisors(m) for q in divisors(n))
        assert t % (m * n) == 0
        return t // (m * n)

    def moebius(k):
        r = 1
        for p in range(2, k + 1):
            if k % p == 0:
                k //= p
                r = 0 if k % p == 0 else -r
        return r

    def smallest(m, n):
        return sum(moebius(m // a) * moebius(n // b) * N(a, b) for a in divisors(m) for b in divisors(n))

    print("\npatterns up to shifts N(m,n) (in brackets: smallest repeat exactly m x n)")
    for m in range(2, 8):
        print("  m=%d:" % m, *["%d (%d)" % (N(m, n), smallest(m, n)) for n in range(2, 8)])

    def moved(c, a, b):
        c = c[a:] + c[:a]
        return tuple(r[b:] + r[:b] for r in c)

    sizes = [(m, n) for m in range(1, 17) for n in range(1, 17) if m * n <= 12] + [(4, 4)]
    for m, n in sizes:
        orbits = exact = 0
        for c in product(product((0, 1), repeat=n), repeat=m):
            if hangs_together(c):
                same = [moved(c, a, b) for a in range(m) for b in range(n)]
                if min(same) == c:
                    orbits += 1
                    exact += all(moved(c, a, 0) != c for a in range(1, m)) and all(moved(c, 0, b) != c for b in range(1, n))
        assert (orbits, exact) == (N(m, n), smallest(m, n)), (m, n, orbits, exact)
    print("  by force, listing every pattern and its shifts, %d sizes up to 12 crossings and 4 x 4: ok" % len(sizes))

    # 5 x 5 and 6 x 6: average over the shifts, where the patterns that a shift other than "stay" leaves alone are listed one by one
    for k in (5, 6):
        total = s[k, k]
        for p in divisors(k):
            for q in divisors(k):
                if p == q == 1:
                    continue
                a, b = k // p % k, k // q % k            # a shift of order p along one side and q along the other
                orbit, count = {}, 0
                for i in range(k):
                    for j in range(k):
                        if (i, j) not in orbit:
                            x = (i, j)
                            while x not in orbit:
                                orbit[x] = count
                                x = ((x[0] + a) % k, (x[1] + b) % k)
                            count += 1
                f = sum(hangs_together([[bits[orbit[i, j]] for j in range(k)] for i in range(k)])
                        for bits in product((0, 1), repeat=count))
                assert f == fixed(gcd(p, q), k // p, k // q), (k, p, q, f)
                total += phi(p) * phi(q) * f
        assert total == k * k * N(k, k)
        print("  %d x %d: every pattern left alone by a shift listed by force, N = %d: ok" % (k, k, total // (k * k)))


# ---- up to reordering the warps and the wefts ------------------------------------------------------------------------------

def swapping():
    M = 8

    def z(p):
        r = 1
        for a in set(p):
            r *= a ** p.count(a) * factorial(p.count(a))
        return r

    u = {(m, n): sum(Q(2 ** sum(gcd(a, b) for a in p for b in q), z(p) * z(q)) for p in partitions(m) for q in partitions(n))
         for m in range(M + 1) for n in range(M + 1)}
    inv = {}
    for m in range(M + 1):
        for n in range(M + 1):
            inv[m, n] = (m == n == 0) - sum(inv[i, j] * u[m - i, n - j] for i in range(m + 1) for j in range(n + 1) if (i, j) != (m, n))
    h = {k: -v - (sum(k) == 1) for k, v in inv.items()}
    print("\nup to swapping warps among themselves and wefts among themselves")
    for m in range(2, M + 1):
        print("  m=%d:" % m, *[h[m, n] for n in range(2, M + 1)])
    sizes = [(m, n) for m in range(1, 5) for n in range(1, 5)]
    for m, n in sizes:
        kinds = set()
        for c in product(product((0, 1), repeat=n), repeat=m):
            if list(c) == sorted(c) and hangs_together(c):
                kinds.add(min(tuple(sorted(tuple(r[j] for j in o) for r in c)) for o in permutations(range(n))))
        assert len(kinds) == h[m, n], (m, n, len(kinds))
    print("  by force for all sizes up to 4 x 4: ok")


# ---- layers of the 4 x 4 cloths ----------------------------------------------------------------------------------------------

def layers():
    n, by_layers, by_pieces = 4, {}, {}
    for bits in product((0, 1), repeat=n * n):
        c = [bits[i * n:i * n + n] for i in range(n)]
        # above[t] = the threads that reach t (t included), as a bit set; warps 0..3, wefts 4..7
        direct = [1 << i | sum(1 << (n + j) for j in range(n) if not c[i][j]) for i in range(n)]
        direct += [1 << (n + j) | sum(1 << i for i in range(n) if c[i][j]) for j in range(n)]
        above = direct[:]
        while True:
            new = above[:]
            for t in range(2 * n):
                for v in range(2 * n):
                    if above[t] >> v & 1:
                        new[t] |= above[v]
            if new == above:
                break
            above = new
        by_pieces[len(set(above))] = by_pieces.get(len(set(above)), 0) + 1
        rest, count = set(range(2 * n)), 0
        while rest:                                      # take off every piece that has nothing left above it
            mask = sum(1 << t for t in rest)
            top = {t for t in rest if all(above[v] >> t & 1 for v in rest if above[t] >> v & 1)}
            # t is on top if whatever reaches t is reached by t
            assert all(above[t] & mask & ~sum(1 << v for v in top) == 0 for t in top)
            rest -= top
            count += 1
        by_layers[count] = by_layers.get(count, 0) + 1
    print("\n4 x 4 cloths by number of layers 1..8:", [by_layers.get(k, 0) for k in range(1, 9)])
    print("4 x 4 cloths by number of pieces 1..8:", [by_pieces.get(k, 0) for k in range(1, 9)])
    assert [by_layers.get(k, 0) for k in range(1, 9)] == [22730, 14978, 12316, 5576, 4464, 2592, 1728, 1152]
    assert [by_pieces.get(k, 0) for k in range(1, 9)] == [22730, 14640, 10464, 5184, 5616, 0, 0, 6902]


# ---- which way of falling apart is the most common ---------------------------------------------------------------------------

def loose(m, n):
    """{(i,j): number of cloths with exactly i loose warps and j loose wefts}, by inclusion and exclusion"""
    at_least = {(i, j): comb(m, i) * comb(n, j) * (2 ** (i + j) if i * j == 0 else 2) * 2 ** ((m - i) * (n - j))
                for i in range(m + 1) for j in range(n + 1)}
    return {(i, j): sum((-1) ** (a + b - i - j) * comb(a, i) * comb(b, j) * at_least[a, b]
                        for a in range(i, m + 1) for b in range(j, n + 1)) for i, j in at_least}


def ways():
    for m, n in ((2, 2), (2, 3), (3, 3), (3, 4)):        # the count of loose threads itself, by force
        seen = {}
        for c in product(product((0, 1), repeat=n), repeat=m):
            k = (sum(len(set(r)) == 1 for r in c), sum(len(set(r)) == 1 for r in zip(*c)))
            seen[k] = seen.get(k, 0) + 1
        assert seen == {k: v for k, v in loose(m, n).items() if v}, (m, n)
    for k in range(4, K + 1):                            # squares: exactly one loose thread is more than half of all cases
        L = loose(k, k)
        assert 2 * (L[1, 0] + L[0, 1]) > 2 ** (k * k) - s[k, k], k
    print("\nn x n for n = 4..40: more than half of the cloths that fall apart have exactly one loose thread: ok")
    print("how the cloths that fall apart do it (loose-thread count tested by force on 4 sizes: ok)")
    print("  size: falls apart; of these: exactly 1 loose thread, 2, 3 or more, no loose thread (number); one loose warp only, one loose weft only")
    for m, n in [(k, k) for k in (2, 3, 4, 5, 6, 7, 8, 10, 12, 16, 20)] + [(4, 6), (6, 8), (8, 10), (8, 12), (6, 20), (8, 20), (10, 40)]:
        L = loose(m, n)
        apart = 2 ** (m * n) - s[m, n]
        k = [sum(v for (i, j), v in L.items() if i + j == t) for t in range(m + n + 1)]
        none = k[0] - s[m, n]
        f = lambda v: "%.4f" % Q(v, apart)
        print("  %2d x %2d: %.6f; %s %s %s, %.2e (%d); %s %s" % (m, n, Q(apart, 2 ** (m * n)), f(k[1]), f(k[2]), f(sum(k[3:])),
              Q(none, apart), none, f(L[1, 0]), f(L[0, 1])))


# ---- bounds ------------------------------------------------------------------------------------------------------------------

def bounds():
    I = lambda m, n: (1 - Q(2, 2 ** n)) ** m * (1 - Q(2, 2 ** m)) ** n
    print()
    for m in range(1, K + 1):
        for n in range(m, K + 1):
            top = (1 - Q(2, 2 ** m)) ** n
            assert top - Q(2 * m * m, 2 ** n) <= P(m, n) <= top, (m, n)
    print("(1-2^(1-m))^n - 2m^2/2^n <= P(m,n) <= (1-2^(1-m))^n for 1 <= m <= n <= 40: ok")
    for m in range(4, K + 1):
        for n in range(m, K + 1):
            q = Q(comb(m, 2) * comb(n, 2), 4 ** (m + n))
            # 2^(-n/2) rounded down to a fraction, so that the tested bound is at most the stated one
            T = (1 + 4 * low(n)) ** (m - 2) * (1 + 4 * low(m)) ** (n - 2) - 1
            mu = Q(2 * m, 2 ** n) + Q(2 * n, 2 ** m)
            assert abs(P(m, n) - I(m, n) + 48 * q) <= q * (544 * T + 128 * mu + 2 ** 18 * q), (m, n)
    print("explicit bound of Theorem C for 4 <= m <= n <= 40: ok")
    r = lambda n: (P(n, n) - I(n, n)) * 4 ** (2 * n) / comb(n, 2) ** 2
    print("(P-I)/q for squares:", *["%d: %.4f" % (n, r(n)) for n in (8, 10, 12, 16, 20, 25, 30, 40)])
    print("8 x 8: P = %.8f, I = %.8f" % (P(8, 8), I(8, 8)))
    print("P >= I for 4 <= m <= n <= 40 only at", [(m, n) for m in range(4, K + 1) for n in range(m, K + 1) if P(m, n) >= I(m, n)])
    assert all(P(n, n) < P(n + 1, n + 1) for n in range(1, K)) and P(4, 4) < Q(1, 2) < P(5, 5)
    print("P(n,n) grows with n for n = 1..40, and passes 1/2 between 4 x 4 and 5 x 5: ok")


def low(n):
    from math import isqrt
    return Q(isqrt(2 ** (80 - n)), 2 ** 40)


# ---- the best number of wefts --------------------------------------------------------------------------------------------------

def best():
    print("\nbest number of wefts for m warps (least n with 2^(n+1) >= m 2^m, that is ceil(m + log2 m - 1))")
    out = []
    for m in range(2, 31):
        guess = next(n for n in range(1, 99) if 2 ** (n + 1) >= m * 2 ** m)
        p = {n: P_row(rows[m], m, n) for n in range(1, 81)}
        assert all(p[n] < p[guess] for n in p if n != guess), m
        assert (1 - Q(2, 2 ** m)) ** 81 < p[guess]        # the upper bound excludes every n > 80
        out.append("%d:%d (%.3g)" % (m, guess, 1 - p[guess]))
    print("  m:n (share that falls apart)", *out)
    print("  strictly best among ALL n, for m = 2..30: ok")


def ten():
    bound = lambda n: (1 - Q(1, 512)) ** n
    more = [n for n in range(1, 355 + 50) if P_row(rows[10], 10, n) > Q(1, 2)]
    assert more == list(range(5, 355)) and bound(355) < Q(1, 2)
    print("10 warps: more likely than not exactly for 5 <= n <= 354 (the bound excludes every n >= 355): ok")
    print("  shares at n = 4, 5, 13, 354, 355:", *["%.6f" % P_row(rows[10], 10, n) for n in (4, 5, 13, 354, 355)])


def poisson():
    print("\nfixed m, many wefts: P(m,n)")
    for m in (3, 5, 8):
        print("  m=%d:" % m, *["n=%d: %.4g" % (n, P_row(rows[m], m, n)) for n in (10, 30, 100, 300, 1000)])
    print("n = c 2^m: P(m,n) against e^(-2c)")
    for c in (Q(1, 4), Q(1, 2), 1, 2):
        print("  c=%.2f:" % c, *["m=%d: %.4f" % (m, P_row(rows[m], m, int(c * 2 ** m))) for m in (4, 6, 8, 10, 12)], "limit %.4f" % exp(-2 * c))


if __name__ == "__main__":
    main()
