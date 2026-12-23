"""How many cloths hang together?

A cloth has m warps and n wefts. At each of the m*n crossings either the warp or the weft is on top, so there are 2^(m*n)
cloths. A cloth FALLS APART if some of its threads (not none, not all) lie on top of all the others wherever they cross: they
lift off. Otherwise it HANGS TOGETHER. s(m,n) is the number of cloths that hang together.

This program counts them in two ways that share no code:
  by_formula   the recurrence behind  sum s(m,n) x^m y^n/(m! n!) = e^-x + e^-y - 1 - 1/F,  F = sum 2^(mn) x^m y^n/(m! n!)
  by_force     builds every cloth and walks along its threads

Run:  python3 count_cloths.py        Plain Python 3, no packages, a few seconds. It stops with an error if the two disagree.
      python3 count_cloths.py 44     The same with the table, the shares and the divisors up to 44 threads each way.
"""
import sys
from fractions import Fraction
from itertools import product
from math import comb, gcd


# ---- by formula ----------------------------------------------------------------------------------------------------------

def by_formula(M, N):
    """The table s[m,n] for 1 <= m <= M, 1 <= n <= N.

    Every one of the 2^(mn) cloths has exactly one kind of top layer:
      i warps and j wefts that hang together among themselves and lie on all the rest, or
      some loose warps lying on every weft, or some loose wefts lying on every warp (both by inclusion and exclusion).
    The case i=m, j=n of the first kind is s(m,n) itself, so what remains after taking away all others is s(m,n).
    """
    s = {}
    for m in range(1, M + 1):
        for n in range(1, N + 1):
            left = 2 ** (m * n)
            for i in range(1, m + 1):
                left += (-1) ** i * comb(m, i) * 2 ** ((m - i) * n)
            for j in range(1, n + 1):
                left += (-1) ** j * comb(n, j) * 2 ** (m * (n - j))
            for i in range(1, m + 1):
                for j in range(1, n + 1):
                    if (i, j) != (m, n):
                        left -= comb(m, i) * comb(n, j) * s[i, j] * 2 ** ((m - i) * (n - j))
            s[m, n] = left
    return s


# ---- by force ------------------------------------------------------------------------------------------------------------

def hangs_together(cloth):
    """cloth[i][j] is 1 if warp i lies over weft j. Step from a thread to any thread it lies over. The threads from which one can
    reach thread X lie on top of all others, so the cloth hangs together exactly if every thread can be reached from warp 0 and
    warp 0 can be reached from every thread."""
    m, n = len(cloth), len(cloth[0])
    for down in (1, 0):                      # first along the steps, then against them
        warps, wefts, todo = {0}, set(), [("warp", 0)]
        while todo:
            kind, k = todo.pop()
            if kind == "warp":
                for j in range(n):
                    if cloth[k][j] == down and j not in wefts:
                        wefts.add(j); todo.append(("weft", j))
            else:
                for i in range(m):
                    if cloth[i][k] != down and i not in warps:
                        warps.add(i); todo.append(("warp", i))
        if len(warps) + len(wefts) < m + n:
            return False
    return True


def by_force(m, n):
    rows = list(product((0, 1), repeat=n))
    return sum(hangs_together(cloth) for cloth in product(rows, repeat=m))


# ---- divisibility --------------------------------------------------------------------------------------------------------

def D(m):
    """The product of the primes p for which p-1 divides m-1 (for m >= 2)."""
    d = 1
    for p in range(2, m + 1):
        if all(p % q for q in range(2, p)) and (m - 1) % (p - 1) == 0:
            d *= p
    return d


# ---- the tables ----------------------------------------------------------------------------------------------------------

def main():
    K = int(sys.argv[1]) if len(sys.argv) > 1 else 20
    s = by_formula(K, K)

    print("1. Cloths that hang together, s(m,n), by the formula (m warps down, n wefts across)")
    for m in range(1, 9):
        print("  m=%d:" % m, *[s[m, n] for n in range(1, 9)])

    print("\n2. The same by force: every cloth of every size with at most 16 crossings, m and n at least 1")
    sizes = [(m, n) for m in range(1, 17) for n in range(1, 17) if m * n <= 16]
    for m, n in sizes:
        count = by_force(m, n)
        assert count == s[m, n], ("formula and force disagree", m, n, count, s[m, n])
        if 2 <= m <= n <= 4 or (m, n) == (3, 5):
            print("  %d x %d: %d of %d hang together" % (m, n, count, 2 ** (m * n)))
    print("  formula and force agree on all %d sizes" % len(sizes))

    print("\n3. Share of the n x n cloths that hang together. 1 - share against 4n/2^n and 4n/2^n - (8n^2-4n)/4^n")
    print("   n  share           1 - share       4n/2^n          two terms       (two terms - true) * 8^n/n^3")
    for n in range(2, K + 1):
        apart = 1 - Fraction(s[n, n], 2 ** (n * n))
        one = Fraction(4 * n, 2 ** n)
        two = one - Fraction(8 * n * n - 4 * n, 4 ** n)
        print("  %2d  %.12f  %.5e     %.5e     %+.5e    %+.3f" % (n, 1 - apart, apart, one, two, (two - apart) * 8 ** n / n ** 3))

    print("\n4. D(m) divides s(m,n) (proved; here tested for 2 <= m <= %d, 1 <= n <= %d)" % (K, K))
    for m in range(2, K + 1):
        assert all(s[m, n] % D(m) == 0 for n in range(1, K + 1)), m
    print("  no exception")

    print("\n5. CHECKED, NOT PROVED: the greatest common divisor of s(m,2), ..., s(m,%d) next to D(m)" % K)
    equal = True
    for m in range(2, K + 1):
        g, settled = 0, 0
        for n in range(2, K + 1):
            h = gcd(g, s[m, n])
            if h != g:
                g, settled = h, n
        equal &= g == D(m)
        print("  m=%2d: gcd %6d, D(m) %6d, %s (reached at n=%d)" % (m, g, D(m), "equal" if g == D(m) else "DIFFERENT", settled))
    print("  checked, not proved, for 2 <= m,n <= %d: %s" % (K, "all equal" if equal else "NOT all equal"))


if __name__ == "__main__":
    main()
