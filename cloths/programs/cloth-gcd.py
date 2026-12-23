"""Independent calculation from Definition 2.1 and the row formula in cloths.tex.

No input files. Example: python3 cloth-gcd.py 3000 13
The two arguments bound m and n inclusively. No stopping when the gcd hits D.
"""
from collections import Counter
from math import factorial, gcd
from sys import argv


def by_top_sets(m, n):
    """Count bit matrices with no proper nonempty set above its complement."""
    constraints = set()
    for subset in range(1, (1 << (m+n)) - 1):
        ones = zeros = 0
        for i in range(m):
            for j in range(n):
                warp = (subset >> i) & 1
                weft = (subset >> (m+j)) & 1
                bit = 1 << (i*n+j)
                if warp > weft:
                    ones |= bit
                if warp < weft:
                    zeros |= bit
        constraints.add((ones | zeros, ones))
    return sum(all(matrix & mask != required for mask, required in constraints)
               for matrix in range(1 << (m*n)))


def column(n):
    """Swap the classes, then mark cuts in the n-1 gaps in a line of n dots."""
    weights = Counter()
    for cuts in range(1 << (n-1)):
        left = 0
        base = -1
        weight = factorial(n)
        for right in range(1, n+1):
            if right == n or cuts & (1 << (right-1)):
                length = right - left
                base += (1 << length) - 1
                weight //= factorial(length)
                if left:
                    weight = -weight
                left = right
        weights[base] += weight
    return sorted(weights.items())


def products(limit):
    """Sieve primes, then visit rows 1 + k(p-1) for each prime p."""
    result = [1] * (limit+1)
    composite = set()
    for p in range(2, limit+1):
        if p in composite:
            continue
        composite.update(range(p*p, limit+1, p))
        for m in range(p, limit+1, p-1):
            result[m] *= p
    return result


def main(limit, width):
    assert limit >= 4 and width >= 5
    terms = [column(n) for n in range(1, width+1)]
    for n in range(1, 5):
        for m in range(1, 5):
            direct = by_top_sets(m, n)
            assert direct == sum(c*a**m for a,c in terms[n-1])
    print("top-set enumeration agrees in all 16 sizes through 4 by 4")
    for n in range(2, 6):
        print("column", n, "terms (base, coefficient)", terms[n-1])
    divisors = products(limit)
    # Keep exact powers, advancing every base once per m. No modular reduction.
    powers = {a:a for col in terms for a,c in col}
    first_hits = Counter()
    late = []
    for m in range(2,limit+1):
        for a in powers:
            powers[a] *= a
        prefixes = [0]
        for col in terms:
            value = sum(c*powers[a] for a,c in col)
            assert value >= 0 and value % divisors[m] == 0
            prefixes.append(gcd(prefixes[-1],value))
        assert prefixes[-1] == divisors[m], (m,prefixes[-1],divisors[m])
        first = prefixes.index(divisors[m])
        first_hits[first] += 1
        if first > 12:
            late.append((m,prefixes[12:],divisors[m]))
    print("m from 2 through",limit,"rows",sum(first_hits.values()),"all equal D by n =",width)
    print("least sufficient n and number of rows",sorted(first_hits.items()))
    print("m, prefix gcds from n=12 onward, D",late)


if __name__ == "__main__":
    main(*map(int,argv[1:]))
