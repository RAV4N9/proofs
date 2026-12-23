#!/usr/bin/env python3
"""Reverse the digits, add 1, repeat: a self-contained check of three claims.

CLAIM A.  Write a three-digit number (000 to 999) backwards, add 1, keep three
  digits (999 rolls over to 000), repeat: all 1000 numbers are met exactly once
  before the start returns.  The same for every odd digit count and even base.
CLAIM B.  With n >= 2 digits in base b >= 2 the number of loops of this rule is
  1 if n is odd and b is even, and floor(b^floor(n/2) / 2) + 1 otherwise.
CLAIM C.  If leading zeros are dropped instead, then in every base b >= 2 each
  start from 1 up reaches 2, and from 2 the rule runs 2, 3, ..., b, back to 2.

This is a finite check over the ranges it prints, not a proof.
Python 3, standard library only.  Run:  python3 reverse_add_one.py
The exit status is 0 only if every check passed.

Methods for A and B
  1. tuples:     digit tuples, carrying by hand, marking visited tuples
  2. union-find: numbers, reversal by division; count the joined groups
  3. inverse:    walk the backward rule (subtract 1, then reverse) on a table
Methods for C
  1. forward:    follow every start until it meets 2 or a start already done
  2. backward:   grow the set of numbers that lead to 2, from 2 outwards
"""
import sys
import time
from array import array
from itertools import product

START = time.time()


def need(ok, message):
    if not ok:
        print("FAILED:", message)
        sys.exit(1)


def say(text):
    print("[%5.1fs] %s" % (time.time() - START, text), flush=True)


def claimed_loops(b, n):
    if n % 2 == 1 and b % 2 == 0:
        return 1
    return b ** (n // 2) // 2 + 1


# ---------- fixed number of digits ----------

def step_tuple(t, b, add=1):
    """Reverse the digit tuple t (first digit first), add, drop any overflow."""
    d = list(reversed(t))
    carry, i = add, len(d) - 1
    while carry and i >= 0:
        carry, d[i] = divmod(d[i] + carry, b)
        i -= 1
    return tuple(d)


def loops_by_tuples(b, n, step):
    """Loop lengths of a rule on all n-digit tuples.  A rule that is not
    one-to-one would run into an old tuple other than its start: caught."""
    seen, lengths = set(), []
    for start in product(range(b), repeat=n):
        if start in seen:
            continue
        t, length = start, 0
        while t not in seen:
            seen.add(t)
            length += 1
            t = step(t, b)
        need(t == start, "rule is not one-to-one, base %d, %d digits" % (b, n))
        lengths.append(length)
    need(sum(lengths) == b ** n, "loops do not cover everything")
    return lengths


def reverse_number(x, b, n):
    r = 0
    for _ in range(n):
        x, d = divmod(x, b)
        r = r * b + d
    return r


def loops_by_union_find(b, n, add=1):
    """The rule is one-to-one, so its loops are the connected groups."""
    size = b ** n
    parent = list(range(size))

    def find(x):
        while parent[x] != x:
            parent[x] = parent[parent[x]]
            x = parent[x]
        return x

    groups = size
    for x in range(size):
        p, q = find(x), find((reverse_number(x, b, n) + add) % size)
        if p != q:
            parent[p] = q
            groups -= 1
    return groups


def loops_by_inverse(b, n):
    """Count loops of y -> reverse(y - 1).  A map and its inverse have the
    same loops.  Row y of the table holds the reversal of y."""
    table = array("I", [0])
    for _ in range(n):              # put a new first digit d in front of y
        shorter = table
        table = array("I")
        for d in range(b):
            table.extend(array("I", [r * b + d for r in shorter]))
    size = b ** n
    need(len(table) == size, "table size")
    seen = bytearray(size)
    loops = covered = 0
    start = 0
    while start >= 0:
        y = start
        while not seen[y]:
            seen[y] = 1
            covered += 1
            y = table[y - 1]        # y = 0 reads table[-1], the last row
        need(y == start, "inverse rule is not one-to-one")
        loops += 1
        start = seen.find(0, start)
    need(covered == size, "inverse walk does not cover everything")
    return loops


def sizes(limit, max_base, smallest_n=2):
    return [(b, n) for b in range(2, max_base + 1)
            for n in range(smallest_n, 64) if b ** n <= limit]


def check_a_as_stated():
    x, met = "000", []
    while True:
        met.append(x)
        x = "%03d" % ((int(x[::-1]) + 1) % 1000)
        if x == "000" or len(met) > 1000:
            break
    need(len(met) == 1000 and len(set(met)) == 1000, "claim A, 000 to 999")
    say("A  as stated, on written numbers: %s ... %s, back to 000 after %d "
        "steps, %d different" % (" ".join(met[:6]), " ".join(met[-2:]),
                                 len(met), len(set(met))))


def check_b(name, count, cases):
    single = 0
    for b, n in cases:
        got, want = count(b, n), claimed_loops(b, n)
        need(got == want, "claim B by %s: base %d, %d digits: %d loops, "
             "claimed %d" % (name, b, n, got, want))
        single += n % 2 == 1 and b % 2 == 0
    say("AB %-10s %4d pairs (base, digits) agree, %d of them odd digits in "
        "an even base (one loop)" % (name, len(cases), single))


# ---------- leading zeros dropped ----------

def digits_of(x, b):
    """Digits of x >= 1, last digit first, no leading zero."""
    out = []
    while x:
        x, d = divmod(x, b)
        out.append(d)
    return out


def step_dropping(x, b, add=1):
    r = 0
    for d in digits_of(x, b):       # last digit comes first: reversed
        r = r * b + d
    return r + add


def starts_reaching_2(b, top, add=1):
    """How many starts 1..top reach 2, going forward.  A path that closes on
    itself without meeting 2 counts as a failure for all its numbers."""
    fate = {2: True}
    for start in range(1, top + 1):
        path, x = [], start
        while x not in fate:
            fate[x] = False         # stays False if the path closes on itself
            path.append(x)
            x = step_dropping(x, b, add)
        for p in path:
            fate[p] = fate[x]
    return sum(fate[x] for x in range(1, top + 1))


def set_leading_to_2(b, top):
    """Numbers 1..top from which 2 is reached inside 1..top, going backward.
    x leads to y when reverse(x) = y - 1.  Such x exist only if y - 1 >= 1 does
    not end in 0; they are the reversal of y - 1 with any zeros appended."""
    found = bytearray(top + 1)
    found[2] = 1
    todo = [2]
    while todo:
        r = todo.pop() - 1
        if r == 0 or r % b == 0:
            continue
        x = 0
        while r:
            r, d = divmod(r, b)
            x = x * b + d
        while x <= top:
            if not found[x]:
                found[x] = 1
                todo.append(x)
            x *= b
    return sum(found)


def check_c(limit_forward, limit_backward, max_base):
    for b in range(2, 2001):
        x, run = 2, []
        while True:
            run.append(x)
            x = step_dropping(x, b)
            if x == 2 or len(run) > b:
                break
        need(run == list(range(2, b + 1)), "claim C, final loop, base %d" % b)
    say("C  final loop is 2, 3, ..., b, back to 2 for every base 2..2000")
    # The numbers 1..b^n are closed under the rule: with at most n digits
    # the reversal is at most b^n - 1.  So 'top = b^n' loses no path.
    for name, count, limit in (("forward", starts_reaching_2, limit_forward),
                               ("backward", set_leading_to_2, limit_backward)):
        total = 0
        for b in range(2, max_base + 1):
            n = 1
            while b ** (n + 1) <= limit:
                n += 1
            top = b ** n
            got = count(b, top)
            need(got == top, "claim C %s, base %d: only %d of %d starts "
                 "reach 2" % (name, b, got, top))
            total += top
        say("C  %-8s every start 1..b^n reaches 2, bases 2..%d, largest "
            "b^n <= %d (%d starts)" % (name, max_base, limit, total))


# ---------- could these checks fail? ----------

def check_the_checkers():
    # Rules whose loop counts are known without this theory.
    for b, n in sizes(5000, 12):
        plain = loops_by_tuples(b, n, lambda t, b: step_tuple(t[::-1], b))
        need(len(plain) == 1, "adding 1 without reversing is one loop")
        mirror = loops_by_tuples(b, n, lambda t, b: t[::-1])
        need(len(mirror) == (b ** n + b ** ((n + 1) // 2)) // 2,
             "reversing alone: one loop per palindrome, one per other pair")
        # The backward rule really undoes the forward rule.
        for x in range(b ** n):
            y = (reverse_number(x, b, n) + 1) % b ** n
            need(reverse_number((y - 1) % b ** n, b, n) == x, "inverse")
    say("T  counter gives the known counts for 'add 1' and 'reverse' alone")

    two = loops_by_tuples(10, 3, lambda t, b: step_tuple(t, b, 2))
    need(len(two) == loops_by_union_find(10, 3, 2), "add 2: methods differ")
    need(len(two) > 1, "add 2 should break claim A")
    say("T  changed rule 'reverse, add 2' on 000..999: %d loops, longest %d, "
        "so claim A fails for it and the counter sees that"
        % (len(two), max(two)))

    cases = sizes(5000, 12)
    broken = sum(loops_by_union_find(b, n, 2) != claimed_loops(b, n)
                 for b, n in cases)
    need(broken > 0, "add 2 should break claim B")
    say("T  'reverse, add 2' misses the formula of claim B in %d of %d pairs"
        % (broken, len(cases)))
    got = starts_reaching_2(10, 1000, 2)
    need(got < 1000, "add 2 should break claim C")
    say("T  'reverse, add 2', zeros dropped, base 10: %d of the starts 1..1000 "
        "reach 2" % got)


def main():
    check_a_as_stated()
    check_the_checkers()
    check_b("tuples", lambda b, n: len(loops_by_tuples(
        b, n, step_tuple)), sizes(30000, 60))
    check_b("union-find", loops_by_union_find, sizes(60000, 60))
    check_b("inverse", loops_by_inverse, sizes(200000, 100))
    big = [(10, 7), (2, 23), (2, 24), (3, 14), (3, 15), (4, 11), (5, 10),
           (6, 9), (7, 8), (9, 7), (14, 6), (24, 5), (25, 5), (56, 4),
           (200, 3), (201, 3), (3000, 2), (3001, 2)]
    check_b("inverse", loops_by_inverse, big)
    say("   the last line's pairs: " + " ".join("%d^%d" % p for p in big))
    check_c(100000, 1000000, 40)
    say("ALL CHECKS PASSED: claims A, B and C hold in the ranges above")


if __name__ == "__main__":
    main()
