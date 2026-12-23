"""Checks for the text. Python 3, no packages. A deck is a tuple of colours, top card first."""
import random
from collections import Counter
from math import gcd


def place(deck):
    """The place of the bottom-most card with the colour of the top card."""
    return max(i for i, colour in enumerate(deck) if colour == deck[0])


def move(deck, g=1):
    """Take the top card off. Put it below the bottom-most card of its colour, g other cards
    between them, or at the bottom if there are fewer than g. The top card counts itself."""
    rest = deck[1:]
    below = rest[place(deck):]                      # what lay below that bottom-most card
    above = rest[:place(deck)]
    return above + below[:g] + deck[:1] + below[g:]


def walk(deck, g=1):
    """(run-up, length of the loop, least place on the whole walk, decks of the loop)"""
    seen, path = {}, []
    while deck not in seen:
        seen[deck] = len(path)
        path.append(deck)
        deck = move(deck, g)
    start = seen[deck]
    return start, len(path) - start, min(map(place, path)), path[start:]


def rename(deck):
    """The first colour becomes 0, the next other colour 1, and so on."""
    names = {}
    return tuple(names.setdefault(colour, len(names)) for colour in deck)


def patterns(n, start=(), used=0):
    """Decks of n cards, one from each class that differs only in the names of the colours."""
    if len(start) == n:
        yield start
    else:
        for colour in range(used + 1):
            yield from patterns(n, start + (colour,), max(used, colour + 1))


def loops(n, g=1):
    """{name of the loop: (length, least place, number of colours)} for all loops of n cards"""
    found, done = {}, set()
    for deck in patterns(n):
        path = []
        while deck not in done:
            done.add(deck)
            path.append(deck)
            deck = rename(move(deck, g))
        if deck in path:
            ring = walk(deck, g)[3]
            found[min(map(rename, ring))] = (len(ring), min(map(place, ring)), len(set(deck)))
    return found


def weave(deck, j, colour, g=1):
    """Weave in j cards of the colour, g old cards after each of them."""
    out = ()
    for i in range(j):
        out += (colour,) + deck[g * i:g * i + g]
    return out + deck[g * j:]


def listed(n):
    """(start, woven numbers) for all loops of n cards according to the theorem"""
    def chains(left, S):
        if left == 0:
            yield ()
        for j in range(1, min(left, S) + 1):
            for more in chains(left - j, 2 * j - 2):
                yield (j,) + more
    for m in range(1, n + 1):
        for js in chains(n - m, m - 1):
            yield (0,) * m, js
    for j in range(1, n // 2 + 1):
        for z in range(n - 2 * j + 1):
            for tail in patterns(z):
                for js in chains(n - 2 * j - z, 2 * j - 2):
                    yield (0, 1) * j + tuple(c + 2 for c in tail), js


def build(start, js):
    for i, j in enumerate(js):
        start = weave(start, j, 100 + i)
    return start


def nested(n):
    """(numbers of cards m_1, ..., m_k) of n cards with the conditions for k >= 2 colours"""
    def outside(ms, left):
        if left == 0:
            yield ms
        for m in range(1, min(left, 2 * ms[0] - 2) + 1):
            yield from outside((m,) + ms, left - m)
    for last in range(1, n):
        for m in range(1, min(last, n - last) + 1):
            yield from outside((m, last), n - last - m)


def loose(deck):
    """The upper places of all loose pairs."""
    return [i for i in range(len(deck) - 1)
            if deck[i] == deck[i + 1] and any(c != deck[i] for c in deck[i + 2:])]


def bell(n):
    row = [1]
    for _ in range(n):
        new = [row[-1]]
        for x in row:
            new.append(new[-1] + x)
        row = new
    return row[0]


# The two tables of the text: loops by length 1, 2, 4, ... for n = 1, 2, ...; and all lengths
# for g cards between, g = 2 and g = 3, for n = 1, 2, ...
BY_LENGTH = [(1,), (1, 1), (1, 2), (1, 4), (1, 8, 1), (1, 20, 3), (1, 61, 6, 1),
             (1, 224, 12, 3), (1, 939, 29, 6, 1), (1, 4365, 84, 13, 3),
             (1, 22087, 291, 32, 6, 1)]
# Loops on which every card comes on top, n = 1, 2, ...; for n = 2 to 11 also counted in the
# French text that is cited.
FULL = [1, 2, 2, 3, 4, 6, 8, 11, 15, 21, 28, 38, 52, 71, 96, 131, 178, 242, 329, 448]
LENGTHS = {2: ["1", "1 2", "1 3", "1 2 3 4", "1 3 5 6", "1 2 3 6 12 15", "1 3 7 9 15 18",
               "1 2 3 4 6 8 9 18 21"],
           3: ["1", "1 2", "1 3", "1 2 4", "1 4 5 8 16", "1 2 3 4 6 8 20", "1 4 7 8 16 20",
               "1 2 4 8 12 20 28"]}


def longest(n):
    return 2 if n == 2 else 2 ** ((n - 1) // 2)


# The examples of the source.
line = "0120323 1203023 2103023 1030232 0130232 1302032 3102032 1020323 0120323".split()
assert all(move(tuple(a)) == tuple(b) for a, b in zip(line, line[1:]))
assert walk((0, 1, 1, 1, 2))[:2] == (6, 2)

# Loose pairs.
for n in range(1, 10):
    for deck in patterns(n):
        a, b = loose(deck), loose(move(deck))
        assert len(b) <= len(a) - (0 in a)

# All loops of up to 11 cards, found by moving all decks, against the list.
for n in range(1, 12):
    found, names = loops(n), []
    for start, js in listed(n):
        deck, k = build(start, js), len(js) + (len(set(start)) > 1)
        run_up, length, S, ring = walk(deck)
        assert run_up == 0 and length == 2 ** k and len(set(deck)) >= k + 1
        assert S == (2 * js[-1] - 2 if js else place(start))
        names.append(min(map(rename, ring)))
        assert found[names[-1]][:2] == (length, S)
        # The ruler: this deck stands at time 1.
        small = walk(start)[3]
        for t in range(1, 2 * length + 1):
            v = (t & -t).bit_length() - 1
            top = 100 + len(js) - 1 - v if v < len(js) else small[(t // 2 ** len(js) - 1) % len(small)][0]
            assert deck[0] == top
            deck = move(deck)
    assert len(names) == len(set(names)) == len(found)
    count = Counter(length for length, _, _ in found.values())
    assert count == {2 ** k: many for k, many in enumerate(BY_LENGTH[n - 1])}
    assert max(count) == longest(n) and count[1] == 1
    assert n < 2 or count[2] == (n - 1) // 2 + sum(bell(n - 2 * j) for j in range(1, n // 2 + 1))
    assert n < 5 or count[max(count)] == (1 if n % 2 else 3)
    for q in range(1, n + 1):
        assert n < 3 or max(length for length, _, colours in found.values() if colours <= q) \
            == 2 ** min(q - 1, (n - 1) // 2)
    # The length and the number k of colours that come on top; the loops on which all cards do.
    full = {}
    for name, (length, _, _) in found.items():
        ring = walk(name)[3]
        k = len({deck[0] for deck in ring})
        assert length == 2 ** (k - 1)
        if n == 1 or any(place(deck) >= n - 2 for deck in ring):    # a card lands at the bottom
            full[name] = k
    assert len(full) == FULL[n - 1]
    by_numbers = {(0,) * n: 1}
    for ms in nested(n):
        deck = (len(ms),) * ms[-1]
        for i in range(len(ms) - 1, 0, -1):
            deck = weave(deck, ms[i - 1], i)
        name = min(map(rename, walk(deck)[3]))
        assert name not in by_numbers
        by_numbers[name] = len(ms)
    assert by_numbers == full
    print(n, "cards, loops by length:", dict(sorted(count.items())), "all cards move:", len(full))
assert [1 + sum(1 for _ in nested(n)) for n in range(1, 21)] == FULL

# Larger decks.
random.seed(1)
for _ in range(20000):
    n, q = random.randint(3, 40), random.randint(1, 9)
    slow = fast = tuple(random.randrange(q) for _ in range(n))
    length = power = 1                              # Brent's method
    fast = move(fast)
    while slow != fast:
        if power == length:
            slow, power, length = fast, 2 * power, 0
        fast, length = move(fast), length + 1
    assert length & (length - 1) == 0 and length <= min(longest(n), 2 ** (len(set(slow)) - 1))
for n in range(5, 31):
    w = (n - 5) // 2
    deck = build((0, 1, 0, 1) + (2,) * (1 - n % 2), (2,) * w + (1,))
    assert len(deck) == n and walk(deck)[:2] == (0, longest(n))

# Run-ups.
known = [0, 0, 1, 4, 6, 11, 18, 24, 44, 58]         # A360361
for n in range(1, 11):
    best = 0
    for deck in patterns(n):
        run_up, length, least, _ = walk(deck)
        best = max(best, run_up)
        if n < 8:
            for j in range(1, least + 1):
                assert walk(weave(deck, j, 100))[:3] == (2 * run_up, 2 * length, 2 * j - 2)
    assert best == known[n - 1]
for text, run_up in ("01001", 3), ("001001", 4), ("011001234234", 105), ("0001234215435", 127):
    assert walk(tuple(text))[0] == run_up and walk(tuple(text))[2] >= 2
    for w in range(4):
        deck = build(tuple(text), (2,) * w + (1,))
        assert walk(deck)[0] == run_up * 2 ** (w + 1)

# g cards between.
for g in range(4):
    for n in range(1, 9):
        found = loops(n, g)
        if g == 0:
            assert {length for length, _, _ in found.values()} == {1}
            assert len(found) == sum(bell(i) for i in range(n))
        elif g == 1:
            continue
        else:
            assert " ".join(map(str, sorted({v[0] for v in found.values()}))) == LENGTHS[g][n - 1]
            print(g, "between,", n, "cards, loops by length:",
                  dict(sorted(Counter(length for length, _, _ in found.values()).items())))
        if g:
            for deck, (length, S, _) in found.items():
                for j in range(1, S // g + 1):
                    assert walk(weave(deck, j, 100, g), g)[:3] \
                        == (0, (g + 1) * length // gcd(length, g), (j - 1) * (g + 1))
assert walk(tuple("0011"), 2)[1] == 4 and walk(tuple("00101"), 2)[1] == 5
for g in range(1, 5):
    deck = (0,) * (g * g + g + 1)
    for k in range(6):
        assert len(deck) == (g + 1) * k + g * g + g + 1 and walk(deck, g)[:2] == (0, (g + 1) ** k)
        deck = weave(deck, g + 1, 100 + k, g)
print("all checks passed")