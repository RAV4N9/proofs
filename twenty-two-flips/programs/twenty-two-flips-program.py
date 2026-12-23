"""Checks for the note on lists of flips that bring every triangle home.
Python 3, standard library only, exact arithmetic except in part 6.   Run: python3 program.py

Every count uses halves. A list A followed by a list B read backwards brings the shape home exactly when A and B
lead to the same place, and is balanced exactly when A and B have the same net crossings. So all lists of 2k flips
are covered by comparing the places that all lists of k flips lead to."""
import itertools, math, random
from fractions import Fraction as Q
from collections import Counter

W22 = [0,1,2,0,1,2,1,2,0,1,2,0,2,1,0,2,1,2,1,0,2,1]           # a bcabc bcabc a cbacb cbacb
W20 = [0,1,2,0,1,2,3,1,0,3,1,0,2,1,0,2,3,0,1,3]               # ab cabc dbad ba cbac dabd
W30 = [0,1,2,3,1,0,2,1,3,2,0,3,1,2,3,0,1,3,2,1,0,2,3,1,2,0,3,2,1,3,0]   # faces on the floor

# 1. Balanced walks. A place is (dot of the small graph, net counts); an edge of the map is (kind, counts before it).
def cross(net, flow, kind, sign):
    """Cross an edge of the given kind forwards (sign 1) or backwards (-1)."""
    after = dict(net); after[kind] = after.get(kind, 0) + sign
    if not after[kind]: del after[kind]
    edge = (kind, frozenset((net if sign > 0 else after).items()))
    flow = dict(flow); flow[edge] = flow.get(edge, 0) + sign
    if not flow[edge]: del flow[edge]
    return after, flow
def flips(n):                                                  # n sides: odd flips forwards, even flips backwards
    return lambda w: [(s, s, 1 if len(w) % 2 == 0 else -1) for s in range(n) if not w or w[-1] != s]
def rolls(w):                                                  # w lists the faces, starting with face 0
    return [(h, (min(w[-1], h), max(w[-1], h)), 1 if w[-1] < h else -1)
            for h in range(4) if h != w[-1] and (len(w) < 2 or h != w[-2])]
def balanced(steps, start, most):
    """How many balanced lists there are of each length up to most."""
    level, found = [(start, {}, {})], Counter()
    def bag(level):
        d = {}
        for w, net, flow in level: d.setdefault(frozenset(flow.items()), []).append(w)
        return d
    first = bag(level)
    for k in range(1, most//2 + 1):
        level = [(w + (x,), *cross(net, flow, kind, sign)) for w, net, flow in level for x, kind, sign in steps(w)]
        second = bag(level)
        for key, ws in second.items():                         # lengths 2k (balanced walks have even length)
            found[2*k] += sum(join(v, w, start) for v in ws for w in ws)
    return {k: c for k, c in found.items() if c}
def join(v, w, start):
    """Is v followed by w backwards free of an undone step?"""
    return v[-1] != w[-1] if not start else v[-1] == w[-1] and v[-2] != w[-2]
def is_balanced(steps, w, start):
    net, flow, u = {}, {}, start
    for x in w[len(start):]:
        kind, sign = {y: (kind, sign) for y, kind, sign in steps(u)}[x]      # KeyError if a step is undone
        net, flow = cross(net, flow, kind, sign); u += (x,)
    return not flow

# 2. Flips in exact numbers. A number is x + y*sqrt(-D), kept as (x, y) with fractions x and y.
class Plane:
    def __init__(self, D=1): self.D = D
    def mul(self, a, b): return (a[0]*b[0] - self.D*a[1]*b[1], a[0]*b[1] + a[1]*b[0])
    def bar(self, a): return (a[0], -a[1])
    def div(self, a, b):
        n = b[0]*b[0] + self.D*b[1]*b[1]; c = self.mul(a, self.bar(b)); return (c[0]/n, c[1]/n)
    def add(self, a, b): return (a[0]+b[0], a[1]+b[1])
    def sub(self, a, b): return (a[0]-b[0], a[1]-b[1])
    def mirror(self, P, R):
        """(u, t) for the mirror z -> u bar(z) + t in the line through P and R."""
        d = self.sub(R, P); u = self.div(d, self.bar(d)); return u, self.sub(P, self.mul(u, self.bar(P)))
    def flip(self, T, i):
        u, t = self.mirror(T[i], T[(i+1) % len(T)])
        return [self.add(self.mul(u, self.bar(z)), t) for z in T]
def number(x): return (Q(x[0]), Q(x[1]))
def home_lists(T, most, D=1):
    """How many lists of each even length up to most bring T home (after an odd number it lies on its other face)."""
    E = Plane(D); T = [number(z) for z in T]; n = len(T); M = [E.mirror(T[i], T[(i+1) % n]) for i in range(n)]
    level, found = [((), (Q(1), Q(0)), (Q(0), Q(0)))], {}
    for k in range(1, most//2 + 1):
        new = []
        for w, m, p in level:
            for s in range(n):
                if w and w[-1] == s: continue
                u, t = M[s]
                if len(w) % 2 == 0: new.append((w+(s,), E.mul(m, u), E.add(p, E.mul(m, t))))
                else: new.append((w+(s,), E.mul(m, E.bar(u)), E.add(p, E.mul(m, E.bar(t)))))
        level = new; places = {}
        for w, m, p in level: places.setdefault((m, p), Counter())[w[-1]] += 1
        c = sum(sum(x.values())**2 - sum(y*y for y in x.values()) for x in places.values())
        if c: found[2*k] = c
    return found

# 3. Rolling a tetrahedron. L[i, j] is the length of the edge between corners i and j; face f misses corner f.
ROUND = {0: (1, 2, 3), 1: (0, 3, 2), 2: (0, 1, 3), 3: (0, 2, 1)}             # all faces the same way round
def roll_motions(L, root):
    """E[f, h] = (u, t): the motion z -> u z + t that takes the drawing of face h to where it lands from face f."""
    E = Plane(); F, R = {}, {}; side = lambda i, j: L[min(i, j), max(i, j)]
    for f, (i, j, k) in ROUND.items():
        a, b, c = side(i, j), side(i, k), side(j, k); x = (a*a + b*b - c*c)/(2*a)
        F[f] = {i: (a*0, a*0), j: (a, a*0), k: (x, root(b*b - x*x))}
    for f, h in itertools.permutations(range(4), 2):
        v, w = [x for x in range(4) if x not in (f, h)]
        u = E.div(E.sub(F[f][v], F[f][w]), E.sub(F[h][v], F[h][w])); R[f, h] = (u, E.sub(F[f][v], E.mul(u, F[h][v])))
    return R
def follow(R, w, one):
    E = Plane(); m, p = (one, one*0), (one*0, one*0)
    for f, h in zip(w, w[1:]): u, t = R[f, h]; m, p = E.mul(m, u), E.add(p, E.mul(m, t))
    return m, p
def home_rolls(L, most):
    E = Plane(); R = roll_motions(L, exact_root); found = {}
    def places(level):
        d = {}
        for w, m, p in level: d.setdefault((w[-1], m, p), Counter())[w[-2] if len(w) > 1 else None] += 1
        return d
    level = [((0,), (Q(1), Q(0)), (Q(0), Q(0)))]; old = places(level)
    for k in range(1, most//2 + 1):
        level = [(w+(h,), E.mul(m, R[w[-1], h][0]), E.add(p, E.mul(m, R[w[-1], h][1])))
                 for w, m, p in level for h in range(4) if h != w[-1] and (len(w) < 2 or h != w[-2])]
        new = places(level)
        for length, a, b in ((2*k-1, old, new), (2*k, new, new)):
            c = sum(x*y for key in a if key in b for i, x in a[key].items() for j, y in b[key].items() if i != j)
            if c: found[length] = c
        old = new
    return found
def exact_root(q):
    r = Q(math.isqrt(q.numerator), math.isqrt(q.denominator)); assert r*r == q; return r

# 4. One-parameter families of triangles. The corner between sides 0 and 1 is at 0, so a place is (m, D) with
# m = u^c and D = the sum of N(c', 2) u^c', both polynomials in x. A key (i, j) stands for z^i x^j, z^q = 1.
def cyclotomic(q):
    P = [-1] + [0]*(q-1) + [1]                             # x^q - 1, lowest power first
    for d in range(1, q):
        if q % d == 0: P = divide(P, cyclotomic(d))[0]
    return P
def divide(P, M):
    P, out = list(P), [0]*max(len(P)-len(M)+1, 0)
    for k in reversed(range(len(out))):
        out[k] = c = P[k+len(M)-1]
        for i, m in enumerate(M): P[k+i] -= c*m
    return out, P[:len(M)-1]
def family(u, q, most):
    """How many lists of each even length up to most bring the whole family home; u[s] = (i, j) as above."""
    M = cyclotomic(q); level, found = [((), (0, 0), {})], {}
    move = lambda m, s, sign: ((m[0] + sign*u[s][0]) % q, m[1] + sign*u[s][1])
    def reduced(D):
        rows = {}
        for (i, j), c in D.items(): rows.setdefault(j, [0]*q)[i] += c
        rows = {j: tuple(divide(r, M)[1]) for j, r in rows.items()}
        return frozenset((j, r) for j, r in rows.items() if any(r))
    for k in range(1, most//2 + 1):
        new, places = [], {}
        for w, m, D in level:
            sign = 1 if len(w) % 2 == 0 else -1
            for s in range(3):
                if w and w[-1] == s: continue
                after = move(m, s, sign); E = dict(D)
                if s == 2: e = m if sign > 0 else after; E[e] = E.get(e, 0) + sign
                new.append((w + (s,), after, E))
        level = new
        for w, m, D in level: places.setdefault((m, reduced(D)), Counter())[w[-1]] += 1
        c = sum(sum(x.values())**2 - sum(y*y for y in x.values()) for x in places.values())
        if c: found[2*k] = c
    return found

def volume_squared(L):
    """144 times the square of the volume of the tetrahedron with edge lengths L; it exists if this is positive."""
    a, b, c = L[0,1]**2, L[0,2]**2, L[0,3]**2; x, y, z = a+b-L[1,2]**2, a+c-L[1,3]**2, b+c-L[2,3]**2
    return 4*a*b*c + x*y*z - a*z*z - b*y*y - c*x*x

if __name__ == '__main__':
    random.seed(1)
    print('1. balanced lists, by length')
    print('   3 sides, up to 22:', balanced(flips(3), (), 22))
    print('   4 sides, up to 20:', balanced(flips(4), (), 20))
    print('   rolls from face 0, up to 30:', balanced(rolls, (0,), 30))
    print('   the three printed lists are balanced:', is_balanced(flips(3), W22, ()), is_balanced(flips(4), W20, ()),
          is_balanced(rolls, W30, (0,)))
    turns = lambda w, n: {tuple(p[x] for x in v[k:] + v[:k]) for v in (w, w[::-1]) for k in range(len(w))
                          for p in itertools.permutations(range(n))}
    print('   renamed, started elsewhere, read backwards:', len(turns(W22, 3)), len(turns(W20, 4)),
          sum(w[0] == 0 for w in turns(W30[:-1], 4)))
    print('   the relation printed by Isola and Piergallini is one of them:',
          tuple(int(x)-1 for x in '1231312312132131321323') in turns(W22, 3))
    print('2. lists that bring one shape home, by length, exact')
    for name, T, D, most in (
            ('triangle (0,0) (14,0) (5,12), sides 14, 15, 13', [(0,0), (14,0), (5,12)], 1, 22),
            ('isosceles triangle (0,0) (6,0) (3,7)', [(0,0), (6,0), (3,7)], 1, 14),
            ('isosceles triangle (0,0) (2,0) (1,5)', [(0,0), (2,0), (1,5)], 1, 14),
            ('isosceles triangle (0,0) (10,0) (5,3)', [(0,0), (10,0), (5,3)], 1, 14),
            ('triangle (0,0) (4,0) (0,3), sides 4, 5, 3', [(0,0), (4,0), (0,3)], 1, 4),
            ('equilateral triangle', [(0,0), (2,0), (1,1)], 3, 6),
            ('four sides (0,0) (5,1) (7,5) (0,4)', [(0,0), (5,1), (7,5), (0,4)], 1, 20)):
        print('  ', name + ', up to', str(most) + ':', home_lists(T, most, D))
    L = {(0,1): 29, (0,2): 52, (1,2): 75, (0,3): 110, (1,3): 117, (2,3): 102}   # the four areas are whole numbers
    assert volume_squared(L) > 0
    print('3. rolls that bring the tetrahedron with these edges home, up to 30, exact')
    print('  ', L, home_rolls({e: Q(x) for e, x in L.items()}, 30))
    print('4. lists that bring a whole family of triangles home, by length, exact')
    for q in range(2, 11):
        print('   one angle pi/%d, up to %d:' % (q, 2*q), family([(0,0), (1,0), (0,1)], q, 2*q))
    print('   isosceles, up to 14:', family([(0,1), (0,-1), (0,0)], 1, 14))
    print('   all triangles with one angle pi/11, up to 22:', family([(0,0), (1,0), (0,1)], 11, 22))
    E = Plane(); tried = 0
    while tried < 1000:
        n = random.randint(3, 9)
        T = [tuple(Q(random.randint(-50, 50), random.randint(1, 9)) for _ in range(2)) for _ in range(n)]
        if any(T[i] == T[i-1] for i in range(n)): continue
        names = random.sample(range(n), min(n, 4))
        for word in [W22] + [W20]*(n > 3):
            X = T
            for s in word: X = E.flip(X, names[s])
            assert X == T
        tried += 1
    print('5.', tried, 'random shapes with 3 to 9 corners, exact: home after the 22, and after the 20 if n > 3')
    worst = 0
    for _ in range(1000):
        P = [[random.random() for _ in range(3)] for _ in range(4)]
        R = roll_motions({(i, j): math.dist(P[i], P[j]) for i, j in itertools.combinations(range(4), 2)}, math.sqrt)
        m, p = follow(R, W30, 1.0); worst = max(worst, abs(m[0]-1), abs(m[1]), abs(p[0]), abs(p[1]))
    print('6. 1000 random tetrahedra, floating point: farthest from home after the 30: %.0e' % worst)
