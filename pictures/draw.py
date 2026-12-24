#!/usr/bin/env python3
"""Draws the pictures of this repository, each one for a light and a dark page.

Every picture is worked out from the rules in its folder, and the asserts check that it shows what
the text beside it says. Python 3, no packages.   Run: python3 pictures/draw.py
"""
import math
from pathlib import Path

HERE = Path(__file__).parent
WIDE = 800
LIGHT = dict(ink="#1f2328", soft="#59636e", line="#b4bdc7", sheet="#eef1f4", plate="#ffffff",
             gold="#efb73e", blue="#5b8fd6", coral="#e2735f", green="#62ab7b",
             gold2="#f8e3b1", blue2="#d3e1f5", edge="#8a5a00", on="#1f2328", wood="#f6ead3", rim="#d9bd88")
DARK = dict(ink="#f0f6fc", soft="#9198a1", line="#4a525c", sheet="#1a2028", plate="#0d1117",
            gold="#e8b64c", blue="#6c9fe0", coral="#e67d6b", green="#6fb886",
            gold2="#57471f", blue2="#22344f", edge="#ffe2a0", on="#14181d", wood="#2b2418", rim="#6b5832")
FONT = "font-family=\"-apple-system,BlinkMacSystemFont,'Segoe UI','Noto Sans',Helvetica,Arial,sans-serif\""


def f(x):
    return ("%.1f" % x).rstrip("0").rstrip(".").replace("-0", "0" if abs(x) < .05 else "-0")


def pts(points):
    return " ".join(f(x) + "," + f(y) for x, y in points)


def text(x, y, words, colour, size=28, anchor="middle", more=""):
    return f'<text x="{f(x)}" y="{f(y)}" text-anchor="{anchor}" font-size="{size}" fill="{colour}"{more}>{words}</text>'


def arrow(x, y, c, long=44):
    """The arrow between before and after, the same in all pictures."""
    return (f'<path d="M{f(x)} {f(y)}h{long}m-13 -12l13 12l-13 12" fill="none" stroke="{c["soft"]}" stroke-width="4" '
            'stroke-linecap="round" stroke-linejoin="round"/>')


def save(name, high, draw):
    for theme, c in (("light", LIGHT), ("dark", DARK)):
        body = draw(c)
        (HERE / f"{name}-{theme}.svg").write_text(
            f'<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 {WIDE} {high}" width="{WIDE}" height="{high}" {FONT}>{body}</svg>\n')


# ---------------------------------------------------------------- six plates on a table
def table(c):
    out = [f'<rect x="3" y="13" width="794" height="194" rx="97" fill="{c["wood"]}" stroke="{c["rim"]}" stroke-width="3"/>'
           f'<rect x="12" y="22" width="776" height="176" rx="88" fill="none" stroke="{c["rim"]}" stroke-width="1.5" stroke-opacity=".5"/>']
    for x in range(76, 800, 130):
        out.append(f'<circle cx="{x}" cy="110" r="58" fill="{c["plate"]}" stroke="{c["rim"]}" stroke-width="2"/>'
                   f'<circle cx="{x}" cy="110" r="46" fill="none" stroke="{c["line"]}" stroke-width="1"/>')
    ink = f'fill="none" stroke="{c["on"]}" stroke-width="3" stroke-linecap="round" stroke-linejoin="round"'
    line = f'stroke="{c["edge"]}" stroke-width="1.5" stroke-linejoin="round"'
    out.append(f'<g transform="translate(76 110)"><path d="M0 -33L-31 14L6 30z" fill="{c["gold"]}" {line}/><path d="M0 -33L6 30L31 8z" fill="{c["gold"]}" {line}/>'
               f'<path d="M0 -33L6 30L31 8z" fill="#000" fill-opacity=".13"/><path d="M0 -33C-10 -12 -4 -6 2 -4S20 -8 31 8M2 -4C4 6 -8 2 -10 10S-22 6 -31 14M-10 10C-8 20 0 18 6 30" {ink}/></g>')
    out.append(f'<g transform="translate(206 110)"><circle r="20" fill="{c["sheet"]}" stroke="{c["line"]}" stroke-width="2"/>')
    for k in range(8):
        out.append(f'<circle cx="{f(30 * math.sin(k * math.pi / 4))}" cy="{f(-30 * math.cos(k * math.pi / 4))}" r="7.5" '
                   + (f'fill="{c["plate"]}" stroke="{c["soft"]}" stroke-width="2"/>' if k % 2 else f'fill="{c["gold"]}" {line}/>'))
    out.append('</g><g transform="translate(336 110)">')
    for k, name in enumerate(("coral", "gold", "blue", "coral", "green")):
        out.append(f'<rect x="-24" y="{-32 + 13 * k}" width="48" height="11" rx="3" fill="{c[name]}"/>')
    out.append(f'</g><g transform="translate(466 110)" stroke-linejoin="round"><path d="M4 -30L-32 -6L-2 24z" fill="{c["gold"]}" {line}/>'
               f'<path d="M4 -30L-2 24L34 2z" fill="none" stroke="{c["soft"]}" stroke-width="2" stroke-dasharray="4 4"/></g>')
    ring, x = [], 0                                                 # the same rule with three digits from 0 to 3
    while not ring or x:
        ring.append(x)
        x = (x % 4 * 16 + x // 4 % 4 * 4 + x // 16 + 1) % 64
    assert len(set(ring)) == len(ring) == 64
    out.append(f'<polygon transform="translate(596 110)" points="{pts((35 * math.sin(x * math.pi / 32), -35 * math.cos(x * math.pi / 32)) for x in ring)}" fill="none" stroke="{c["blue"]}" stroke-width="1.3" stroke-linejoin="round"/>')
    out.append('<g transform="translate(726 110)">')
    bar = lambda x, y, w, h, name: f'<rect x="{x}" y="{y}" width="{w}" height="{h}" rx="2" fill="{c[name]}" stroke="{c["on"]}" stroke-width="1.5"/>'
    out += [bar(-32, y, 64, 13, "gold") for y in (-27, -6.5, 14)] + [bar(x, -32, 13, 64, "blue") for x in (-27, -6.5, 14)]
    for x, y in ((-27, -27), (-6.5, -6.5), (14, -27), (-27, 14), (14, 14)):
        out.append(f'<path d="M{x - 2} {y}h17v13h-17z" fill="{c["gold"]}"/><path d="M{x - 2} {y}h17m0 13h-17" stroke="{c["on"]}" stroke-width="1.5"/>')
    out.append('</g>')
    return "".join(out)


# ---------------------------------------------------------------- any cut
# Points of the plane are (i, j), meaning iU + jV with U and V two sides of a triangle, as in proof.md. The cut is
# drawn there: two forks, and an arm to each of the corners (0,0), (1,0), (1,1), (0,1).
def smooth(points, steps=10):
    """A soft line through the points (Catmull-Rom)."""
    p = [points[0]] + points + [points[-1]]
    out = []
    for a, b, c, d in zip(p, p[1:], p[2:], p[3:]):
        for k in range(steps):
            t = k / steps
            out.append(tuple(.5 * (2*b[i] + (c[i]-a[i])*t + (2*a[i]-5*b[i]+4*c[i]-d[i])*t*t + (3*b[i]-a[i]-3*c[i]+d[i])*t**3)
                             for i in (0, 1)))
    return out + [points[-1]]


FORK1, FORK2 = (.34, .27), (.50, .62)
ARMS = {"a": smooth([FORK1, (.24, .10), (.10, .17), (0, 0)]),
        "b": smooth([FORK1, (.54, .32), (.66, .08), (.86, .13), (1, 0)]),
        "c": smooth([FORK2, (.72, .64), (.76, .90), (1, 1)]),
        "d": smooth([FORK2, (.34, .56), (.24, .82), (.10, .78), (0, 1)]),
        "m": smooth([FORK1, (.30, .42), (.48, .44), FORK2])}


def turned(g, p):
    """A motion is (sign, x, y): the shift by (x, y), after half a turn about (0,0) if the sign is -1."""
    return g[0] * p[0] + g[1], g[0] * p[1] + g[2]


def after(g, h):
    return (g[0] * h[0],) + turned(g, h[1:])


def flat(p, size):
    return (p[0] + p[1] / 2) * size, -p[1] * math.sqrt(3) / 2 * size


def opened():
    """The rim of the opened paper: walk around the cut and give half a turn at each corner."""
    g, rim = (1, 0, 0), []
    for arm in ("a", "b", "m", "c", "d", "back"):
        if arm == "m":
            rim += [turned(g, p) for p in ARMS["m"]]
        elif arm == "back":
            rim += [turned(g, p) for p in reversed(ARMS["m"])]
        else:
            corner = ARMS[arm][-1]
            rim += [turned(g, p) for p in ARMS[arm]]
            g = after(g, (-1, 2 * corner[0], 2 * corner[1]))
            rim += [turned(g, p) for p in reversed(ARMS[arm])]
    assert g == (1, 0, 0) and math.dist(rim[0], rim[-1]) < 1e-9      # the rim closes
    out = [rim[0]]
    for p in rim[1:]:
        if math.dist(p, out[-1]) > 1e-9:
            out.append(p)
    return out[:-1]


def inside(p, ring):
    x, y, odd = p[0], p[1], False
    for (ax, ay), (bx, by) in zip(ring, ring[1:] + ring[:1]):
        if (ay > y) != (by > y) and x < (bx - ax) * (y - ay) / (by - ay) + ax:
            odd = not odd
    return odd


def motions(reach):
    r = range(-reach, reach + 1)
    return [(s, 2 * i, 2 * j) for s in (1, -1) for i in r for j in r]


def any_cut(c):
    rim = opened()
    area = abs(sum(a[0] * b[1] - b[0] * a[1] for a, b in zip(rim, rim[1:] + rim[:1]))) / 2
    assert abs(area - 2) < 1e-6                                     # four triangles, each half a unit
    for k in range(400):                                            # the copies cover every spot once
        p = (k * .6180339) % 2 + .00123, (k * .7548777) % 2 + .00077
        assert sum(inside(turned((g[0], -g[0] * g[1], -g[0] * g[2]), p), rim) for g in motions(3)) == 1
    # The pyramid. Corner (x mod 2, y mod 2) of the plane is corner (x, y) of the solid.
    solid = {(0, 0): (-1, -.45, .58), (1, 0): (1, -.45, .58), (1, 1): (0, -.45, -1.15), (0, 1): (0, 1.18, 0)}
    def seen(p):
        spin, tip = math.radians(-52), math.radians(20)
        x, y, z = p
        x, z = x * math.cos(spin) + z * math.sin(spin), z * math.cos(spin) - x * math.sin(spin)
        y, z = y * math.cos(tip) - z * math.sin(tip), y * math.sin(tip) + z * math.cos(tip)
        return 140 + x * 118, 178 - y * 118
    def at(p):
        """Where a point of the plane lies on the solid, as seen, and on which face (the corner it misses)."""
        i, j = math.floor(p[0] + 1e-9), math.floor(p[1] + 1e-9)
        x, y = p[0] - i, p[1] - j
        w = {(i, j): 1 - x - y, (i+1, j): x, (i, j+1): y} if x + y <= 1 else {(i+1, j+1): x + y - 1, (i, j+1): 1 - x, (i+1, j): 1 - y}
        q = [0, 0, 0]
        for (a, b), part in w.items():
            for k in range(3):
                q[k] += part * solid[a % 2, b % 2][k]
        names = {(a % 2, b % 2) for a, b in w}
        return seen(q), ({(0, 0), (1, 0), (0, 1), (1, 1)} - names).pop()
    def front(missing):
        """Is this face turned towards us? In the plane its corners go round the same way as in the picture."""
        way = {(1, 1): [(0, 0), (1, 0), (0, 1)], (0, 0): [(1, 1), (0, 1), (1, 0)],
               (1, 0): [(0, 1), (1, 1), (0, 0)], (0, 1): [(1, 0), (0, 0), (1, 1)]}[missing]
        a, b, d = (seen(solid[k]) for k in way)
        return (b[0]-a[0]) * (d[1]-a[1]) - (b[1]-a[1]) * (d[0]-a[0]) < 0
    out, hidden, shown = [], [], []
    for missing in solid:
        if front(missing):
            face = [seen(solid[k]) for k in solid if k != missing]
            out.append(f'<polygon points="{pts(face)}" fill="{c["gold"]}" stroke="{c["edge"]}" stroke-width="1.5" stroke-linejoin="round"/>')
            if missing != (1, 1):
                out.append(f'<polygon points="{pts(face)}" fill="#000" fill-opacity=".13"/>')
    for arm in ARMS.values():
        fine = [tuple(a[k] + (b[k] - a[k]) * t / 6 for k in (0, 1)) for a, b in zip(arm, arm[1:]) for t in range(6)] + [arm[-1]]
        run, side = [], None
        for p, q in zip(fine, fine[1:]):
            now = front(at(((p[0] + q[0]) / 2, (p[1] + q[1]) / 2))[1])
            if now != side and run:
                (shown if side else hidden).append(run)
                run = run[-1:]
            run = (run or [at(p)[0]]) + [at(q)[0]]
            side = now
        (shown if side else hidden).append(run)
    out += [f'<polyline points="{pts(r)}" fill="none" stroke="{c["on"]}" stroke-width="3" stroke-opacity=".45" stroke-dasharray="1 7" stroke-linecap="round"/>' for r in hidden]
    out += [f'<polyline points="{pts(r)}" fill="none" stroke="{c["on"]}" stroke-width="5" stroke-linecap="round" stroke-linejoin="round"/>' for r in shown]
    out += [f'<circle cx="{f(x)}" cy="{f(y)}" r="7.5" fill="{c["on"]}" stroke="{c["gold"]}" stroke-width="2.5"/>' for x, y in map(seen, solid.values())]
    out.append(arrow(268, 168, c))
    # The floor.
    size, ox, oy = 84, 500, 196
    place = lambda p: tuple(a + b for a, b in zip(flat(p, size), (ox, oy)))
    out.append('<clipPath id="floor"><rect x="332" y="6" width="462" height="308" rx="18"/></clipPath>'
               f'<path id="one" d="M{pts(place(p) for p in rim)}z"/><clipPath id="in"><use href="#one"/></clipPath><g clip-path="url(#floor)">')
    for g in motions(5):
        if g == (1, 0, 0):
            continue
        dx, dy = flat(g[1:], size)
        if g[0] == 1:
            move = f"translate({f(dx)} {f(dy)})"
        else:
            move = f"translate({f(dx + 2 * ox)} {f(dy + 2 * oy)}) scale(-1)"
        x, y = place(turned(g, (.5, .5)))
        if 180 < x < 950 and -170 < y < 490:
            out.append(f'<use href="#one" transform="{move}" fill="{c["gold2"] if g[0] == 1 else c["blue2"]}" stroke="{c["soft"]}" stroke-width="1.5"/>')
    out.append(f'<use href="#one" fill="{c["gold"]}"/><g clip-path="url(#in)" stroke="{c["edge"]}" stroke-width="1.5" stroke-dasharray="5 5">')
    for k in range(-3, 4):
        for a, b in (((k, -4), (k, 4)), ((-4, k), (4, k)), ((k - 4, 4), (k + 4, -4))):
            (x1, y1), (x2, y2) = place(a), place(b)
            out.append(f'<path d="M{f(x1)} {f(y1)}L{f(x2)} {f(y2)}"/>')
    out.append(f'</g><use href="#one" fill="none" stroke="{c["ink"]}" stroke-width="4" stroke-linejoin="round"/>')
    marks = sorted({(round(p[0]), round(p[1])) for p in rim if math.dist(p, (round(p[0]), round(p[1]))) < 1e-6})
    out += [f'<circle cx="{f(x)}" cy="{f(y)}" r="6.5" fill="{c["on"]}" stroke="{c["gold"]}" stroke-width="2.5"/>' for x, y in map(place, marks)]
    out.append('</g>')
    return "".join(out)


# ---------------------------------------------------------------- the dinner table
def dinner_table(c):
    n = 12
    first = list(range(n))                                          # person x on chair x, person 0 is the host
    free = [0, 2, 4, 6, 8, 10, 11]                                  # the host, every second one, and the one behind the host
    second = list(first)
    for i, chair in enumerate(free):                                # all who get up go back by two free chairs
        second[free[i - 2]] = first[chair]
    pairs = lambda s: {frozenset((s[i], s[i - 1])) for i in range(n)}
    assert sorted(second) == first and not pairs(first) & pairs(second)
    assert [x for x in first if first[x] != second[x]] == free and len(free) == n // 2 + 1
    def spot(cx, chair, r):
        t = 2 * math.pi * chair / n
        return cx + r * math.sin(t), 160 - r * math.cos(t)
    out = [f'<marker id="tip" viewBox="0 0 10 10" refX="6" refY="5" markerWidth="4.2" markerHeight="4.2" orient="auto"><path d="M1 1L8 5L1 9" fill="none" stroke="{c["ink"]}" stroke-width="2.4" stroke-linecap="round" stroke-linejoin="round"/></marker>']
    for cx, seats in ((164, first), (636, second)):
        out.append(f'<circle cx="{cx}" cy="160" r="94" fill="{c["sheet"]}" stroke="{c["line"]}" stroke-width="2"/>')
        if seats is first:
            for chair in free:
                to = second.index(first[chair])
                (x1, y1), (x2, y2) = spot(cx, chair - .2, 98), spot(cx, to + .22, 95)
                back = (chair - to) % n
                mx, my = spot(cx, chair - back / 2, 100 - 18 * back)
                out.append(f'<path d="M{f(x1)} {f(y1)}Q{f(mx)} {f(my)} {f(x2)} {f(y2)}" fill="none" stroke="{c["ink"]}" stroke-width="3" marker-end="url(#tip)"/>')
        for chair, who in enumerate(seats):
            x, y = spot(cx, chair, 126)
            up = who in free
            out.append(f'<circle cx="{f(x)}" cy="{f(y)}" r="26" fill="{c["gold"] if up else c["plate"]}" stroke="{c["edge"] if up else c["soft"]}" stroke-width="2.5"/>'
                       + text(x, y + 9.5, who + 1, c["on"] if up else c["ink"], 27, more=' font-weight="600"'))
    out.append(arrow(378, 172, c) + text(400, 140, "7 get up", c["ink"]))
    out.append(text(636, 153, "all new", c["ink"]) + text(636, 187, "neighbours", c["ink"]))
    return "".join(out)


# ---------------------------------------------------------------- the deck that learns to count
def move(deck):
    """Top card off, and under the lowest of its colour with one card between (or to the bottom)."""
    low = max(i for i, colour in enumerate(deck) if colour == deck[0])
    rest = deck[1:]
    return rest[:low] + rest[low:low + 1] + deck[:1] + rest[low + 1:]


START = (0, 0, 1, 2, 1, 3, 3)


def counting_deck(c):
    line = "0120323 1203023 2103023 1030232 0130232 1302032 3102032 1020323 0120323".split()
    assert all(move(tuple(a)) == tuple(b) for a, b in zip(line, line[1:]))      # the example in the program
    decks = [START]
    while move(decks[-1]) not in decks:
        decks.append(move(decks[-1]))
    run_up = decks.index(move(decks[-1]))
    loop = len(decks) - run_up
    assert (run_up, loop) == (4, 8), (run_up, loop)
    decks += decks[run_up:]
    assert all(move(a) == b for a, b in zip(decks, decks[1:]))
    colours = [c["gold"], c["blue"], c["coral"], c["green"]]
    gap, wide, high, step = 16, 33, 27, 31
    x0 = (WIDE - (len(decks) * 37 - 4 + 2 * gap)) / 2
    x = lambda t: x0 + t * 37 + gap * ((t >= run_up) + (t >= run_up + loop))
    out = []
    for t, deck in enumerate(decks):
        for i, card in enumerate(deck):
            out.append(f'<rect x="{f(x(t))}" y="{10 + i * step}" width="{wide}" height="{high}" rx="5" fill="{colours[card]}"'
                       + (' opacity=".5"' if t < run_up else "") + '/>')
    y = 10 + 7 * step + 6
    for a, b, words in ((0, run_up - 1, "start"), (run_up, run_up + 7, "8 moves"), (run_up + 8, run_up + 15, "the same 8 again")):
        l, r = x(a), x(b) + wide
        out.append(f'<path d="M{f(l)} {y}v5q0 5 5 5H{f(r - 5)}q5 0 5 -5v-5" fill="none" stroke="{c["soft"]}" stroke-width="2.5" stroke-linecap="round"/>'
                   + text((l + r) / 2, y + 42, words, c["ink"]))
    return "".join(out)


# ---------------------------------------------------------------- twenty-two flips
WORD = "abcabcbcabcacbacbcbacb"


def flips(corners):
    """The triangle after 0, 1, ..., 22 flips. Side a joins the corners 0 and 1, b 1 and 2, c 2 and 0."""
    out = [corners]
    for side in WORD:
        t = out[-1]
        i = "abc".index(side)
        p, q, r = t[i], t[(i + 1) % 3], t[(i + 2) % 3]
        d = (q - p) / (q - p).conjugate()
        s = list(t)
        s[(i + 2) % 3] = d * (r - p).conjugate() + p
        out.append(s)
    return out


def twenty_two_flips(c):
    assert WORD == "a bcabc bcabc a cbacb cbacb".replace(" ", "") and len(WORD) == 22
    assert all(a != b for a, b in zip(WORD, WORD[1:]))
    way = flips([0j, 1 + 0j, .375 + .675j])                          # any shape will do; with this one nothing overlaps
    apart = lambda s, t: max(abs(a - b) for a, b in zip(s, t))
    assert apart(way[0], way[-1]) < 1e-9 and min(apart(way[0], t) for t in way[1:-1]) > .1
    def laid(k):                                                    # turn the whole picture by k degrees
        turn = complex(math.cos(math.radians(k)), math.sin(math.radians(k)))
        z = [turn * p for t in way for p in t]
        x, y = [p.real for p in z], [p.imag for p in z]
        return (max(x) - min(x)) / (max(y) - min(y)), turn, min(x), max(y), max(y) - min(y)
    _, turn, left, top, tall = max((laid(k) for k in range(180)), key=lambda x: x[0])
    size = 304 / tall
    place = lambda p: (((turn * p).real - left) * size + 6, (top - (turn * p).imag) * size + 8)
    way = [[place(p) for p in t] for t in way]
    colour = dict(a=c["coral"], b=c["blue"], c=c["green"])
    out = []
    for k, t in enumerate(way[1:-1], 1):                            # after an odd number of flips it lies on its back
        out.append(f'<polygon points="{pts(t)}" fill="{c["sheet"]}" fill-opacity="{1 if k % 2 else 0}" stroke="{c["soft"]}" stroke-width="1.5" stroke-linejoin="round"/>')
    home = way[0]
    out.append(f'<polygon points="{pts(home)}" fill="{c["gold2"]}" stroke="{c["ink"]}" stroke-width="2" stroke-linejoin="round"/>')
    def triangle(moving):
        """The gold triangle with its three coloured sides."""
        s = f'<polygon points="{pts(home)}" fill="{c["gold"]}">{moving(lambda t: t)}{moving(None)}</polygon>'
        for i, side in enumerate("abc"):
            part = lambda t, i=i: [t[i], t[(i + 1) % 3]]
            s += f'<polyline points="{pts(part(home))}" fill="none" stroke="{colour[side]}" stroke-width="7" stroke-linecap="round">{moving(part)}</polyline>'
        return s
    out.append(f'<g class="still">{triangle(lambda part: "")}</g>')
    # The list of flips, side by side with the way.
    tiles, y = [], 12
    for row in "a bcabc bcabc a cbacb cbacb".split():
        for i, side in enumerate(row):
            tiles.append((622 + i * 35, y))
            out.append(f'<rect x="{622 + i * 35}" y="{y}" width="31" height="38" rx="6" fill="{colour[side]}"/>'
                       + text(622 + i * 35 + 15.5, y + 28, side, c["on"], 26, more=' font-weight="600"'))
        y += 51
    # The moving triangle: one flip a second, then a rest. Seen from above, the free corner of a triangle that turns over
    # its side runs straight to its mirror image, so moving the corners in straight lines shows a real flip.
    rest, n = 7, len(WORD)
    total = n + rest
    times, spots, faces, turns = [0], [way[0]], [c["gold"]], [0]
    for k in range(n):
        times += [(k + .35) / total, (k + 1) / total]
        spots += [way[k], way[k + 1]]
        turns.append((k + .675) / total)
        faces.append(c["gold2"] if k % 2 == 0 else c["gold"])
    num = lambda x: ("%.4f" % x).rstrip("0").rstrip(".") or "0"
    run = f'dur="{total}s" repeatCount="indefinite"'
    splines = ";".join([".4 0 .6 1"] * (len(times)))
    def moving(part):
        if not part:
            return f'<animate attributeName="fill" {run} calcMode="discrete" keyTimes="{";".join(map(num, turns))}" values="{";".join(faces)}"/>'
        return (f'<animate attributeName="points" {run} calcMode="spline" keySplines="{splines}" keyTimes="{";".join(map(num, times))};1" '
                f'values="{";".join(pts(part(t)) for t in spots + [home])}"/>')
    out.append(f'<g class="moving">{triangle(moving)}'
               f'<rect width="37" height="44" rx="9" x="-60" y="-60" fill="none" stroke="{c["ink"]}" stroke-width="3">')
    when = ";".join(["0"] + [num((k + .2) / total) for k in range(n)] + [num((n + .6) / total)])
    for axis, i in (("x", 0), ("y", 1)):
        out.append(f'<animate attributeName="{axis}" {run} calcMode="discrete" keyTimes="{when}" values="-60;{";".join(str(t[i] - 3) for t in tiles)};-60"/>')
    out.append('</rect></g><style>.still{display:none}@media (prefers-reduced-motion:reduce){.moving{display:none}.still{display:inline}}</style>')
    return "".join(out)


# ---------------------------------------------------------------- reverse, add 1
def after_number(x):
    return (int(("%03d" % x)[::-1]) + 1) % 1000


def reverse_add_one(c):
    walk = [407]
    while after_number(walk[-1]) != 407:
        walk.append(after_number(walk[-1]))
    assert len(walk) == 1000 == len(set(walk))
    cx, cy, r = 604, 144, 136
    spot = lambda x, r=r: (cx + r * math.sin(x * math.pi / 500), cy - r * math.cos(x * math.pi / 500))
    out = [f'<polygon points="{pts(map(spot, walk))}" fill="none" stroke="{c["blue"]}" stroke-width=".7" stroke-opacity=".6" stroke-linejoin="round"/>']
    out.append(f'<polyline points="{pts(map(spot, walk[:5]))}" fill="none" stroke="{c["gold"]}" stroke-width="5" stroke-linejoin="round" stroke-linecap="round"/>')
    for x in walk[:5]:
        a, b = spot(x)
        out.append(f'<circle cx="{f(a)}" cy="{f(b)}" r="7" fill="{c["gold"]}" stroke="{c["on"]}" stroke-width="2"/>')
        a, b = spot(x, r + (30 if x == 508 else 14))
        out.append(text(a, b + 10, "%03d" % x, c["ink"], 26, "end" if a < cx - 40 else "start" if a > cx + 40 else "middle"))
    for k, x in enumerate(walk[:4]):
        y, back = 52 + k * 54, ("%03d" % x)[::-1]
        out.append(text(10, y, "%03d" % x, c["ink"], 30, "start", ' font-weight="600"') + arrow(78, y - 10, c, 34)
                   + text(130, y, back + " + 1 =", c["soft"], 30, "start") + text(322, y, "%03d" % walk[k + 1], c["ink"], 30, "end", ' font-weight="600"'))
    out.append(text(10, 280, "… all 1000, then 407 again", c["ink"], 30, "start"))
    return "".join(out)


# ---------------------------------------------------------------- cloths
def cloths(c):
    # OVER[i][j] is 1 if warp i (upright) lies over weft j (across).
    top_warps, top_wefts = {1, 3}, {0, 3}
    n = 5
    free = ["01001", "00010", "00100", "10000", "01100"]            # the crossings inside each of the two cloths
    over = [[1 if i in top_warps and j not in top_wefts else 0 if j in top_wefts and i not in top_warps else int(free[i][j])
             for j in range(n)] for i in range(n)]
    def one_cloth(warps, wefts):
        """Can one go from every thread to every other, always from a thread to one that it lies over?"""
        threads = [("up", i) for i in warps] + [("across", j) for j in wefts]
        for start in threads:
            met, todo = {start}, [start]
            for way, k in todo:
                below = [("across", j) for j in wefts if over[k][j]] if way == "up" else [("up", i) for i in warps if not over[i][k]]
                todo += [t for t in below if t not in met]
                met.update(below)
            if len(met) < len(threads):
                return False
        return True
    rest = [i for i in range(n) if i not in top_warps], [j for j in range(n) if j not in top_wefts]
    assert one_cloth(top_warps, top_wefts) and one_cloth(*rest) and not one_cloth(range(n), range(n))
    out = []
    step, wide = 48, 32
    long = n * step + 4
    def patch(x, y, warps, wefts):
        s = []
        bar = lambda x, y, w, h, colour: f'<rect x="{f(x)}" y="{f(y)}" width="{f(w)}" height="{f(h)}" rx="4" fill="{colour}" stroke="{c["on"]}" stroke-width="2"/>'
        for j in wefts:
            s.append(bar(x, y + 10 + j * step, long, wide, c["gold"]))
        for i in warps:
            s.append(bar(x + 10 + i * step, y, wide, long, c["blue"]))
        for i in warps:
            for j in wefts:
                if not over[i][j]:
                    a, b = x + 10 + i * step - 3, y + 10 + j * step
                    s.append(f'<path d="M{f(a)} {f(b)}h{wide + 6}v{wide}h-{wide + 6}z" fill="{c["gold"]}"/>'
                             f'<path d="M{f(a)} {f(b)}h{wide + 6}m0 {wide}h-{wide + 6}" stroke="{c["on"]}" stroke-width="2"/>')
        return "".join(s)
    out.append(patch(20, 43, range(n), range(n)))
    out.append(arrow(312, 165, c))
    out.append(patch(400, 72, *rest))
    out.append(patch(530, 6, sorted(top_warps), sorted(top_wefts)))
    return "".join(out)


if __name__ == "__main__":
    save("table", 220, table)
    save("any-cut", 320, any_cut)
    save("dinner-table", 320, dinner_table)
    save("counting-deck", 288, counting_deck)
    save("twenty-two-flips", 320, twenty_two_flips)
    save("reverse-add-one", 324, reverse_add_one)
    save("cloths", 330, cloths)
