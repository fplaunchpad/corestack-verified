#!/usr/bin/env python3
"""Small maps of made-up numbers, through the built program and through a slow second one in plain Python that follows the text of the rule.
Both are by the same author, so this finds slips and no wrong reading.

    python3 native/trees/compare.py [PROGRAM] [HOW MANY]
"""
import random, sys
how_many = int(sys.argv.pop()) if len(sys.argv) > 2 else 1500
import importlib.util, pathlib, io, contextlib
spec = importlib.util.spec_from_file_location('examples', pathlib.Path(__file__).with_name('examples.py')); E = importlib.util.module_from_spec(spec)
with contextlib.redirect_stdout(io.StringIO()):
    try: spec.loader.exec_module(E)
    except SystemExit: pass
M, N = E.M, E.N

def patches(t, g, h, d, join, outside, least):
    at = lambda r, c: t[r][c] if 0 <= r < h and 0 <= c < d else outside
    beside = [(-1, 0), (1, 0), (0, -1), (0, 1)] + ([(-1, -1), (-1, 1), (1, -1), (1, 1)] if join == 8 else [])
    size = [[M if v == M else 2 if v == 0 else None for v in r] for r in t]
    for r0 in range(h):
        for c0 in range(d):
            if size[r0][c0] is None:
                seen, todo = {(r0, c0)}, [(r0, c0)]
                while todo:
                    r, c = todo.pop()
                    for i, j in beside:
                        q = (r + i, c + j)
                        if at(*q) == 1 and q not in seen: seen.add(q); todo.append(q)
                big = sum(g[r][2] for r, _ in seen) >= least; unsure = any(at(r + i, c + j) == M for r, c in seen for i, j in beside)
                for r, c in seen: size[r][c] = 1 if big else M if unsure else 0
    return size
def ring(t, size, g, h, d, outside, width):
    out = [[0] * d for _ in range(h)]
    for r in range(h):
        for c in range(d):
            if size[r][c] in (0, 2): continue
            if size[r][c] == M: out[r][c] = M; continue
            w, k, _ = g[r]; near = set()
            for i in range(-h - 1, h + 2):
                for j in range(-d - 1, d + 2):
                    x, y = max(0, 2 * abs(j) - 1) * w, max(0, 2 * abs(i) - 1) * k
                    if x * x + y * y < 4 * width * width: near.add(t[r + i][c + j] if 0 <= r + i < h and 0 <= c + j < d else outside)
            out[r][c] = 1 if 0 in near else M if M in near else 0
    return out
def context(m, g, h, d, gaps, outside, far):
    v = [[{0: M}.get(x, x) for x in r] for r in m]
    if not gaps: v = [[7 if x == M else x for x in r] for r in v]
    off = M if outside else 7; at = lambda r, c: v[r][c] if 0 <= r < h and 0 <= c < d else off
    def circle(r): w, k, _ = g[r]; a, b = far // k, far // w; return [(i, j) for i in range(-a, a + 1) for j in range(-b, b + 1) if (i * k) ** 2 + (j * w) ** 2 <= far * far]
    def among(r, c):
        x = at(r, c)
        if x == M: return M
        if x not in (6, 13): return 0
        o = [at(r + i, c + j) for i, j in circle(r)]; s, u, n = o.count(12), o.count(M), len(o)
        return 1 if 2 * s > n else 0 if 2 * (s + u) <= n else M
    def one(r, c):
        if at(r, c) != 12: return among(r, c)
        o = {among(r + i, c + j) for i, j in circle(r)}; return 2 if 1 in o else M if M in o else 0
    return [[one(r, c) for c in range(d)] for r in range(h)]

rng = random.Random(7); differ = 0
for n in range(how_many):
    h, d = rng.randint(1, 9), rng.randint(1, 9); g = [(rng.randint(8, 40) * 1000 + rng.randint(0, 999), rng.randint(8, 40) * 1000, rng.randint(1, 10) * 10**6) for _ in range(h)]
    flat = lambda t: [v for r in t for v in r]; e = rng.choice((207, 217, 209, 216)); gaps, outside = rng.randint(0, 1), rng.randint(0, 1)
    if e in (207, 217):
        p = rng.choice((.5, .7, .9)); t = [[1 if rng.random() < p else rng.choice((0, 0, M)) for _ in range(d)] for _ in range(h)]; join = rng.choice((4, 8)); least = rng.randint(1, 9) * 10**rng.randint(6, 8); width = rng.randint(1, 90_000) if e == 207 else 0
        read = [[0 if v == M and not gaps else v for v in r] for r in t]; off = M if outside else 0; want = patches(read, g, h, d, join, off, least)
        if e == 207: want = ring(read, want, g, h, d, off, width)
        args, maps, ground, hh, dd = [join, gaps, outside, least, width], [flat(t)], g, h, d
    elif e == 209:
        m = [[rng.choice((12, 12, 12, 12, 6, 13, rng.choice((0, 3, 7, M)))) for _ in range(d)] for _ in range(h)]; far = rng.randint(1, 100_000)
        want = context(m, g, h, d, gaps, outside, far); args, maps, ground, hh, dd = [0, gaps, outside, 0, far], [flat(m)], g, h, d
    else:
        vote = rng.randint(0, 1); m = [[rng.choice((6, 13, 8, 10, 1, 0, M)) for _ in range(d)] for _ in range(h)]; hh, dd = (2 * h + 4) // 5, (2 * d + 4) // 5; want = []
        for r in range(hh):
            for c in range(dd):
                o = [m[y // 2][x // 2] for y in range(5 * r, 5 * r + 5) for x in range(5 * c, 5 * c + 5) if y // 2 < h and x // 2 < d and m[y // 2][x // 2] not in (0, M)]
                want.append(M if not o else int(sum(v in (6, 13) for v in o) * 2 > len(o)) if vote == 0 else int(min(set(o), key=lambda k: (-o.count(k), k)) in (6, 13)))
        args, maps, ground = [vote], [flat(m)], None; want = [want]
    got = E.run(E.file(e, h, d, args, maps, ground))
    if got != (0, f'made {hh} {dd}\n', flat(want)): differ += 1; print('DIFFERS', e, h, d, args, maps, g, '\n  got   ', got, '\n  wanted', flat(want)) if differ < 4 else None
print(f'{how_many - differ} of {how_many} made-up maps give the same'); sys.exit(bool(differ))
