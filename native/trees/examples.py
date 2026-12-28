#!/usr/bin/env python3
"""The worked examples 1 to 25 of the rule, a value on each side of every limit, and each value of each argument. The numbers that are expected
are written by hand. The built program reads each file and its output is compared.

    python3 native/trees/examples.py [PROGRAM]
"""
import itertools, pathlib, struct, subprocess, sys, tempfile
PROGRAM = sys.argv[1] if len(sys.argv) > 1 else str(pathlib.Path(__file__).resolve().parents[1] / 'build/trees_proof/trees')
M, N = -1_000_000, -9_999
wrong, count = [], 0

def file(entry, h, d, args, maps, ground=None):
    b = struct.pack('<8q', entry, h, d, *(list(args) + [0] * 5)[:5])
    if ground is not None: b += b''.join(struct.pack('<3q', *g) for g in ground)
    return b + b''.join(struct.pack(f'<{len(m)}i', *m) for m in maps)
def run(b):
    with tempfile.TemporaryDirectory() as t:
        i, o = pathlib.Path(t) / 'i', pathlib.Path(t) / 'o'; i.write_bytes(b)
        try: p = subprocess.run([PROGRAM, i, o], capture_output=True, text=True, timeout=30)
        except subprocess.TimeoutExpired: sys.exit(print('WRONG: no end in 30 seconds, and the rest is not run') or 1)
        out = o.read_bytes() if o.exists() else None
    return p.returncode, p.stdout, None if out is None else list(struct.unpack(f'<{len(out) // 4}i', out))
def same(name, got, want):
    global count
    count += 1
    if got != want: wrong.append(name); print(f'WRONG {name}\n  got    {got}\n  wanted {want}')
def gives(name, b, h, d, want): same(name, run(b), (0, f'made {h} {d}\n', want))
def refuses(name, b, why): same(name, run(b), (2, f'refused {why}\n', None))
def points(name, entry, args, cases):
    """Pixels one beside the other: a list of (numbers of the maps, result)."""
    k = len(cases[0][0]); gives(name, file(entry, 1, len(cases), args, [[c[0][i] for c in cases] for i in range(k)]), 1, len(cases), [c[1] for c in cases])
def text(s): return [{'?': M, 'N': N}.get(x, None) if x in '?N' else int(x) for x in s.split()]

W = H = 30_000; A = 9_000_000; HA = 100_000_000
def sizes(name, rows, want, join=8, gaps=1, outside=0, least=HA, g=(W, H, A)):
    m = [v for r in rows for v in text(r)]; h, d = len(rows), len(rows[0].split())
    gives(name + ', size', file(217, h, d, [join, gaps, outside, least, 0], [m], [g] * h), h, d, [v for r in want for v in text(r)])
def ring(name, rows, want, join=8, gaps=1, outside=0, least=HA, width=50_000, g=(W, H, A)):
    m = [v for r in rows for v in text(r)]; h, d = len(rows), len(rows[0].split())
    gives(name + ', ring', file(207, h, d, [join, gaps, outside, least, width], [m], [g] * h), h, d, [v for r in want for v in text(r)])
def around(name, rows, want, gaps=1, outside=0, circle=100_000, ground=None):
    m = [v for r in rows for v in r]; h, d = len(rows), len(rows[0])
    gives(name, file(209, h, d, [0, gaps, outside, 0, circle], [m], ground or [(W, H, A)] * h), h, d, [v for r in want for v in r])

# 1. Three years.
for vote, keep, want in [(0, 0, [1, 1, 0, 1, M, M, M, 0]), (1, 0, [1, 0, 0, M, M, M, M, 0]), (1, 1, [13, 8, 10, M, M, M, M, 5])]:
    points(f'1, vote {vote} {keep}', 206, [vote, keep], list(zip([(6, 13, 8), (6, 8, 13), (8, 10, 6), (6, M, 13), (6, M, 8), (M, M, 6), (0, 6, M), (5, 7, 5)], want)))
points('1, every class', 206, [0], [((c, c, M), 1 if c in (6, 13) else M if c == 0 else 0) for c in range(14)])
points('1, one of each', 206, [1, 1], [((1, 2, 3), 2), ((2, 1, 2), 2), ((3, 3, 1), 3), ((1, 3, 3), 3), ((M, 4, 0), M), ((4, 0, 4), 4)])
# 2. The global land cover map, and every number near it.
forest = {51, 52, 61, 62, 71, 72, 81, 82, 91, 92, 185}
other = {10, 11, 12, 20, 120, 121, 122, 130, 140, 150, 152, 153, 181, 182, 183, 184, 186, 187, 190, 200, 201, 202, 210, 220}
points('2', 182, [], [((51,), 1), ((185,), 1), ((184,), 0), ((120,), 0), ((0,), M), ((250,), M), ((15,), M), ((M,), M), ((2**31 - 1,), M), ((-2**31,), M)])
points('2, all', 182, [], [((v,), 1 if v in forest else 0 if v in other else M) for v in range(-5, 260)])
# 3, 4. From 10 m to 25 m.
def block(name, rows, tree, clas):
    m = [v for r in rows for v in text(r)]; h, d = len(rows), len(rows[0].split()); hh, dd = -(-2 * h // 5), -(-2 * d // 5)
    gives(name + ', tree', file(216, h, d, [0], [m]), hh, dd, text(tree)); gives(name + ', class', file(216, h, d, [1], [m]), hh, dd, text(clas))
def five(rows): return [r + ' ? ?' for r in rows] + ['? ? ? ? ?'] * 2
# The other three pixels hold a half or a quarter of the third row and column.
block('3', five(['8 6 6', '13 8 13', '8 13 8']), '1 1 0 0', '0 1 0 0')
block('4', five(['6 6 8', '13 13 10', '8 10 10']), '1 0 0 0', '1 0 0 0')
block('a half', ['6 7'], '0', '1'); block('a half, other order', ['7 6'], '0', '1'); block('a half, class 5', ['6 5'], '0', '0'); block('0 has no weight', ['6 0'], '1', '1'); block('nothing', ['0 ?'], '?', '?')
block('sides', ['6 6 6 6 6 7'], '1 1 0', '1 1 0'); block('sides, down', ['6', '6', '7'], '1 0', '1 0')
gives('trees before', file(216, 1, 6, [0, 1], [[1, 0, 1, 0, 1, M]]), 1, 3, [1, 1, M]); gives('trees before, less', file(216, 1, 6, [0, 1], [[1, 0, 0, 0, 1, 0]]), 1, 3, [0, 0, 0]); gives('trees before, a half', file(216, 2, 2, [0, 1], [[1, 1, 0, 0]]), 1, 1, [0])
# 5. The limit, 12 and 11 pixels.
full = ['1 1 1 1'] * 3; cut = ['1 1 1 1', '1 1 1 1', '1 1 1 0']
def framed(rows): d = len(rows[0].split()); return ['0 ' * (d + 1) + '0'] + ['0 ' + r + ' 0' for r in rows] + ['0 ' * (d + 1) + '0']
sizes('5', framed(full), ['2 2 2 2 2 2'] + ['2 1 1 1 1 2'] * 3 + ['2 2 2 2 2 2']); ring('5', framed(full), ['0 0 0 0 0 0'] + ['0 1 1 1 1 0'] * 3 + ['0 0 0 0 0 0'])
sizes('5, cut', framed(cut), ['2 2 2 2 2 2'] + ['2 0 0 0 0 2'] * 2 + ['2 0 0 0 2 2', '2 2 2 2 2 2']); ring('5, cut', framed(cut), ['0 0 0 0 0 0'] * 5)
# 6. Exactly 1 ha, and 1 cm2 less.
sizes('6', ['1 1 1 1'] * 4, ['1 1 1 1'] * 4, g=(25_000, 25_000, 6_250_000)); sizes('6, less', ['1 1 1 1'] * 4, ['0 0 0 0'] * 4, least=HA + 1, g=(25_000, 25_000, 6_250_000))
h4 = [(25_000, 25_000, 6_250_000)] * 3 + [(25_000, 25_000, 6_249_999)]
gives('6, one row less', file(217, 4, 4, [8, 1, 0, HA, 0], [[1] * 16], h4), 4, 4, [0] * 16); gives('6, one row less, limit too', file(217, 4, 4, [8, 1, 0, HA - 4, 0], [[1] * 16], h4), 4, 4, [1] * 16)
# 7. Two blocks that touch at a corner.
two = ['1 1 1 0 0 0', '1 1 1 0 0 0', '0 0 0 1 1 1', '0 0 0 1 1 1']; other_way = [' '.join(reversed(r.split())) for r in two]
for name, m in (('7', two), ('7, turned', other_way)):
    for join, v in ((8, 1), (4, 0)): sizes(f'{name}, join {join}', m, [r.replace('0', '2').replace('1', str(v)) for r in m], join=join)
# 8 to 10. Seven by seven, whole, with a hole and with a gap.
seven = ['1 1 1 1 1 1 1'] * 7; edge = ['0 ' * 8 + '0'] + ['0 1 1 1 1 1 1 1 0'] * 2
def nine(mid, centre): return edge + [f'0 1 1 {mid} {mid} {mid} 1 1 0', f'0 1 1 {mid} {centre} {mid} 1 1 0', f'0 1 1 {mid} {mid} {mid} 1 1 0'] + edge[::-1]
ring('8', framed(seven), nine(0, 0)); ring('9', nine(1, 0), nine(1, 0)); ring('10', nine(1, '?'), nine('?', '?')); sizes('10', nine(1, '?'), [r.replace('0', '2') for r in nine(1, '?')])
ring('10, gaps none', nine(1, '?'), nine(1, 0), gaps=0)
# 11. At the border of the grid.
border = ['1 1 1 1 1 1 0'] * 7
ring('11, open', border, ['? ? ? ? 1 1 0'] * 2 + ['? ? 0 0 1 1 0'] * 3 + ['? ? ? ? 1 1 0'] * 2, outside=1); ring('11, none', border, ['1 1 1 1 1 1 0'] * 2 + ['1 1 0 0 1 1 0'] * 3 + ['1 1 1 1 1 1 0'] * 2)
# 12. Small beside a gap, at a corner and at a side, and at the border.
gap = ['0 0 0 0', '0 1 1 0', '0 1 1 0', '0 0 0 ?']
sizes('12', gap, ['2 2 2 2', '2 ? ? 2', '2 ? ? 2', '2 2 2 ?']); ring('12', gap, ['0 0 0 0', '0 ? ? 0', '0 ? ? 0', '0 0 0 ?']); sizes('12, join 4', gap, ['2 2 2 2', '2 0 0 2', '2 0 0 2', '2 2 2 ?'], join=4)
ring('12, join 4', gap, ['0 0 0 0', '0 0 0 0', '0 0 0 0', '0 0 0 ?'], join=4); sizes('12, gaps none', gap, ['2 2 2 2', '2 0 0 2', '2 0 0 2', '2 2 2 2'], gaps=0)
for r, c in itertools.product(range(3), repeat=2):
    m = [['0'] * 3 for _ in range(3)]; m[1][1] = '1'
    if (r, c) != (1, 1):
        m[r][c] = '?'; side = r == 1 or c == 1
        for join in (4, 8):
            w = [['2'] * 3 for _ in range(3)]; w[r][c] = '?'; w[1][1] = '?' if side or join == 8 else '0'
            sizes(f'12, gap at {r} {c}, join {join}', [' '.join(x) for x in m], [' '.join(x) for x in w], join=join)
sizes('12, border', ['1 0', '0 0'], ['? 2', '2 2'], outside=1); sizes('12, border none', ['1 0', '0 0'], ['0 2', '2 2']); sizes('12, large at the border', ['1 0', '0 0'], ['1 2', '2 2'], outside=1, least=A)
# 13. Rows along a straight edge.
for side, rows in ((10_000, 5), (25_000, 2), (30_000, 2)):
    d = 13; line = ' '.join(['0'] + ['1'] * (d - 1)); want = ' '.join(['0'] + ['1'] * rows + ['0'] * (d - 1 - rows))
    n = 13
    got = run(file(207, n, d, [8, 1, 0, 1, 50_000], [[v for _ in range(n) for v in text(line)]], [(side, side, A)] * n)); same(f'13, {side}', (got[0], got[2][6 * d:6 * d + 13 - rows]), (0, text(want)[:13 - rows]))
# The ring asks for less than the width: a pixel at 45 m is not in one of 45 m, and in one of 45.001 m.
def strip(width, want):
    got = run(file(207, 1, 40, [8, 1, 0, 1, width], [[0] + [1] * 39], [(W, 1_000_000, A)])); same(f'less than the width {width}', got[2][:4], want)
strip(15_000, [0, 0, 0, 0]); strip(15_001, [0, 1, 0, 0]); strip(45_000, [0, 1, 0, 0]); strip(45_001, [0, 1, 1, 0])
# 14. Change of patches.
points('14', 218, [], [((a, b), {(0, 0): 0, (0, 1): 2, (0, 2): 6, (1, 0): 3, (1, 1): 1, (1, 2): 7, (2, 0): 4, (2, 1): 5, (2, 2): 8}.get((a, b), M)) for a in (0, 1, 2, M) for b in (0, 1, 2, M)])
# 15. How many pixels are in the circle, from the number of shrubs that makes just more than a half.
def disc(w, h, far): return [(i, j) for i in range(-9, 10) for j in range(-9, 10) if (i * h) ** 2 + (j * w) ** 2 <= far ** 2]
def shrubs(n, unknown=0, w=W, h=H, tree=6, far=100_000, outside=0):
    places = [p for p in disc(w, h, far) if p != (0, 0)]; m = {p: 12 for p in places[:n]}; m.update({p: M for p in places[n:n + unknown]}); m[(0, 0)] = tree
    got = run(file(209, 19, 19, [0, 1, outside, 0, far], [[m.get((r - 9, c - 9), 7) for r in range(19) for c in range(19)]], [(w, h, A)] * 19)); return got[2][9 * 19 + 9], [got[2][(i + 9) * 19 + j + 9] for i, j in places[:n]]
for name, w, h, n in (('0', 30_000, 29_800, 37), ('13.5', 29_178, 29_816, 37), ('28.6', 26_365, 29_866, 41), ('35', 24_604, 29_897, 43)):
    same(f'15, at {name}, places', len(disc(w, h, 100_000)), n); same(f'15, at {name}', (shrubs(n // 2, w=w, h=h)[0], shrubs(n // 2 + 1, w=w, h=h)[0]), (0, 1))
# At most the circle: four pixels at 90 m, and none of them at 89.999 m.
for far, n in ((90_000, 29), (89_999, 25)): same(f'15, circle {far}', (len(disc(W, H, far)), shrubs(n // 2, far=far)[0], shrubs(n // 2 + 1, far=far)[0]), (n, 0, 1))
# 16, 17. Trees among shrubs.
same('16, 18 shrubs', shrubs(18), (0, [0] * 18)); same('16, 19 shrubs', shrubs(19), (1, [2] * 19)); same('16, 18 and one', shrubs(18, 1), (M, [M] * 18))
same('16, 17 and one', shrubs(17, 1)[0], 0); same('16, 19 and 17', shrubs(19, 17), (1, [2] * 19)); same('17', shrubs(36, tree=13)[0], 1)
for c in (1, 2, 3, 4, 5, 7, 8, 9, 10, 11): same(f'17, class {c}', shrubs(36, tree=c), (0, [0] * 36))
same('17, class 0', shrubs(36, tree=0), (M, [M] * 36))
# 18. Contexts of three years, all of them.
points('18', 210, [0], [((1, 1, 0), 1), ((1, 2, 0), 0), ((1, M, 1), 1), ((1, M, 0), M)]); points('18, middle', 210, [1], [((1, 1, 0), 1), ((1, 2, 0), 2), ((1, M, 1), 1), ((1, M, 0), M)])
def vote(t, tie):
    for v in (0, 1, 2):
        if t.count(v) >= 2: return v
    return M if M in t else (t[1] if tie else 0)
for tie in (0, 1): points(f'18, all, tie {tie}', 210, [tie], [(t, vote(t, tie)) for t in itertools.product((0, 1, 2, M), repeat=3)])
# 19. Density and height.
for height, top in ((0, 2), (1, 3)):
    for gaps, name in itertools.product((0, 1), repeat=2):
        points(f'19, {height} {gaps} {name}', 212, [height, gaps, name], [((v, 1), v) for v in range(top + 1)] + [((M, 1), top if name else N), ((1, 0), N), ((M, 0), N), ((1, M), M if gaps else N), ((M, M), M if gaps else N)])
# 20 to 22. Overall change. The three numbers of the arguments are clash, gaps and blank.
points('20', 213, [0, 1, 0], [((1, 1, 0), 0), ((1, 1, -1), -1), ((1, 1, 5), 5), ((1, 1, -2), 0), ((3, 0, -1), -2), ((0, 4, 1), 2), ((0, 0, 1), N), ((M, M, 1), M), ((1, 1, M), 0), ((1, 1, 2), 0), ((1, 1, 1), 1), ((1, 1, 3), 3), ((1, 1, 4), 4)])
points('20, name', 213, [0, 1, 1], [((1, 1, M), 5), ((0, 0, M), N), ((0, 2, M), 2)])
for name in (0, 1):
    points(f'21, order {name}', 213, [0, 1, name], [((3, 1, 0), -2), ((3, 1, -1), -1), ((2, 2, 0), 2), ((1, 0, -1), N), ((3, 1, M), -2)])
    points(f'21, open {name}', 213, [1, 1, name], [((3, 1, 0), M), ((3, 1, -1), M), ((2, 2, 0), M), ((1, 0, -1), M), ((3, 1, M), M), ((0, 1, 0), M), ((1, 1, 0), 0), ((2, 0, 0), -2), ((0, 5, 0), 2), ((5, 5, 0), M), ((0, 0, 0), N)])
gaps = [(M, 1, 0), (M, 1, -1), (M, 0, -1), (3, M, 0), (M, M, 1)]
points('22, none', 213, [0, 0, 0], list(zip(gaps, [0, -1, N, -2, N]))); points('22, open', 213, [0, 1, 0], list(zip(gaps, [M] * 5))); points('22, none and clash', 213, [1, 0, 0], [((M, 1, 0), M), ((M, 0, -1), N)])
# 23. Both steps of part A. The output of the first is the input of the second.
where = [text(r.replace('a', '0').replace('b', '1').replace('c', '2')) + [3, 3] for r in ('a a c', 'b b c', 'c c a')] + [[3] * 5] * 2
three = [[{0: y[0], 1: y[1], 2: y[2], 3: M}[v] for r in where for v in r] for y in ((6, 6, 8), (6, 8, 8), (8, 6, 8))]
for v in (0, 1): same(f'23, vote {v}', run(file(216, 5, 5, [v, 1 - v], [run(file(206, 5, 5, [v, v], three))[2]]))[2][0], 1)
# 24. Whose row, and beyond the grid.
m = [[12] * 13 for _ in range(13)]; m[6][6] = 6
got = run(file(209, 13, 13, [0, 1, 0, 0, 100_000], [sum(m, [])], [(30_000 if r == 6 else 35_000, 30_000, A) for r in range(13)]))[2]
same('24', (got[6 * 13 + 6], got[6 * 13 + 9], got[5 * 13 + 9], got[5 * 13 + 8]), (1, 2, 0, 2)); around('24, alone, open', [[12]], [[M]], outside=1); around('24, alone, none', [[12]], [[0]]); around('24, a gap, none', [[12, M]], [[0, 0]], gaps=0)
around('24, a tree at the border', [[6]], [[M]], outside=1)
# 25. A map without trees.
sizes('25', ['0 0 0'] * 2, ['2 2 2'] * 2); ring('25', ['0 0 0'] * 2, ['0 0 0'] * 2, outside=1); points('25', 218, [], [((2, 2), 8)])

# Refused: each number on both sides of its limits.
G = [(W, H, A)]
def one(entry, args, *maps): return file(entry, 1, 1, args, [[m] for m in maps], G if entry in (207, 209, 217) else None)
good = {182: ([], [M]), 206: ([0], [6, 6, 6]), 207: ([8, 1, 0, HA, 50_000], [1]), 209: ([0, 1, 0, 0, 100_000], [6]), 210: ([0], [0, 1, 2]), 212: ([0, 1, 0], [1, 1]), 213: ([0, 1, 0], [1, 1, 0]), 216: ([0], [6]), 217: ([8, 1, 0, HA, 0], [1]), 218: ([], [0, 1])}
for e, (args, maps) in good.items(): same(f'{e} accepted', run(one(e, args, *maps))[:2], (0, 'made 1 1\n'))
for e in (0, 181, 183, 205, 208, 211, 214, 215, 219, -1, 206 + 2**32, 206 + 2**56, 2**63 - 1): refuses(f'entry {e}', one(e, []), 'entry')
values = {206: ([{0, 1}, {0}, {0}, {0}, {0}]), 207: ([{4, 8}, {0, 1}, {0, 1}, range(1, 10**16 + 1), range(1, 1_000_001)]), 209: ([{0}, {0, 1}, {0, 1}, {0}, range(1, 1_000_001)]), 210: ([{0, 1}, {0}, {0}, {0}, {0}]),
    212: ([{0, 1}] * 3 + [{0}] * 2), 213: ([{0, 1}] * 3 + [{0}] * 2), 216: ([{0, 1}, {0}, {0}, {0}, {0}]), 217: ([{4, 8}, {0, 1}, {0, 1}, range(1, 10**16 + 1), {0}]), 218: [{0}] * 5, 182: [{0}] * 5}
for e, (args, maps) in good.items():
    for k in range(5):
        for v in sorted({-1, 0, 1, 2, 3, 4, 5, 7, 8, 9, 999_999, 1_000_000, 1_000_001, 10**16 - 1, 10**16, 10**16 + 1, 2**56, 2**63 - 1, -2**63}):
            a = (args + [0] * 5)[:5]; a[k] = v
            if v in values[e][k] or (e == 216 and k == 1 and v == 1): same(f'{e} argument {k + 1} is {v}', run(one(e, a, *(maps if (e, k, v) != (216, 1, 1) else [1])))[0], 0)
            else: refuses(f'{e} argument {k + 1} is {v}', one(e, a, *maps), 'argument')
refuses('206, tree and class', one(206, [0, 1], 6, 6, 6), 'argument'); same('206, class and class', run(one(206, [1, 1], 6, 6, 6)), (0, 'made 1 1\n', [6])); refuses('216, trees and class', one(216, [1, 1], 1), 'argument')
ranges = {206: [(0, 13)] * 3, 209: [(0, 13)], 207: [(0, 1)], 217: [(0, 1)], 210: [(0, 2)] * 3, 218: [(0, 2)] * 2, 212: [(0, 2), (0, 1)], 213: [(0, 5), (0, 5), (-2, 5)], 216: [(0, 13)]}
for e, r in ranges.items():
    for k, (lo, hi) in enumerate(r):
        for v, ok in ((lo - 1, 0), (lo, 1), (hi, 1), (hi + 1, 0), (M, 1), (M - 1, 0), (M + 1, 0), (N, 0)):
            m = list(good[e][1]); m[k] = v; b = one(e, good[e][0], *m)
            same(f'{e} map {k} has {v}', run(b)[0], 0) if ok else refuses(f'{e} map {k} has {v}', b, 'value')
same('212 height 3', run(one(212, [1, 1, 0], 3, 1)), (0, 'made 1 1\n', [3])); refuses('212 height 4', one(212, [1, 1, 0], 4, 1), 'value'); refuses('212 a value no step uses', one(212, [0, 1, 0], 3, 0), 'value')
refuses('216 trees 6', one(216, [0, 1], 6), 'value')
for e in (207, 209, 217):
    for k, (lo, hi) in enumerate(((1_000, 1_000_000), (1_000, 1_000_000), (1, 10**11))):
        for v, ok in ((lo - 1, 0), (lo, 1), (hi, 1), (hi + 1, 0), (-1, 0), (2**56 + lo, 0)):
            g = [W, H, A]; g[k] = v; b = file(e, 2, 1, good[e][0], [good[e][1] * 2], [(W, H, A), g])
            same(f'{e} number {k} of a row is {v}', run(b)[0], 0) if ok else refuses(f'{e} number {k} of a row is {v}', b, 'row')
b = one(206, [0], 6, 6, 6)
for n in (0, 1, 63): refuses(f'{n} bytes', b[:n], 'length')
for bad in (b[:64], b[:-1], b + b'\0', b[:-4], b + b[-4:]): refuses(f'{len(bad)} bytes', bad, 'length')
def grid(h, d): return struct.pack('<8q', 182, h, d, 0, 0, 0, 0, 0)
for h, d, why in ((0, 1, 'grid'), (1, 0, 'grid'), (-1, 1, 'grid'), (1, -1, 'grid'), (-1, -1, 'grid'), (10**9, 1, 'length'), (10**9 + 1, 1, 'grid'), (31_623, 31_623, 'grid'), (31_622, 31_622, 'length'), (2**32, 2**32, 'grid'), (2**55, 2**55, 'grid'), (2**56 + 1, 1, 'grid')): refuses(f'grid {h} {d}', grid(h, d), why)
# Two reasons at once: the first in the order of the README is given. All pairs that a file can have, but for the grid with a wrong pixel, as a wrong
# grid says nothing of where a pixel is.
two = {'entry, grid': file(1, 0, 1, [], []), 'entry, argument': file(1, 1, 1, [9, 9, 9], [[1]]), 'entry, length': file(1, 1, 1, [], []), 'entry, row': file(1, 1, 1, [], [[1]], [(999, H, A)]), 'entry, value': file(1, 1, 1, [], [[999]]),
       'grid, argument': file(182, 0, 1, [1], []), 'grid, length': file(182, 0, 1, [], [[51]]), 'grid, row': file(217, 1, 0, good[217][0], [], [(999, H, A)]),
       'argument, length': file(182, 1, 1, [1], []), 'argument, row': file(217, 1, 1, [5, 0, 0, 1], [[1]], [(999, H, A)]), 'argument, value': file(182, 1, 1, [1], [[999]]),
       'length, row': file(217, 1, 1, good[217][0], [], [(999, H, A)]), 'length, value': file(182, 1, 1, [], [[999, 51]]), 'row, value': file(217, 1, 1, good[217][0], [[7]], [(999, H, A)])}
for name, b in two.items(): refuses(f'two reasons: {name}', b, name.split(',')[0])
refuses('two reasons: short, entry', file(1, 1, 1, [], [])[:63], 'length')
# More than 1,000 rows, and more than 1,000 columns, with windows of 1,000 pixels to each side. A line of pixels from north to south or from west
# to east. For 209 the pixels are 1 km the other way, so that the circle holds the 2,001 places of the line and one on each side of it.
def line(name, entry, args, m, along, across, want):
    n = len(m)
    gives(f'{name}, {n} rows', file(entry, n, 1, args, [m], [(across, along, 9)] * n), n, 1, want); gives(f'{name}, {n} columns', file(entry, 1, n, args, [m], [(along, across, 9)]), 1, n, want)
for n in (1_001, 2_500):
    line('large', 217, [8, 1, 0, 9 * n, 0], [1] * n, W, H, [1] * n); line('small', 217, [4, 1, 0, 9 * n + 1, 0], [1] * n, W, H, [0] * n)
# A ring of 1,000 pixels: a strip without trees, then trees that are 1 km wide the other way, so that nothing beside them is near enough.
for width, far in ((1_000_000, 1_000), (999_501, 1_000), (999_500, 999)):
    m = [0] + [1] * 2_499; line(f'ring of {width}', 207, [8, 1, 1, 1, width], m, 1_000, 1_000_000, [0] + [1] * far + [M] * (2_499 - far))
for more, yes in ((1_002, 1), (1_001, 0)):
    m = [7] * 2_500; m[1_250] = 6
    for k in range(1_250 - 1_000, 1_250 - 1_000 + more + 1): m[k] = 12 if k != 1_250 else 6
    want = [0] * 2_500; want[1_250] = yes
    if yes: want = [2 if v == 12 else w for v, w in zip(m, want)]
    line(f'{more} shrubs', 209, [0, 1, 0, 0, 1_000_000], m, 1_000, 1_000_000, want)
m = [12] * 2_500; m[1_250] = 6; line('shrubs far from the tree', 209, [0, 1, 0, 0, 1_000_000], m, 1_000, 1_000_000, [1 if k == 1_250 else 2 if abs(k - 1_250) <= 1_000 else 0 for k in range(2_500)])
# Every value of a byte in each of the eight of `least`.
for k in range(8):
    for x in range(256):
        v = bytearray((1).to_bytes(8, 'little')); v[k] = x; n = int.from_bytes(v, 'little', signed=True); b = bytearray(one(217, [8, 1, 0, 1, 0], 1)); b[48:56] = v
        want = (0, 'made 1 1\n', [1 if n <= A else 0]) if 1 <= n <= 10**16 else (2, 'refused argument\n', None); same(f'byte {k} of least is {x}', run(bytes(b)), want)
print(f'{count - len(wrong)} of {count} examples as expected'); sys.exit(bool(wrong))
