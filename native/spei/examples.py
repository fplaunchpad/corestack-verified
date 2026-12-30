"""The built program against model.py: examples.py PROGRAM [COUNT [SEED]]. The answers of the rule and of the ends of each range are written by hand as well."""
import pathlib, random, subprocess, sys, tempfile
sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
import model
M = None; G = 10 ** 9; asked = []; group = ''
def text(l): return ' '.join('M' if v is None else str(v) for v in l)
def case(name, q, *want): asked.append((group, name, q if isinstance(q, str) else text(q), text(want)))
def ask(v, first=2001, since=2001, until=2005, least=4, a=100, b=1, far=800): return [first, since, until, least, a, b, far, *v]
def januaries(l): return [x for i, v in enumerate(l) for x in [v] + [0] * (5 if i == len(l) - 1 else 11)]
def part(name, q, want):
    """Some places of an answer by hand: {(months, number in the list): (index, reason, cut, m)}. All others are those of model.py."""
    a = model.values(q); y = (len(q) - 13) // 12
    for (k, j), w in want.items():
        o = 1 + 4 * (j + {1: 0, 3: 12 * y, 12: 16 * y}[k]); assert tuple(a[o:o + 4]) == w, (name, k, j, a[o:o + 4], w); a[o:o + 4] = w
    case(name, q, *a)
ONE = [1, 2, 3, 4, 5, 3]; TWO = [0, 0, 1, 5, -1, 0]
def first(l, m, start=0, step=12, k=1): return {(k, start + step * i): (*(v if isinstance(v, tuple) else (v, 0, 0)), m) for i, v in enumerate(l)}
def rule():
    global group; group = 'of the rule'; fives = [-118, -62, 0, 62, 118]; no = lambda r: (M, r, 0)
    part('21', ask(januaries(ONE)), first(fives, 5) | first([no(3)] * 5, 5, 1) | first(fives, 5, 0, 4, 3) | first([-107, -37, 37, 107, -37], 4, 0, 1, 12))
    part('22', ask(januaries(TWO), until=2004), first([-54, -54, 71, 170, (-800, 0, 1)], 4)); part('22, signs turned', ask(januaries([-v for v in TWO]), until=2004), first([54, 54, -71, -170, (800, 0, 1)], 4))
    part('22, far 150', ask(januaries(TWO), until=2004, far=150), first([-54, -54, 71, (150, 0, 1), (-150, 0, 1)], 4))
    # The reference is 18 times that of 22: L1 = 27, L2 = 24, t = 3/4. For -5 y is -4/3 and r is 0, so the sum is beyond the curve.
    v = [0, 0, 18, 90, -5, 0]; part('r = 0', ask(januaries(v), until=2004), first([-54, -54, 71, 170, (-800, 0, 1)], 4)); part('r = 0, signs turned', ask(januaries([-x for x in v]), until=2004), first([54, 54, -71, -170, (800, 0, 1)], 4))
    for l, r in (([0, 0, 0, 7], 4), ([0, 7, 7, 7], 4), ([4, 4, 4, 4], 3)): part(f'23, {l}', ask(januaries([*l, 9, 0]), until=2004), first([no(r)] * 5, 4))
    part('23, three years', ask(januaries([0, 0, 1, 0]), until=2003), first([no(2)] * 3, 3))
    v = januaries(ONE); v[12] = M; part('24', ask(v), {(1, 12): (M, 1, 0, 4), (3, 4): (M, 1, 0, 4), (12, 0): (M, 1, 0, 3), (12, 1): (M, 2, 0, 3)})
    part('25, a = 1', ask(januaries(ONE), a=1, far=8), first([-1, -1, 0, 1, 1], 5)); part('25, far = 1', ask(januaries(ONE), a=1, far=1), first([-1, -1, 0, 1, 1], 5)); part('25, no years', ask(januaries(ONE), since=2050, until=2060), first([no(2)] * 5, 0))
    # Where two readings of the words are near. The last half year is in the reference, a `from` above 9,000 is a year, and too few sums come before equal ones.
    part('one sum, of the last half year', ask([0] * 18, first=9000, since=9001, until=9001), {(1, 0): (M, 2, 0, 1), (1, 5): (M, 2, 0, 1), (1, 6): (M, 2, 0, 0), (3, 1): (M, 2, 0, 1), (12, 0): (M, 2, 0, 1)})
    # A missing sum comes before equal ones, and before all but one that are equal.
    part('missing beside equal sums', ask(januaries([M, 0, 0, 0, 0, 0])), {(1, 0): (M, 1, 0, 4), (1, 12): (M, 3, 0, 4)}); part('missing beside all but one', ask(januaries([M, 0, 0, 0, 7, 0])), {(1, 0): (M, 1, 0, 4), (1, 12): (M, 4, 0, 4)})
    # The 12 months to June 2002 begin before 2002, and the sum is in a reference from 2002 on.
    part('a sum that begins before the reference', ask(januaries(ONE), since=2002), first([-107, -37, 37, 107, -37], 4, 0, 1, 12))
    # `least` = 5: a list of 5 sums is enough and one of 4 is not, also when the fifth is missing.
    part('least 5', ask(januaries(ONE), least=5), first([-118, -62, 0, 62, 118], 5) | first([no(2)] * 5, 4, 0, 1, 12)); part('least 5, one missing', ask(v, least=5), {(1, 0): (M, 2, 0, 4), (1, 12): (M, 1, 0, 4), (1, 1): (M, 3, 0, 5)})
    # b = 2 with the `a` of the table: the indices are half of those of 21.
    part('a = 100, b = 2', ask(januaries(ONE), b=2, far=400), first([-59, -31, 0, 31, 59], 5) | first([-54, -19, 19, 54, -19], 4, 0, 1, 12))
    # L1 = 0, L2 = 200 and t = 0, so E = 35.43, -35.43, 35.415 and -35.415. The last edges are at e = 8.05 and -8.05, where 1 - N(e) is 4.14 x 10^-16 and ln (N / (1 - N)) is 35.421. With few terms it is 35.435.
    part('beside the last edge', ask(januaries([-300, -300, 300, 300, 7086, -7086, 7083, -7083, 0]), until=2004, a=10, far=80), first([(80, 0, 1), (-80, 0, 1), 80, -80], 4, 48))
    z = [0] * 24
    for name, q, w in (('24 months', ask(z), 11), ('6 months', ask([0] * 6), 11), ('first 0', ask([0] * 18, first=0), 12), ('from above to', ask([0] * 18, since=5, until=4), 12), ('10^9 + 1', ask([0] * 17 + [G + 1]), 13), ('least 3', ask([0] * 18, least=3), 14), ('b = 0', ask([0] * 18, b=0), 15), ('far 801', ask([0] * 18, far=801), 16)): case('26, ' + name, q, w)
def close():
    """Reason 5. The reference -h, -h, h, h with h = 3q / 2 has L1 = 0, L2 = q and t = 0, so a sum of p has E = p / q. With a good fraction for an edge this is within
    10^-15 of it, by the digits of model.py. January and, for 3 months, March of the fifth year have this sum. The rule allows reason 5 there, and an index too. In the
    second line of each the sum is one more or one less, which is at least 10^-9 away, so there has to be an index."""
    global group; group = 'without a decision'
    for k, p, q in ((1, 1573331, 197187574), (2, 954077, 39858198), (5, 10559967, 147041506), (17, 21319031, 80867750), (-3, -1640371, 29368364), (-88, -192507441, 131624930)):
        assert abs(model.edge(model.F(2 * k - 1, 200)) - model.D(p) / q) < model.D(10) ** -15; l = [-3 * q // 2, -3 * q // 2, 3 * q // 2, 3 * q // 2]
        v = ask(januaries([*l, p, 0]), until=2004); a = model.values(v); y = 5
        for o in (1 + 4 * 48, 1 + 4 * (12 * y + 16)): assert a[o + 1:o + 4] == [0, 0, 4]; a[o:o + 4] = [M, 5, 0, 4]
        case(f'the edge of {k}', v, *a)
        for d, z in ((1, k), (-1, k - 1)): part(f'{d} beside the edge of {k}', ask(januaries([*l, p + d, 0]), until=2004), {(1, 48): (z, 0, 0, 4), (3, 16): (z, 0, 0, 4)})
def ends():
    """Both ends of each range, and the first of two refusals."""
    global group; group = 'at an end'; r = random.Random(7); v = [r.randint(-99, 99) for _ in range(66)]
    for name, good, bad, no in (('first', (1, 9000), (0, 9001, -1), 12), ('since', (1, 2001), (0, -5, 2006), 12), ('until', (2001, 9999), (2000, 10_000), 12), ('least', (4, 200), (3, 201, 0), 14), ('a', (100, 1000), (0, 1001, -1), 15), ('b', (1,), (0, 1001, -1), 15), ('far', (1, 800), (0, 801, -1), 16)):
        for x in good: q = ask(v, **{name: x}); case(f'{name} = {x}', q, *model.values(q)); assert asked[-1][3][:2] == '0 '
        for x in bad: case(f'{name} = {x}', ask(v, **{name: x}), no)
    for x in (1, 9999): q = ask(v, since=x, until=x); case(f'since and until = {x}', q, *model.values(q)); assert asked[-1][3][:2] == '0 '
    case('since and until = 10,000', ask(v, since=10_000, until=10_000), 12); case('since and until = 0', ask(v, since=0, until=0), 12)
    for a, b, far in ((1, 1000, 1), (125, 1000, 1), (124, 1000, 1), (1000, 1000, 8), (1000, 1000, 9), (1, 8, 1), (1, 9, 1), (1000, 1, 8000), (1000, 1, 8001), (3, 7, 3), (3, 7, 4)):
        q = ask(v[:30], until=2002, a=a, b=b, far=far); case(f'a {a}, b {b}, far {far}', q, *([0, *model.values(q)[1:]] if far * b <= 8 * a else [16]))
    for x, no in ((G, 0), (-G, 0), (G + 1, 13), (-G - 1, 13), (2 ** 64, 13), (M, 0)):
        for i in (0, 65): q = ask(v); q[7 + i] = x; case(f'{x} in month {i}', q, *([no] if no else model.values(q)))
    for n in (0, 5, 6, 7, 12, 17, 18, 19, 24, 29, 30, 2405, 2406, 2407, 2418): q = ask([3] * n); case(f'{n} months', q, *([11] if n not in (18, 30, 2406) else model.values(q)))
    bad = [('Year', 0, 0, 12), ('Balance', 7, G + 1, 13), ('Least', 3, 3, 14), ('Scale', 4, 0, 15), ('Far', 6, 0, 16)]
    for n, (x, i, w, no) in enumerate(bad):
        q = ask([0] * 18)
        for _, j, u, _ in bad[n:]: q[j] = u
        case(f'{x} and all behind it', q, no); case(f'Size and {x}', q + [0], 11)
def words():
    """Lines that are no question."""
    global group; group = 'of words'; q = ask(januaries(ONE)); s = text(q).split()
    for l in ('', 'M', '1 2 3', ' '.join(s[:6])): case(l or 'nothing', l, 2)
    case('seven words', ' '.join(s[:7]), 11)
    for i in range(7): case(f'M in place {i}', ' '.join(s[:i] + ['M'] + s[i + 1:]), 2)
    for x in ('x', '1.0', '+1', '-', 'm', 'NaN'):
        for i in (0, 6, 7, len(s) - 1): case(f'{x} in place {i}', ' '.join(s[:i] + [x] + s[i + 1:]), 2)
    case('blanks and zeros', '  ' + '\t'.join('00' + x if x[0] != '-' else x for x in s) + ' ', *model.values(q))
def curves():
    """Curves of all kinds: t near 0, near 1 and near -1, large and small sums, long references, and sums far outside."""
    global group; group = 'of a curve'; r = random.Random(3)
    for n in (4, 5, 7, 20, 60, 200):
        for name, f in (('even', lambda: r.randint(-999, 999)), ('large', lambda: r.randint(-G, G)), ('few values', lambda: r.randint(0, 2)), ('one far out', lambda: r.choice((0, 1, 1, 1, G))), ('one far below', lambda: -r.choice((0, 1, 1, 1, G))), ('skewed', lambda: r.randint(1, 30) ** 6)):
            q = ask([f() for _ in range(12 * n + 6)], until=2001 + n, least=4, far=r.choice((800, 300, 5))); case(f'{name}, {n} years', q, *model.values(q))
    # L1 = 500, L2 = 1,500,000,500 / 3 and t = -3 / 3,000,001. The sums lie between the edge with this t and the one with t = 0, so with t taken for 0 the index is one more.
    for p, z in ((3_990_340, 0), (-499_145_397, -62), (499_146_971, 61)): part(f't of a millionth, {p}', ask(januaries([-G, 0, 2000, G, p, 0]), until=2004), {(1, 48): (z, 0, 0, 4)})
    for d in (1, 2, 1000): l = [0, G, G + 0, 0]; q = ask(januaries([-G, -d, d + 1, G, 0, 5]), until=2004); case(f't near 0, {d}', q, *model.values(q))
    q = ask(januaries([-G, -G, -G, -G + 1, G, 0]), until=2005); case('t near 1', q, *model.values(q)); q = ask(januaries([G, G, G, G - 1, -G, 0]), until=2005); case('t near -1', q, *model.values(q))
def chance(n, seed):
    global group; r = random.Random(seed); few = lambda *l: r.choice(l)
    for i in range(n):
        group = 'by chance'; y = few(1, 2, 4, 5, 6, 9, 21); top = few(1, 2, 9, 200, 300_000, G); lost = few(0, 0, 0, .02, .3); start = few(2001, 1, 9000)
        v = [M if r.random() < lost else r.randint(-top, top) for _ in range(12 * y + 6)]; since = max(1, start + few(0, 0, 0, 1, -3)); a, b, far = few((100, 1, 800), (100, 1, 300), (100, 1, 5), (1, 1, 8), (10, 1, 80), (1000, 1, 500), (7, 3, 18), (300, 3, 30), (1, 6, 1))
        q = ask(v, start, since, max(since, start + y + few(0, 0, 0, -1, -2, 9)), few(4, 4, 4, 5, 20), a, b, far)
        if r.random() < .1: j = r.randrange(min(len(q), 20)); q[j] = few(M, 0, 1, 2, 3, 4, -1, 9, 201, 9001, G, G + 1, (q[j] or 0) + 1, (q[j] or 0) - 1); group = 'one word changed'
        case(f'{seed}/{i}', q, *model.values(q))
def everything(n=1_000, seed=1): asked.clear(); rule(); close(); ends(); words(); curves(); chance(n, seed); return asked
def check(run, n=1_000, seed=1):
    every = everything(n, seed)
    with tempfile.TemporaryDirectory(prefix='spei-') as t:
        a, b = pathlib.Path(t) / 'in', pathlib.Path(t) / 'out'; a.write_text(''.join(q + '\n' for _, _, q, _ in every)); subprocess.run([run, a, b], check=True, capture_output=True); got = b.read_text().split('\n')[:-1]
    if len(got) != len(every): sys.exit(f'{len(got)} answers to {len(every)} questions')
    bad = [(x, g) for x, g in zip(every, got) if x[3] != g]; count = {}; entries = indices = 0
    for x, g in zip(every, got):
        count[x[0]] = count.get(x[0], 0) + 1; w = g.split()
        if len(w) > 1: entries += len(w) // 4; indices += w[2::4].count('0')
    for (g, name, q, w), v in bad[:10]:
        at = next((i for i, (x, y) in enumerate(zip(v.split(), w.split())) if x != y), -1); print(f'WRONG {g}, {name}: {q[:160]}\n  value {at}: {v.split()[max(at, 0):][:4]} and not {w.split()[max(at, 0):][:4]}')
    print('examples: ' + ', '.join(f'{v} {k}' for k, v in count.items()) + f'; {entries} entries, {indices} with an index, the nearest edge {model.closest:.1e} from E; {len(bad)} wrong'); return len(bad)
if __name__ == '__main__': sys.exit(check(sys.argv[1], *map(int, sys.argv[2:])) > 0)
