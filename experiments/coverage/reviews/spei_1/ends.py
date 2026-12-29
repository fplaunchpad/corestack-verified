"""The extremes: t near 0, 1 and -1, r near 0, and scales of all kinds, by mine.py. usage: ends.py RUNNER SEED COUNT, beside mine.py."""
import pathlib, random, subprocess, sys, tempfile
sys.dont_write_bytecode = True; sys.path.insert(0, str(pathlib.Path(__file__).parent)); import mine
from fractions import Fraction as F
r = random.Random(int(sys.argv[2])); G = 10 ** 9; qs = []; near = {'t to 1': F(1), 't to -1': F(1), 't to 0': F(1), 'r above 0': F(1)}
for i in range(int(sys.argv[3])):
    Y = r.choice((5, 6, 9, 30)); n = 12 * Y + 6; v = [0] * n
    for m in range(12):
        for y in range(Y + (m < 6)):
            kind = (m + i) % 6
            v[12 * y + m] = {0: lambda: G if y == 1 else -G + (y == 2), 1: lambda: -G if y == 1 else G - (y == 2), 2: lambda: ((-G, -r.randint(1, 3), r.randint(1, 3), G)[y] if y < 4 else r.randint(-G, G)), 3: lambda: 0 if y < 2 else 18 if y == 2 else 90 if y == 3 else r.choice((-5, -4, -6)),
                4: lambda: ((-G, -G + 1, 0, G)[y] if y < 4 else r.choice((G, -G))), 5: lambda: ((0, 0, 18 * 10 ** 7, 9 * 10 ** 8)[y] if y < 4 else -5 * 10 ** 7 + r.choice((0, 1, -1)))}[kind]()
    b = r.randint(1, 1000); a = r.randint(max(1, -(-b // 8)), 1000); top = 8 * a // b; far = min(top, r.choice((top, 1, 60)), 400)
    if i % 3 == 0: a, b, far = r.choice(((100, 1, 800), (200, 2, 800), (1000, 10, 800), (1, 8, 1), (125, 1000, 1)))
    qs.append([2001, 2001, 2004 if i % 2 else 2001 + Y, 4, a, b, far, *v])
    for m in range(12):
        l = [v[12 * y + m] for y in range(4)]
        if len(set(l)) > 2:
            l1, l2, l3 = mine.moments(l); t = l3 / l2; near['t to 1'] = min(near['t to 1'], 1 - t); near['t to -1'] = min(near['t to -1'], 1 + t); near['t to 0'] = min(near['t to 0'], abs(t) or 1)
            for y in range(Y): s = 1 + t * (v[12 * y + m] - l1) / l2; near['r above 0'] = min(near['r above 0'], s if s > 0 else 1)
with tempfile.TemporaryDirectory() as t:
    i, o = pathlib.Path(t) / 'i', pathlib.Path(t) / 'o'; i.write_text(''.join(mine.line(q) + '\n' for q in qs)); subprocess.run([sys.argv[1], i, o], check=True, capture_output=True); got = o.read_text().splitlines()
bad = sum(mine.line(mine.answer(q)) != g for q, g in zip(qs, got, strict=True)); print({k: f'{float(x):.1e}' for k, x in near.items()}, bad, 'of', len(qs), 'differ')
