"""Asks Vox and Lean the same questions about the rule and compares every answer. A test, not a proof.
usage: compare.py VOX_PROGRAM SPEC_FOLDER [WATERSHEDS]"""
import random, subprocess, sys, itertools, collections, pathlib
vox, spec = sys.argv[1:3]; n = int(sys.argv[3]) if len(sys.argv) > 3 else 4000
here = pathlib.Path(__file__).resolve().parent; r = random.Random(27)
odd = [-9, -1, 0, 14, 15, 255]; Q = []; about = collections.Counter()
# every pixel of plains and slopes with years 0 to 14, and all landforms with a few years
for s, t, l in itertools.product((0, 1), (0, 1, 2), (5, 6)):
    for y in itertools.product(range(15), repeat=3): Q.append('code|%d %d 1 %d %d %d %d' % (s, t, l, *y))
for s, t, i, l in itertools.product((0, 1), (0, 1, 2), (0, 1), [*range(1, 13), *odd]):
    for y in itertools.product((-9, 0, 1, 8, 13, 14, 255), repeat=3): Q.append('code|%d %d %d %d %d %d %d' % (s, t, i, l, *y))
codes = len(Q)
zone8 = ([[3626,2104,1216,1739,1315],[917,8430,352,217,83],[850,105,2376,3799,2869],[2230,5612,851,731,575]],
  [[214,754,947,3572,939,2153,411],[69,1416,254,673,90,4746,867],[79,3987,244,758,44,2431,1148]], [[17,78,1824],[0,0,5614]], [0,1,3], [0,3])
def table(size):
    t = [[r.randrange(10001) if r.random() < .3 else r.randrange(3000) for _ in range(size)] for _ in range(r.randint(1, 5))]
    return t + ([r.choice(t)] if r.random() < .3 else [])          # equal centres
text = lambda t: ';'.join(' '.join(map(str, c)) for c in t)
for i in range(n):
    five = table(5); some = lambda: r.sample(range(len(five)), r.randint(0, len(five)))      # labels of the terrain table
    c = zone8 if i % 2 else (five, table(7), table(3), some() or [0], some() or [0])
    area = lambda: r.choice([0, 1, 7, r.randint(1, 100), r.randint(1, 2_000_000_000)])
    years = r.sample([*range(1, 14), 0, 14, 255], r.randint(1, 6)); form = [5, 5, 6, 6, *r.sample(range(1, 12), 3), *([0, 12, 255] if i % 5 == 0 else [])]
    if i % 11 == 0: form = [1, 3, 8]                                # no plains and no slopes
    if i % 13 == 0: form = [0, 12]                                  # no landform
    px = [[r.choice(form), *(r.choice(years) for _ in range(3)), area(), int(r.random() < .95)] for _ in range(r.randint(1, 25))]
    fo = [[p[0], p[4], p[5]] for p in px] if i % 3 else [[r.choice(form), area(), 1] for _ in range(r.randint(1, 9))]
    if i % 7 == 0: fo = [[f, a, 1] for f, a in zip((6, 5, 7, 2, 8), (6, 2, 9, 6, 3))]
    least = 40_000_000_000; size = least + r.choice([-1, 0, 1, least, least, least])
    Q.append('labels|%d %d %d %d %d|%s|%s|%s|%s|%s|%s|%s' % (r.randrange(3), r.randrange(2), r.randrange(2), least, size, ' '.join(str(v) for p in fo for v in p),
        ' '.join(str(v) for p in px for v in p), text(c[0]), text(c[1]), text(c[2]), ' '.join(map(str, c[3])), ' '.join(map(str, c[4]))))
q = '\n'.join(Q) + '\n'
a = subprocess.run([vox], input=q, capture_output=True, text=True, check=True).stdout.splitlines()
b = subprocess.run([str(pathlib.Path.home()/'.elan/bin/lake'), 'env', 'lean', '--run', str(here/'Figures.lean')], cwd=spec, input=q, capture_output=True, text=True)
assert b.returncode == 0, b.stdout[-2000:] + b.stderr[-2000:]
b = b.stdout.splitlines(); assert len(a) == len(b) == len(Q), (len(a), len(b), len(Q))
bad = [(x, u, v) for x, u, v in zip(Q, a, b) if u != v]
for u in a[codes:]:
    for name, f in zip(('terrain', 'plains', 'slopes'), u.split('|')):
        f = f.split(','); about[name, ('no label' if f[0] == '-1' else 'label') + (', safe' if f[4] == 'true' else ', only its own lead is safe' if f[3] == 'true' else ', not safe')] += 1
print(f'{codes} pixels and {n} watersheds: {len(bad)} answers differ'); print(*(f'{k[0]} {k[1]} {v}' for k, v in sorted(about.items())), sep='; ')
for x in bad[:5]: print(*x, sep='\n  ')
sys.exit(bool(bad))
