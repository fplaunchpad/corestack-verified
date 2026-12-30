"""ask.py PROGRAM COUNT SEED JOBS [WORK]: made-up questions as real layers have them, answered by own.py and by the program."""
import sys, os, random, subprocess, math, collections
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from own import *
from multiprocessing import Pool
NAMES = ['Asha Nadi', 'asha-nadi', 'ASHA_NADI', ' Asha  Nadi ', 'asha\tnadi\n', 'Asha Nadi.', 'Ashá Nadi', 'ASHÁ NADI', 'ashá nadi', 'Asha', 'asha-', '-', '', None, 'NA', 'n/a', 'N-A', 'n a', 'No-Data', 'no data', 'nodata', 'na.', 'नदी', 'नदी ',
  'Kaveri', 'Kaveri River', 'kaveri\u2013river', 'kaveri\u00a0river', 'kaveri river', 'Zz', 'zz', 'z', '{', 'Z{', '@', '[', '`', '0', '9', '\U0001f30a', '\uffff', 'I', 'İ', 'ı', 'ß', 'SS', 'É', 'é', 'E\u0301', 'na\r', 'N/A ', 'x' * 999, 'x' * 1000, 'X' * 1000, 'NN', 'data', 'nadata', 'Asha\x0bNadi', 'asha\x00nadi']
def star(R, cx, cy, r, n, k=0.5):
    a = sorted(R.random() for _ in range(n)); return [(cx + int(r * R.uniform(k, 1) * math.cos(6.2831853 * t)), cy + int(r * R.uniform(k, 1) * math.sin(6.2831853 * t))) for t in a]
def walk(R, p, step, n):
    out = [p]; a = R.random() * 6.28
    for _ in range(n): a += R.uniform(-.7, .7); s = step * R.random(); p = (p[0] + int(s * math.cos(a)), p[1] + int(s * math.sin(a))); out.append(p)
    return out
def odd(R, r):       # what files have: a first corner again, a corner twice, the other direction, another first corner
    r = list(r)
    if R.random() < .5: r.append(r[0])
    if r and R.random() < .3: i = R.randrange(len(r)); r.insert(i, r[i])
    if R.random() < .5: r.reverse()
    return r
def along(R, o):     # a line that uses the sides of the outline
    rs = [r for p in o for r in p if len(r) > 1]
    if not rs: return []
    r = R.choice(rs); i, n = R.randrange(len(r)), R.randint(1, len(r)); l = [r[(i + k) % len(r)] for k in range(n + 1)]
    c = R.random()
    if c < .3: l.reverse()
    elif c < .5 and n: (a, b), (c_, d) = l[0], l[1]; l = [(2 * a - c_, 2 * b - d), (2 * c_ - a, 2 * d - b)]     # longer than the side at both ends
    elif c < .6: l = l + l[::-1]
    return l
def lattice(R):
    m = R.choice([1, 2, 7, 500, 10**6, 10**9 + 7, 10**12, 2 * 10**12, 5 * 10**12, 10**13, 3 * 10**13]); X, Y = R.randint(-179 * U, 179 * U) // m * m, R.choice([0, R.randint(-59 * U, 59 * U)]) // m * m
    k = R.randint(3, 8); c = lambda: (X + m * R.randint(0, k), Y + m * R.randint(0, k))
    def ring():
        if R.random() < .5:
            a, b = c(), c(); return odd(R, [a, (b[0], a[1]), b, (a[0], b[1])])
        return odd(R, [c() for _ in range(R.randint(3, 6))])
    shape = lambda: [[ring() for _ in range(R.choice([1, 1, 2, 3]))] for _ in range(R.choice([1, 1, 2, 3]))]
    o = shape()
    if R.random() < .5: a = (X, Y); o = [[[a, (X + m * k, Y), (X + m * k, Y + m * k), (X, Y + m * k)]] + ([ring()] if R.random() < .5 else [])] + (o if R.random() < .3 else [])
    lines = []
    for _ in range(R.randint(0, 9)):
        parts = [[c() for _ in range(R.randint(0, 6))] for _ in range(R.randint(0, 3))]
        if R.random() < .4: parts.append(along(R, o))
        if parts and R.random() < .2: parts.append(R.choice(parts))
        lines.append((R.choice(NAMES), parts))
    if lines and R.random() < .3: lines.append(R.choice(lines))
    lakes = [(R.choice(NAMES), R.choice([shape, shape, lambda: o, lambda: [], lambda: [[[c()]]], lambda: [R.choice(o)]])()) for _ in range(R.randint(0, 4))]
    return o, lines, lakes
def layer(R):
    r = int(U * R.choice([.003, .01, .03, .1, .4])); cx, cy = int(R.uniform(68, 97) * U), int(R.uniform(8, 37) * U); q = R.choice([1, 10**3, 10**8, 10**9])
    snap = lambda l: [(x // q * q, y // q * q) for x, y in l]
    n = R.randint(8, 30); main = snap(star(R, cx, cy, r, n)); o = [[odd(R, main)]]
    if R.random() < .4: o[0].append(odd(R, snap(star(R, cx, cy, r // 4, 8))))
    if R.random() < .4: o.append([odd(R, snap(star(R, cx + int(1.4 * r), cy, r // 2, 9)))])
    if R.random() < .2: o.append([odd(R, snap(star(R, cx, cy, r // 8, 5)))])      # an island in the hole, or in the part
    lines = []; pool = R.sample(NAMES, 6)
    for _ in range(R.randint(1, 7)):
        parts = [snap(walk(R, (cx + R.randint(-r, r), cy + R.randint(-r, r)), r / 4, R.randint(1, 14))) for _ in range(R.randint(1, 4))]
        if R.random() < .3: parts.append(along(R, o))
        if R.random() < .2: c = R.choice(main); parts.append([(c[0] - 5 * q, c[1] - 3 * q), (c[0] + 5 * q, c[1] + 3 * q)])
        if R.random() < .1: parts.append(parts[0])
        lines.append((R.choice(pool), parts))
    lakes = []
    for _ in range(R.randint(0, 3)):
        c = R.random(); at = (cx + R.randint(-r, r), cy + R.randint(-r, r))
        if c < .4: s = [[odd(R, snap(star(R, *at, r // 3, 9)))]]
        elif c < .7:    # shares sides with the outline, and lies on either side of them
            i, k = R.randrange(n), R.randint(1, 5); s = [[odd(R, [main[(i + j) % n] for j in range(k + 1)] + snap([at]))]]
        else: s = [[odd(R, snap(star(R, *at, r // 2, 9))), odd(R, snap(star(R, *at, r // 6, 6)))], [odd(R, snap(star(R, at[0] + r // 2, at[1], r // 3, 6)))]]
        lakes.append((R.choice(NAMES), s))
    return o, lines, lakes
def edge(R):         # limits, refusals, centres far away
    k = R.random(); box = lambda x0, y0, x1, y1: [[(x0, y0), (x1, y0), (x1, y1), (x0, y1)]]; e = R.choice([-1, 0, 0, 1])
    w, h = 2 * U + R.choice([-1, 0, 1]), R.choice([2 * U + R.choice([-1, 0, 1]), 5 * 10**12])
    X, Y = R.choice([-180 * U, 180 * U - w, 77 * U]), R.choice([-60 * U, 60 * U - h, 13 * U, -h // 2])
    if k < .5: o = [box(X, Y, X + w, Y + h)]; X += w // 2; Y += h // 2
    elif k < .8: a = R.randint(1, 5); o = [box(X, Y, X + 10**12, Y + 10**12) + box(X + 10**14, Y + 3, X + 10**14 + 10**12 - a, Y + 3 + 10**12)]
    else: o = [box(X, Y, X + 10**10, Y + 10**10)]
    if R.random() < .1: o.append([[(X + R.choice([0, 3 * U]), Y)]])
    lines = [(R.choice(NAMES), [[(X, Y), (X + R.randint(0, 10**14), Y + R.randint(-10**14, 10**14))]]) for _ in range(R.randint(0, 3))]
    if R.random() < .2: lines.append((R.choice(['x' * 1000, 'x' * 1001, ' ' * 1001]), [[(R.choice([180 * U, 180 * U + 1, -180 * U - 1, X]), R.choice([60 * U, 60 * U + 1, Y]))]]))
    lakes = [(R.choice(NAMES + ['y' * 1001]), [box(X - 10**11, Y - 10**11, X + 10**13, Y + 10**13)])] if R.random() < .7 else []
    return o, lines, lakes
def many(R):         # one long river of many parts, many names
    o, _, lakes = layer(R); cs = [c for p in o for r in p for c in r]; x0, x1, y0, y1 = min(c[0] for c in cs), max(c[0] for c in cs), min(c[1] for c in cs), max(c[1] for c in cs)
    at = lambda: (R.randint(x0, x1), R.randint(y0, y1)); st = (x1 - x0) / 30
    lines = [('River %d' % R.randint(0, 30) if R.random() < .7 else 'river-7', [walk(R, at(), st, R.randint(1, 6)) for _ in range(R.randint(0, 5))]) for _ in range(R.randint(20, 60))]
    lines.append(('Long', [walk(R, at(), st, 4) for _ in range(40)])); return o, lines, lakes + lakes[:1]
KIND = [lattice] * 9 + [layer] * 7 + [edge] * 3 + [many]
def one(seed):
    R = random.Random(seed); q = R.choice(KIND)(R); return text(q), ' '.join(map(str, answer(q)))
if __name__ == '__main__':
    prog, n, s, jobs = sys.argv[1], *map(int, sys.argv[2:5]); work = sys.argv[5] if len(sys.argv) > 5 else '/tmp'
    with Pool(jobs) as P: made = P.map(one, range(s, s + n), chunksize=20)
    a, b = f'{work}/ask{s}.in', f'{work}/ask{s}.out'; open(a, 'w').write(''.join(q + '\n' for q, _ in made))
    if os.environ.get('SAVE'): open(os.environ['SAVE'], 'w').write(''.join(x + '\n' for _, x in made))
    r = subprocess.run([prog, a, b], capture_output=True, text=True); got = open(b).read().split('\n')[:-1]
    bad = [i for i, ((q, x), y) in enumerate(zip(made, got)) if x != y]; assert len(got) == n, (len(got), r)
    print(n, 'questions,', len(bad), 'differ;', collections.Counter(x.split()[0] for _, x in made), 'rivers', sum(int(x.split()[1]) for _, x in made if x[0] == '0'), 'lines', len(made))
    for i in bad[:3]: print(s + i, made[i][0][:1500], '\nown ', made[i][1], '\nprog', got[i])
