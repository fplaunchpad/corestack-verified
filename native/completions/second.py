"""The rule of rule.md a second time, in plain Python with exact numbers, and a comparison with the proved programs.

    second.py [COUNT [SEED]]      COUNT made-up inputs for each kind of job, with missing values, ties and refusals
    second.py answer              reads jobs from standard input, in the lines that job.ml describes, and writes answers

It calls nothing of the other programs of this repository. Build with build.sh first."""
import collections, itertools, math, pathlib, random, subprocess, sys
from fractions import Fraction
NONE = -10**12
here = pathlib.Path(__file__).parent.resolve()

# 106 and 116: areas of classes
def plot_ok(r, c, ground, maps):
    return all(1 <= g <= 2 * 10**9 for g in ground) and all(v >= -1 for m in maps for v in m)
def area(c, ground, m, wanted):
    return sum(ground[i // c] for i, v in enumerate(m) if wanted(v))
no_data = lambda v: v == 0 or v > 13
def classes(r, c, ground, m, codes):
    if not plot_ok(r, c, ground, [m]): return 'refused'
    a = area(c, ground, m, lambda v: v in codes)
    return f'{a} {math.floor(Fraction(a, 10**4) + Fraction(1, 2))} {area(c, ground, m, no_data)}'

# 58
def sown(n, season, r, c, ground, maps):
    if n < 8 or not 0 <= season < n or not plot_ok(r, c, ground, maps): return 'refused'
    if any((a < 0) != (b < 0) for m in maps for a, b in zip(maps[0], m)): return 'refused'
    needed = [*range(8), season]
    common = {k for k in range(r * c) if all(1 <= maps[j][k] <= 13 for j in needed)}      # the pixels that are compared
    size = lambda pixels: sum(ground[k // c] for k in pixels)
    beside = f'{size(common)} {size(k for k in range(r * c) if maps[season][k] >= 0)}'
    if not common: return f'no common land {beside}'
    crop = {j: size(k for k in common if maps[j][k] in (8, 10, 11)) for j in needed}
    for j in needed:
        if crop[j] > 5 * 10**13: return f'large {j} {beside}'
    eight = sum(crop[j] for j in range(8))
    if eight == 0: return f'never {beside}'
    part = Fraction(crop[season] * 8, eight)
    level = 2 if part <= Fraction(3, 4) else 1 if part < Fraction(17, 20) else 0
    return f'percent {crop[season]} {eight} {math.floor(part * 10**4)} {level} {beside}'

# 7: the published numbers for the groups A to D
CN = {'trees': (30, 55, 70, 77), 'grass': (39, 61, 74, 80), 'shrub': (39, 61, 74, 80), 'bare': (49, 69, 79, 84), 'crops': (64, 75, 82, 85), 'built': (82, 88, 91, 93)}
LABEL = ['water', 'trees', 'grass', 'flooded', 'crops', 'shrub', 'built', 'bare']
def land_cover(kind, season):
    grown = {8: (0,), 9: (1,), 10: (0, 1), 11: (0, 1, 2)}      # the seasons with a crop: kharif, rabi, zaid
    if kind in grown: return 'crops' if season in grown[kind] else 'shrub'
    return {1: 'built', 2: 'water', 3: 'water', 4: 'water', 5: 'shrub', 12: 'shrub', 6: 'trees', 13: 'trees', 7: 'bare'}.get(kind)
def curve(runs, cover, soil, season=0):
    if season not in (0, 1, 2): return 'no season'
    group = {0: 3, 1: 0, 2: 1, 3: 2, 4: 3, 11: 0, 12: 1, 13: 2, 14: 3}.get(soil)
    if cover is None: return 'no cover'
    if group is None: return 'no group'
    if cover in ('water', 'flooded'): return '100' if runs else 'holds all'
    return str(CN[cover][group])

# 193
def density(years, ahead, gap, n, cols):
    if not (years[0] < years[1] < years[2] <= years[0] + 100 and 1 <= ahead <= 100): return 'refused'
    inside, division, s1, s2, s3, d1, d2, d3 = cols
    for i in range(n):
        if inside[i] not in (0, 1): return 'refused'
        if inside[i] and not (0 <= division[i] <= 999 and all((s[i] == 1 and 25 <= d[i] <= 10**5) or (s[i], d[i]) == (0, 0) or s[i] == -1 for s, d in ((s1, d1), (s2, d2), (s3, d3)))): return 'refused'
    if not (0 <= gap <= 2 and 1 <= n): return 'refused'
    gone = sorted(d1[i] for i in range(n) if inside[i] == 1 and s1[i] == 1 and s3[i] == 0)
    if not gone: return 'no classes'
    low = gone[0]; k = next(k for k in itertools.count() if sum(d < low + 25 * (k + 1) for d in gone) * 1000 >= 995 * len(gone))
    far = low + 25 * k + 12
    def cls(d): return 1 if d >= far else next(i for i in range(1, 30) if i == 29 or d**29 >= far**(29 - i) * 25**i) + 1
    out = [far]
    for after, now, near in ((s2, s2, d2), (s3, s3, d3)):
        every, lost = collections.Counter(), collections.Counter()
        region = [None] * n
        for i in range(n):
            if inside[i] == 1 and s1[i] == 1 and after[i] != -1:
                c = cls(d1[i]); region[i] = (c, division[i])
                for key in (region[i], c): every[key] += 1; lost[key] += after[i] == 0
        def mm2(key): return math.floor(Fraction(625 * 10**6 * lost[key], every[key]))
        def rate(c, g):
            if every[c, g]: return mm2((c, g))
            if every[c]: return mm2(c)
            others = [j for j in range(1, 31) if every[j]]
            if gap == 0 or not others: return -2
            up = [j for j in others if j > c]
            if gap == 2: return mm2(min(up) if up else max(others))
            return mm2(min(others, key=lambda j: (abs(j - c), -j)))
        out += [mm2(region[i]) if region[i] else 0 if inside[i] == 1 and s1[i] == 0 else -1 for i in range(n)]
        out += [rate(cls(near[i]), division[i]) if inside[i] == 1 and now[i] == 1 else 0 if inside[i] == 1 and now[i] == 0 else -1 for i in range(n)]
    return ' '.join(map(str, out))

# 203 and 222: every pixel against every other
def distances(r, c, marked, mm2):
    return ' '.join(str(math.isqrt(min((x - i)**2 + (y - j)**2 for i, j in marked) * mm2[y])) if marked else '-1' for y in range(r) for x in range(c))
def places(c, m, wanted): return [(i % c, i // c) for i, v in enumerate(m) if wanted(v)]
def feature(r, c, ground, marked): return distances(r, c, marked, [100 * g for g in ground]) if all(1 <= g <= 2 * 10**9 for g in ground) else 'refused'
def mode(tie, votes):
    votes = [v for v in votes if 1 <= v <= 13]
    if not votes: return 0
    most = max(map(votes.count, votes)); best = [v for v in votes if votes.count(v) == most]
    return best[0] if len(set(best)) == 1 else min(best) if tie == 0 else best[-1] if tie == 1 else 0

# 121
def nearest(q): return math.floor(q + Fraction(1, 2))
def index(clip, rings, r, c, east, south, zone, ground):
    if min(east + south, default=1) <= 0: return 'refused'
    known = lambda h: -10**5 <= h <= 10**6
    out = []
    for inner, outer in rings:
        ring = [(a, b) for a in range(-outer, outer + 1) for b in range(-outer, outer + 1) if inner**2 < a * a + b * b <= outer**2]
        position = []
        for i, h in enumerate(ground):
            y, x = divmod(i, c); seen = []
            for a, b in ring:
                if 0 <= y + a < r and 0 <= x + b < c:
                    j = (y + a) * c + x + b
                    if known(ground[j]) and (zone[j] == 1 or not clip): seen.append(ground[j])
            position.append(nearest((h - Fraction(sum(seen), len(seen))) * 10**4) if zone[i] == 1 and known(h) and seen else None)
        t = [p for p in position if p is not None]; n = len(t); mean = Fraction(sum(t), n) if n else 0
        var = sum((p - mean)**2 for p in t) / n if n else 0
        for p in position:
            if p is None or var == 0: out.append(NONE); continue
            d = p - mean; square = 10**10 * d * d / var      # the square of 100,000 deviations
            root = math.isqrt(math.floor(square))
            out.append(500 + (root if d >= 0 else -root - (root * root != square)))
    return ' '.join(map(str, out))

def answer(line):
    job, *w = line.split(); w = list(map(int, w)); at = 0
    def take(n):
        nonlocal at; at += n; return w[at - n:at]
    def one(): return take(1)[0]
    if job in ('trees', 'single'):
        r, c = take(2); ground = take(r); return classes(r, c, ground, take(r * c), (6, 13) if job == 'trees' else (8, 9))
    if job == 'sown':
        n, season, r, c = take(4); ground = take(r); return sown(n, season, r, c, ground, [take(r * c) for _ in range(n)])
    if job == 'label':
        runs, label, soil = w; return curve(runs, LABEL[label] if 0 <= label < 8 else None, soil)
    if job == 'land':
        runs, kind, season, soil = w; return curve(runs, land_cover(kind, season), soil, season)
    if job == 'units':
        runs, season = take(2); kinds = take(one()); soils = take(one())
        if season not in (0, 1, 2) or len(kinds) != len(soils): return 'refused'
        all_ = [curve(runs, land_cover(k, season), s) for k, s in zip(kinds, soils)]
        return ' '.join({'holds all': '0'}.get(a, '-1') if not a.isdigit() else a for a in all_)
    def sized():
        r, c = take(2); return r, c, take(r * c)
    if job == 'uneven':
        ground = take(one()); rows = [take(one()) for _ in range(one())]; r, c = len(rows), len(rows[0]) if rows else 0
        if any(len(x) != c for x in rows): return 'refused | refused | refused'
        m = sum(rows, []); areas = [classes(r, c, ground, m, k) if len(ground) == r else 'refused' for k in ((6, 13), (8, 9))]
        return ' | '.join(areas + [distances(r, c, places(c, m, lambda v: v == 6), [10**6] * r)])
    if job == 'sown_of':
        n, season = take(2); ground = take(one()); maps = [sized() for _ in range(n)]
        if n < 8 or len({x[:2] for x in maps}) > 1 or maps[0][0] != len(ground): return 'refused'
        return sown(n, season, *maps[0][:2], ground, [x[2] for x in maps])
    if job == 'years':
        tie, n = take(2); ground = take(one()); maps = [sized() for _ in range(n)]
        if n != 3 or len({x[:2] for x in maps}) > 1 or maps[0][0] != len(ground): return 'refused'
        r, c = maps[0][:2]; return feature(r, c, ground, places(c, [mode(tie, v) for v in zip(*(x[2] for x in maps))], lambda v: v == 1))
    if job == 'index_of':
        clip, a, b, d, e = take(5); east, south = take(one()), take(one()); zone, ground = sized(), sized()
        if zone[:2] != ground[:2] or not len(east) == len(south) == ground[0]: return 'refused'
        return index(clip, ((a, b), (d, e)), *ground[:2], east, south, zone[2], ground[2])
    if job == 'density':
        gap, n = take(2); return density((2005, 2010, 2015), 1, gap, n, [take(n) for _ in range(8)])
    if job == 'density_of':
        *years, ahead, gap, n = take(6); return density(years, ahead, gap, n, [take(n) for _ in range(8)])
    if job == 'target':
        r, c, target, has, gap, side = take(6); m = take(r * c)
        return distances(r, c, places(c, m, lambda v: v == target and not (has and v == gap)), [side * side] * r) if 1 <= side <= 10**6 else 'refused'
    if job in ('roads', 'drainage'):
        r, c = take(2); ground = take(r); return feature(r, c, ground, places(c, take(r * c), (lambda v: v == 1) if job == 'roads' else (lambda v: 3 <= v <= 7)))
    if job == 'settlements':
        tie, r, c = take(3); ground = take(r); years = [take(r * c) for _ in range(3)]
        return feature(r, c, ground, places(c, [mode(tie, v) for v in zip(*years)], lambda v: v == 1))
    if job == 'index':
        clip, a, b, d, e, r, c = take(7); return index(clip, ((a, b), (d, e)), r, c, take(r), take(r), take(r * c), take(r * c))

def many(count, seed):
    """Jobs with maps, rows and columns that do not always fit, and every code of 7."""
    R = random.Random(seed); pick = R.choice; line = lambda *w: ' '.join(str(x) for part in w for x in (part if isinstance(part, list) else [part]))
    size = lambda usual: usual if R.random() < .93 else max(1, usual + pick([-1, 1]))
    for runs in (0, 1):
        for soil in range(-1, 17):
            for label in range(-1, 10): yield line('label', runs, label, soil)
            for kind in range(-1, 16):
                for season in range(-1, 5): yield line('land', runs, kind, season, soil)
    for _ in range(count):
        r, c = R.randint(1, 4), R.randint(1, 4); ground = lambda n: [n] + [pick([1, 10_000, 9_000_001, 2 * 10**9]) if R.random() > .02 else pick([0, 2 * 10**9 + 1]) for _ in range(n)]
        values = lambda n, codes: [pick(codes) for _ in range(n)]
        def sized(codes): a, b = size(r), size(c); return [a, b] + values(a * b, codes)
        rows = [size(c) for _ in range(r)]
        yield line('uneven', ground(size(r)), r, *[[n] + values(n, [6, 13, 8, 9, 1, 0, 14, 99, -1]) for n in rows])
        n = R.randint(8, 16); one = values(r * c, [8, 10, 11, 7]); usual = [r, c] + one
        yield line('sown_of', n, pick([n - 1, 0, R.randint(0, n - 1), n]), ground(size(r)), *[usual if R.random() < .95 else sized([8, 7, 0]) for _ in range(n)])
        n = pick([3, 3, 3, 3, 3, 2, 4]); yield line('years', R.randint(0, 2), n, ground(size(r)), *[sized([1, 1, 6, 8, 0]) for _ in range(n)])
        n = R.randint(0, 6); yield line('units', R.randint(0, 1), pick([0, 1, 2, 2, 3, -1]), [n] + values(n, range(-1, 15)), [m := size(n)] + values(m, range(-1, 16)))
        y = R.randint(1990, 2010); later = pick([1, 5, 50]); last = pick([0, 1, 5, 50, 51]); n = R.randint(1, 5)
        yield line('density_of', y, y + later, y + later + last, pick([1, 1, 100, 101, 0]), R.randint(-1, 3), n, [1] * n, [1] * n, [1] * n, values(n, [0, 0, -1]), [0] * n, values(n, [30, 60]), [0] * n, [0] * n)
        yield line('index_of 1 0 1 1 2', [m := size(r)] + [pick([30_000, 25_000])] * m, [m := size(r)] + [30_000] * m, sized([1, 1, 1, 0]), [r, c] + values(r * c, [0, 100, 300]))
    # more than 5,000 square kilometres: a row of 25,001 pixels of the largest size, with gaps in some years
    for _ in range(max(1, count // 60)):
        big, less = [8] * 25_001, [8] * 25_000 + [7]; gap = lambda m: m[:-2] + [0, 8] if R.random() < .3 else m
        yield line('sown', 9, 8, 1, 25_001, 2 * 10**9, *[gap(pick([big, less, less, less, less])) for _ in range(9)])

def made_up(count, seed):
    R = random.Random(seed); pick = R.choice; line = lambda *w: ' '.join(str(x) for part in w for x in (part if isinstance(part, list) else [part]))
    def shape(): return R.randint(1, 7), R.randint(1, 7)
    def ground(r, most=2 * 10**9):
        g = [pick([1, 2, 5000, 6_250_000, 9_000_000, 9_000_001, R.randint(1, most)]) for _ in range(r)]
        if R.random() < .05: g[0] = pick([0, -1, 2 * 10**9 + 1])
        return g
    for _ in range(count):
        r, c = shape()
        for job, codes in (('trees', (6, 13)), ('single', (8, 9))): yield line(job, r, c, ground(r), [pick([-1, 0, 14, R.randint(1, 13), *codes]) if R.random() > .003 else -2 for _ in range(r * c)])
        n = pick([7, *range(8, 17)]); outside = [R.random() < .2 for _ in range(r * c)]; crops = pick([[8, 10, 11, 9, 6], [9, 6, 1], [8]])
        maps = [[-1 if o else pick(crops) for o in outside] for _ in range(n)]
        if R.random() < .3: pick(maps)[R.randrange(r * c)] = pick([0, 14, -1, 8])
        if R.random() < .6:                                   # pixels without data, from few to most, in some of the years
            share = pick([.02, .1, .4]); poor = [m for m in maps if R.random() < .6]
            for m in poor: m[:] = [pick([0, 14, 99]) if v >= 0 and R.random() < share else v for v in m]
        yield line('sown', n, pick([n - 1, n - 1, 0, R.randint(-1, n)]), r, c, ground(r), *maps)
        # A gap of 75 or 85 percent exactly: one row of 100 pixels, of which the season has 75 or 85.
        s = pick([74, 75, 76, 84, 85, 86, 100]); yield line('sown 9 8 1 100', pick([1, 9_000_000]), *[[8] * 100] * 8, [8] * s + [7] * (100 - s))
        yield line('label', R.randint(0, 1), R.randint(-1, 9), R.randint(-1, 15))
        yield line('land', R.randint(0, 1), R.randint(-1, 14), R.randint(0, 2), R.randint(-1, 15))
        n = R.randint(1, 40); cols = [[pick([1, 1, 1, 0]) for _ in range(n)], [pick([1, 2, 999]) for _ in range(n)]]
        chance = pick([.1, .4]); states = [[pick([-1, 0, 1]) if R.random() < chance else 1 for _ in range(n)] for _ in range(3)]
        far = pick([60, 150, 3000]); near = [[(R.randint(25, far) if s == 1 else 0 if s == 0 else pick([-1, 0, 7])) for s in ss] for ss in states]
        if R.random() < .05: near[0][0] = 24
        yield line('density', R.randint(0, 2), n, *cols, *states, *near)
        yield line('target', r, c, pick([0, 1, 5]), R.randint(0, 1), pick([0, 9]), pick([0, 1, 30, 30_000, 25_000, 10**6, 10**6 + 1, 7_071]), [pick([0, 1, 5, 9, 9, 9, 9]) for _ in range(r * c)])
        yield line('roads', r, c, ground(r), [pick([0, 0, 0, 0, 1, 2, -1]) for _ in range(r * c)])
        yield line('drainage', r, c, ground(r), [pick([0, 0, 0, 1, 2, 2, 3, 7, 8]) for _ in range(r * c)])
        yield line('settlements', R.randint(0, 2), r, c, ground(r), *[[pick([1, 1, 6, 8, 0, 14, -1]) for _ in range(r * c)] for _ in range(3)])
        r, c = R.randint(1, 9), R.randint(1, 9); high = pick([1, 3, 1000, 10**6])
        size = lambda: [pick([30_000, 25_000]) if R.random() > .01 else 0 for _ in range(r)]
        yield line('index', R.randint(0, 1), pick([[0, 1], [1, 2], [0, 3]]), pick([[2, 4], [1, 3]]), r, c, size(), size(), [pick([1, 1, 1, 0]) for _ in range(r * c)], [NONE if R.random() < .08 else R.randint(0, high) for _ in range(r * c)])

if __name__ == '__main__':
    if sys.argv[1:] == ['answer']:
        for text in sys.stdin: print(answer(text))
        sys.exit()
    count, seed = int(sys.argv[1]) if sys.argv[1:] else 300, int(sys.argv[2]) if sys.argv[2:] else 1
    jobs = [*made_up(count, seed), *many(count, seed)]
    done = subprocess.run([here.parent / 'build' / 'completions' / 'run'], input='\n'.join(jobs) + '\n', text=True, capture_output=True)
    theirs = done.stdout.splitlines()
    if done.returncode or len(theirs) != len(jobs): sys.exit(f'the runner stopped after {len(theirs)} jobs: {done.stderr}')
    seen, wrong = collections.Counter(), 0
    for job, a in zip(jobs, theirs):
        name = job.split()[0]; b = answer(job); kind = a.split()[0] if a[:1].isalpha() else 'numbers'
        seen[name, kind] += 1
        if a != b:
            wrong += 1
            if wrong <= 5: print(f'DIFFERENT {job[:300]}\n  proved {a[:300]}\n  second {b[:300]}')
    for (name, kind), n in sorted(seen.items()): print(f'{name:12}{kind:10}{n:7}')
    print(f'{len(jobs)} jobs, {wrong} different'); sys.exit(wrong > 0)
