"""Random cases for the twelve uses, against the rules of the catalogue entries written again in
exact arithmetic. No code of CoRE Stack is read or run. Needs `build.sh` first.
Usage: compare.py [cases for each use]"""
import datetime, pathlib, random, subprocess, sys
from collections import Counter
from fractions import Fraction
from math import floor
run = pathlib.Path(__file__).resolve().parents[2]/'build/library/run_uses'
count = int(sys.argv[1]) if len(sys.argv) > 1 else 5000
r = random.Random(1)
arr = lambda a: f'{len(a)} ' + ' '.join(map(str, a))
nearest = lambda x: floor(x + Fraction(1, 2))

def rain_deviation():
    size = r.choice([3, 1000, 10**12]); rain = lambda: -1 if r.random() < .03 else r.randint(0, size)
    weeks = [rain() for _ in range(4)]; past = [rain() for _ in range(r.randint(0, 9))]
    if min(weeks) < 0 or not past or min(past) < 0: want = None
    else:
        usual = nearest(Fraction(sum(past), len(past)))
        want = nearest(Fraction(100 * sum(weeks), usual)) - 100 if usual else None
    return f'53 {arr(weeks)} {arr(past)}', str(-10**6 if want is None else want)

def merged_land_cover():
    built, water, bare, plants = [r.choice([0, 0, -1, *c]) for c in ([1], [2, 3, 4], [7], [5, 5, 6])]
    crops = r.choice([-1, 0, 8, 8, 9, 10, 11]); usual = r.choice([-1, 0, 5, 5, 8])
    if built == -1: kind = -1
    else:
        kind = next((k for k in (built, water, bare, plants) if k > 0), 0)
        if kind == 5 and crops >= 0: kind = crops
        if kind == 8 and usual == 5: kind = 12
        if kind == 5: kind = 0
    return f'94 {arr([built, water, bare, plants])} {crops} {usual}', str(kind)

def period(groups, years):
    """The group with the most years, the smallest for a tie, None without any."""
    votes = Counter(groups[y] for y in years if y in groups)
    return min(votes, key=lambda g: (-votes[g], g)) if votes else None
common = {1: 'a built', 2: 'b water', 3: 'b water', 4: 'b water', 6: 'c forest', 13: 'c forest'}
def six():
    low, high = r.choice([(0, 13), (6, 13), (8, 11), (-3, 15)]); return [r.randint(low, high) for _ in range(6)]
def forest_gain():
    groups = common | {k: 'd crops' for k in (8, 9, 10, 11)} | {7: 'e bare', 12: 'f shrub'}; y = six()
    code = {'c forest': 1, 'a built': 2, 'd crops': 3, 'e bare': 4, 'f shrub': 5}
    want = code.get(period(groups, y[:3]), 0) if period(groups, y[3:]) == 'c forest' else 0
    return f'111 {arr(y)}', str(want)
def crop_intensity_change():
    groups = common | {7: 'd bare', 8: 'e1', 9: 'e1', 10: 'e2', 11: 'e3', 12: 'f shrub'}; y = six()
    names = 'e2>e1 e3>e1 e3>e2 e1>e2 e1>e3 e2>e3 e1>e1 e2>e2 e3>e3'.split()
    pair = f'{period(groups, y[:3])}>{period(groups, y[3:])}'
    return f'112 {arr(y)}', str(names.index(pair) + 1 if pair in names else 0)

def forest_loss_and_gain():
    a, b = (r.choice([0, 1, 0, 1, 2, -1, 255]) for _ in 'ab')
    return f'185 {a} {b}', str(1 if (a, b) == (1, 0) else -1 if (a, b) == (0, 1) else 0)
def yearly_forest_loss():
    pixels = [r.choice([0, 1, 1, 2, -1, 255]) for _ in range(r.choice([0, 1, 5, 300]))]
    start = r.randint(2000, 2010); years = r.choice([-1, 0, 1, 2, 3, 5, 7, 16])
    want = nearest(100 * Fraction(pixels.count(1) * 30 * 30, 10_000) / years) if years > 0 else -1
    return f'195 {arr(pixels)} {start} {start + years}', str(want)

def fire_figures():
    n = r.choice([0, 1, 2, 5, 20]); power = [r.choice([None, 0, r.randint(0, 50_000), r.randint(0, 9)]) for _ in range(n)]
    part = [r.choice([1000, 1000, r.randint(1, 999)]) for _ in range(n)]; years = r.choice([1, 5, 21])
    fires = [r.choice([None, 0, 0, 1, r.randint(0, 9)]) for _ in range(n)]
    seen = [(p, Fraction(w, 1000)) for p, w in zip(power, part) if p is not None]
    mean = sum(p * w for p, w in seen) / sum(w for _, w in seen) if seen else 0
    days = sum(f * Fraction(w, 1000) for f, w in zip(fires, part) if f is not None)
    code = lambda a: arr([-1 if x is None else x for x in a])
    times = lambda a: code([None if x is None else x * w for x, w in zip(a, part)])
    return (f'205 {times(power)} {code([None if p is None else w for p, w in zip(power, part)])} {code(power)} {times(fires)} {years}',
            f'{nearest(Fraction(100 * mean))} {max((p for p, _ in seen), default=0)} {nearest(100 * days / years) if days >= 1 else 0}')

def tree_mask():
    y = [r.choice([-1, 6, 13, 6, 0, 5, 8, 12, 14]) for _ in range(3)]
    trees = sum(k in (6, 13) for k in y); others = sum(k not in (6, 13, -1) for k in y)
    return '206 ' + ' '.join(map(str, y)), str(1 if trees > others else -1)

def suitability_class():
    usual, project = r.random() < .7, r.random() < .4; kind = r.choice([-1, *range(14), 255])
    score = max(-1, r.choice([500, 1500, 2500, 3000, 3500, 4500, -1, r.randint(0, 6000)]) + r.choice([0, 0, 1, -1]))
    x = Fraction(score, 1000)
    allowed = (kind == 5 or kind >= 7) if usual else kind >= 5
    if not allowed or score < 0: want = -1
    elif not usual: want = int(x > Fraction(1, 2))
    elif project: want = int(x < 3)
    else: want = 1 + sum(x >= c - Fraction(1, 2) for c in (2, 3, 4, 5))
    return f'221 {int(usual)} {int(project)} {score} {kind}', str(want)

july = {y: int(datetime.datetime(y, 7, 1, tzinfo=datetime.timezone.utc).timestamp()) for y in range(1970, 2100)}
def prediction_year():
    y = r.randint(1971, 2096); start = july[y] + r.choice([0, 1, -1, r.randint(-2 * 10**7, 3 * 10**7)])
    end = r.choice([start - r.randint(0, 2), 2 * july[y + 1] - start + r.randint(-1, 1), start + r.randint(1, 9 * 10**7)])
    best, most = -1, 0
    for k in range(1970, 2099):
        inside = min(end, july[k + 1]) - max(start, july[k])
        if inside > most: best, most = k, inside
    return f'251 {start} {end}', str(best if end > start else -1)

def dry_spell_figures():
    a = [None if r.random() < r.choice([0, .2, 1]) else r.randint(0, r.choice([2, 4, 20])) for _ in range(r.choice([0, 1, 2, 3, 7, 20]))]
    known = [x for x in a if x is not None]
    return (f'270 {arr([-1 if x is None else x for x in a])}',
            f'{nearest(Fraction(10_000 * sum(known), len(a))) if a else 0} {max(known, default=-1)} '
            f'{"true" if known and sum(known) >= 2 * len(known) else "false"}')
def drought_weeks():
    label = ''.join(r.choice('0123' if r.random() < .9 else '456- ') for _ in range(r.choice([0, 1, 25, 30])))
    return f'291 {arr([ord(c) for c in label])}', ' '.join(str(label.count(k)) for k in '0123')

uses = [rain_deviation, merged_land_cover, forest_gain, crop_intensity_change, forest_loss_and_gain, yearly_forest_loss,
        fire_figures, tree_mask, suitability_class, prediction_year, dry_spell_figures, drought_weeks]
cases = [(f.__name__, *f()) for f in uses for _ in range(count)]
got = subprocess.run([run], input='\n'.join(c for _, c, _ in cases) + '\n', capture_output=True, text=True, check=True).stdout.split('\n')[:-1]
assert len(got) == len(cases), (len(got), len(cases))
bad = 0
for f in uses:
    mine = [(c, want, g) for (name, c, want), g in zip(cases, got) if name == f.__name__]
    wrong = [m for m in mine if m[1] != m[2]]; bad += len(wrong)
    print(f'{f.__name__:22} {len(mine) - len(wrong)} of {len(mine)} agree, {len({g for *_, g in mine})} different answers')
    for w in wrong[:3]: print('  DIFFERS', *w, sep='\n    ')
sys.exit(bad > 0)
