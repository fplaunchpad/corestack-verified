"""against_reference.py SEED COUNT [KIND]: made-up questions, answered by the proved program and by two programs of other authors.

`whole` asks reference/image_places_month, which has the question from the longitude and the latitude to the figures. Its author had read the rule and the form of a line, and none
of the proofs. It has as many questions as the four other kinds together.

The other kinds ask, behind a hand-over in Python, the month of reference/image_chains_2, whose author had the words of rule_10.md alone. They have COUNT questions each, made for the ends of
the ranges and for named slips in the value of a scene. The place, the block and the cells in front of it are here, in fractions, by the author of the proof, so of these they find slips and no wrong
reading. The scenes, the weather, the trees, the windows and the scale are those of the second author's questions. The position, the grid, the block and the numbers of the cells that do
not count are made here. Such a question has no `right`, no `up` and no `side`, so a fault in these is not asked.
Needs build.sh first. PLACES is another folder with the program, and REFERENCE another one with made_up.py, for a planted mistake."""
import collections, importlib.util, math, os, pathlib, random, sys, tempfile
from fractions import Fraction as F
here = pathlib.Path(__file__).resolve().parent; root = here.parents[2]
PROGRAMS = os.environ.get('PLACES', str(root / 'native/build/image_places_month_et')); sys.path[:0] = [str(here), os.environ.get('REFERENCE', str(root / 'reference/image_chains_2'))]
import made_up
sys.path.append(str(root / 'reference/image_places_month')); spec = importlib.util.spec_from_file_location('whole_made_up', root / 'reference/image_places_month/made_up.py'); whole = importlib.util.module_from_spec(spec); spec.loader.exec_module(whole)
from image_chains_2 import answer
from examples import answers, text, tree
G = 10 ** 9; KINDS = 'whole', 'trees', 'refused trees', 'ends of trees', 'places'; NAMES = 'Window . Size Scene Time Position Block Weather Cells Tree Scale'.split()

def windows(w):
    end = ('cut', 'whole', 'fit').index(w['end']) if w['way'] == 'steps' else 0
    return {'one': lambda: [0, w['from'], w['to'], 0, 0, 0], 'months': lambda: [1, w['y'], w['m'], w['n'], 0, 0], 'year': lambda: [2, w['y'], 0, 0, 0, 0], 'steps': lambda: [3, w['A'], w['B'], w['S'], w['L'], end]}[w['way']]()
def position(r):
    """Longitude and latitude in billionths of a degree: mostly any, sometimes a round one or on the line between the ranges."""
    x, y = r.choice(((r.randint(-180 * G, 180 * G), r.randint(-60 * G, 60 * G)), (r.randint(-1440, 1440) * G // 8, r.randint(-480, 480) * G // 8), (r.randint(68, 98) * G + r.randint(0, G), r.randint(8, 36) * G + r.randint(0, G))))
    return (r.choice((180 * G, -180 * G, 180 * G + 1, -180 * G - 1)), y) if r.random() < .03 else (x, r.choice((60 * G, -60 * G, 60 * G + 1, -60 * G - 1))) if r.random() < .03 else (x, y)
def joined(q, r, wild):
    """The numbers of a question that has the scenes, the trees and the corners of [q] at a position by chance, the question of the second author for it, and what is refused here."""
    q = dict(q); degree = q['side'] == 4; n = 4 if degree else 1; per = 1 if degree else 4; x, y = position(r); c = per * (F(x, G) + 180) - F(1, 2); l = per * (90 - F(y, G)) - F(1, 2); k, t = math.floor(c), math.floor(l); right, down = c - k, l - t
    cells = {0: (k, t + 1, (1 - right) * down), 1: (k + 1, t + 1, right * down), 2: (k, t, (1 - right) * (1 - down)), 3: (k + 1, t, right * (1 - down))}    # lower left, lower right, upper left, upper right
    used = [(n * i, n * j) for i, j, w in cells.values() if w]; a, b = min(i for i, _ in used), min(j for _, j in used); width, height = max(i for i, _ in used) + n - a, max(j for _, j in used) + n - b
    west, north = r.choice((0, 0, 1, 2)), r.choice((0, 0, 1)); block = [max(0, a - west), max(0, b - north), width + west + r.choice((0, 0, 1)), height + north + r.choice((0, 0, 1))]; block[2] = min(block[2], max(1, 1440 - block[0])); block[3] = min(block[3], max(1, 600 - block[1]))
    if r.random() < wild: i = r.randrange(4); block[i] += r.choice((1, -1, 1, -1, 500, -500))
    size = max(0, block[2]) * max(0, block[3])
    if size > 5000: block[2:] = [2, 2]; size = 4
    inside = lambda i, j: block[0] <= i < block[0] + block[2] and block[1] <= j < block[1] + block[3]; at = lambda i, j: (j - block[1]) * block[2] + i - block[0]; refused = []
    if abs(x) > 180 * G or abs(y) > 60 * G: refused.append('Position')
    elif not all(inside(i + d, j + e) for i, j in used for d in range(n) for e in range(n)): refused.append('Cells')
    if not (1 <= block[2] <= 400 and 1 <= block[3] <= 400 and block[0] >= 0 and block[1] >= 0 and block[0] + block[2] <= 1440 and block[1] + block[3] <= 600): refused.append('Block')
    weather, lines, counts = [], [], {at(i + d, j + e) for i, j in used for d in range(n) for e in range(n) if inside(i + d, j + e)}; other = [m for m in range(size) if m not in counts]
    spoilt = bool(other and q['weather']) and r.random() < wild / 2    # the last number of a cell that does not count is out of its range
    for time, quantities in q['weather']:
        lists, theirs = [], []
        for k, corners in enumerate(quantities):
            flat = [r.choice((None, 0, r.randint(-9 * G, 9 * G))) for _ in range(size)]; mine = [[None] * (n * n) for _ in range(4)]
            for s, (i, j, w) in cells.items():
                for m in range(n * n):
                    if inside(n * i + m % n, n * j + m // n):
                        if w: flat[at(n * i + m % n, n * j + m // n)] = corners[s][m]
                        mine[s][m] = flat[at(n * i + m % n, n * j + m // n)]
                    elif w: mine[s][m] = None
            if spoilt and k == 16 and time == q['weather'][-1][0]: flat[other[-1]] = 10 ** 18 + 1; refused += ['Weather']
            lists += flat; theirs.append(mine)
        lines += [time, *lists]; weather.append([time, theirs])
    line = [*windows(q['windows']), x, y, *block, int(degree), ('none', 'leave').index(q['short']), q['a'], q['b'], len(q['scenes']), *(v for s in q['scenes'] for v in (s[0], *s[1])), len(weather), *lines, len(q['trees']), *(v for t in q['trees'] for v in tree(t if isinstance(t, str) else [m[0] if len(m) == 1 else tuple(m) for m in t]))]
    q |= dict(weather=weather, place=[int(right * G), int((1 - down) * G)]); return line, q, refused
def usual(q, r):
    """The question with the side 1 or 4, or none when its corners have other lists than [side] says. With another side only the first number of each corner is taken."""
    s = q['side']
    if not 1 <= s <= 4 or any(len(c) != s * s for _, l in q['weather'] for k in l for c in k): return None
    if s in (1, 4): return q
    if r.random() < .5: return q | dict(side=1, weather=[[t, [[c[:1] for c in k] for k in l]] for t, l in q['weather']])
    return q | dict(side=4, weather=[[t, [[[c[m % len(c)] if m % 3 else None for m in range(16)] for c in k] for k in l]] for t, l in q['weather']])
def main():
    seed, count = map(int, sys.argv[1:3]); done, wrong, asks, left = collections.Counter(), 0, 0, 0
    for kind in sys.argv[3:] or KINDS:
        if kind == 'whole':
            lines = [l for l, _ in whole.questions(seed, 4 * count)]; asks += len(lines)
            with tempfile.TemporaryDirectory(prefix='places-') as t: got = answers(PROGRAMS, [l.split() for l in lines], pathlib.Path(t))
            for l, g in zip(lines, got, strict=True):
                want = whole.s.answer(l); done['whole: ' + ('refused' if ' ' not in want and want != '0' else 'answered')] += 1
                if g != want:
                    wrong += 1
                    if wrong < 6: print(kind, '\n  asked ', l[:300], '\n  second', want[:200], '\n  proved', g[:200])
            continue
        r = random.Random(f'{seed} {kind}'); some = []
        for q, _, _ in made_up.made(seed, count, 'trees' if kind == 'places' else kind):
            if (u := usual(q, r)) is None: left += 1; continue
            line, theirs, refused = joined(u, r, .4 if kind == 'places' else .02); told = answer(theirs)
            names = refused + ([told['refused']] if 'refused' in told else [])
            some.append((theirs, line, [11 + NAMES.index(min(names, key=NAMES.index))] if names else [0, *(v for w in told['windows'] for v in w)]))
            done[f'{kind}: ' + (min(names, key=NAMES.index) if names else 'figures' if any(w[1] == 0 for w in told['windows']) else 'no figure')] += 1
        asks += len(some)
        with tempfile.TemporaryDirectory(prefix='places-') as t: got = answers(PROGRAMS, [x[1] for x in some], pathlib.Path(t))
        for (q, line, want), g in zip(some, got, strict=True):
            if g != text(want):
                wrong += 1
                if wrong < 6: print(kind, '\n  asked ', text(line)[:300], '\n  second', text(want)[:200], '\n  proved', g[:200])
    for k, n in sorted(done.items()): print(f'{n:7}  {k}')
    if left: print(f'{left} with a fault in the side are left out')
    print(wrong, 'of', asks, 'questions differ'); sys.exit(bool(wrong or not asks))
if __name__ == '__main__': main()
