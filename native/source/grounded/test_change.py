"""Compares change that works out the ground areas with the program that is given them. Needs build_change.sh first, and what
native/source/change/test.py needs. Usage: test_change.py [MADE-UP INPUTS] [chintamani|made-up]

1. Chintamani, 114 watersheds: all figures of run_change and given_change, whose areas are those of shared_files.ml, with doubles.
2. The made-up input of native/source/change/test.py, moved to pixels of 0.1 to 110 m from pole to pole. The figures come from its
   second program, with the area of each row from the 60 digits of native/ground/test.py. No area goes into the input.
3. The files that this test writes.
4. Rows at and past a pole, and pixels that are too wide, too large or too small."""
import csv, importlib.util, pathlib, random, subprocess, sys, time; sys.dont_write_bytecode = True
from fractions import Fraction as F
here = pathlib.Path(__file__).resolve().parent; native = here.parents[1]; source = native/'source'; built = native/'build/source_grounded/change'
sys.path.insert(0, str(source)); import shared_made_up as up
spec = importlib.util.spec_from_file_location('ground_test', native/'ground/test.py'); ground = importlib.util.module_from_spec(spec); spec.loader.exec_module(ground)
bad = 0
def report(text, wrong, of): global bad; bad += bool(wrong) or not of; print(f'{text}: {wrong} of {of} differ', flush=True)

# {1 Exact areas}
def exact(g, r):
    """Square centimetres of a pixel of row [r], or None when it has no area."""
    t, b = g.y-r*g.dy, g.y-(r+1)*g.dy
    if b < -90 or t > 90 or g.dx > 1: return None
    a = ground.nearest(ground.exact(t, b, g.dx)); return a if 1 <= a <= 2*10**9 else None
class Rows(list): pass
plain_rows = up.Grid.rows
def rows(g, region): r = Rows(plain_rows(g, region)); r.grid = g; return r
up.Grid.rows = rows
class Exact:
    """In the place of [Ground] of the test: no area goes into the input, and those for the second program are exact."""
    lacking = []
    def __init__(s, rng, rows): s.g, s.n, s.first, s.known = rows.grid, len(rows), (rows[0] if rows else 0), {}
    def at(s, r):
        if r not in s.known: s.known[r] = exact(s.g, r)
        return s.known[r]
    def __getitem__(s, r): return s.at(r) or 1
    def words(s):
        s.known = {}; Exact.lacking.append(s.n <= 1000 and any(s.at(r) is None for r in range(s.first, s.first+s.n))); return '0 0'
class Lines(list):
    """The input. With each line goes whether a row has no area."""
    def append(s, line): s.lack = getattr(s, 'lack', [])+[Exact.lacking]; Exact.lacking = []; list.append(s, line)
class Answer(str):
    def __ne__(s, got):
        lack = any(s.lines.lack[s.at]); Answer.seen[lack] += 1
        # An input that lacks an area may have another fault too, and the contract does not say which reason comes first.
        return got not in ('refused ground', str(s) if s.startswith('refused') else '') if lack else str(got) != str(s)
class Answers(list):
    def __init__(s, lines): s.lines = lines
    def append(s, text): a = Answer(text); a.lines, a.at = s.lines, len(s); list.append(s, a)

SMALL = 1024     # the made-up grids are this much smaller, and lie anywhere
def grid(rng, *a):
    g = up_grid(rng, *a); g.dx /= SMALL; g.dy /= SMALL
    g.x = g.x/SMALL+F(rng.randint(-150*64, 150*64), 64); g.y = g.y/SMALL+(F(rng.choice([90, -90])) if rng.random() < .1 else F(rng.randint(-85*64, 85*64), 64)); return g
up_grid = up.grid

def program():
    """native/source/change/test.py on this layer, without the kinds of fault that are of given areas and without the sphere."""
    path = source/'change/test.py'; text = path.read_text(); text = text[:text.index("\nif what == 'made'")]
    def swap(a, b, n=1): nonlocal text; assert text.count(a) == n, (a, text.count(a)); text = text.replace(a, b)
    swap('Ground(rng, ', 'Exact(rng, '); swap('lines, want, seen = [], [], ', 'lines = Lines(); want = Answers(lines); seen = ')
    swap('for fault in range(27)', 'for fault in (f for f in range(27) if f not in (15, 16, 25))')
    swap("('ellipsoid', 'sphere')", "('ellipsoid',)"); swap('on two earths', 'on the ellipsoid'); swap("go('sphere', ys)", "go('ellipsoid', ys)")
    old = sys.argv, sys.path[:]; sys.argv = ['test.py', 'none', str(built/'run_change')]; space = dict(__file__=str(path), __name__='change')
    try:
        # Names of this file take the place of those that the test imports.
        head, tail = text.split('from shared_made_up import *', 1); exec(compile(head+'from shared_made_up import *', str(path), 'exec'), space)
        space.update(grid=grid, Exact=Exact, Lines=Lines, Answers=Answers, F=F); exec(compile('\n'*head.count('\n')+tail, str(path), 'exec'), space)
    finally: sys.argv, sys.path[:] = old
    space['report'] = report; return space

def made(count, seed):
    Answer.seen = [0, 0]; t = time.time(); s = program(); s['made'](count, seed)
    print(f'  {Answer.seen[1]} of {sum(Answer.seen)} lack an area; {time.time()-t:.0f} s'); report('  kinds of input that do not occur', int(not Answer.seen[1]), 1)
    s['through_files'](seed); return s

# {1 Rows at a pole and pixels of all sizes}
def edges(change):
    near = F(1, 1024); lines, want = [], []
    def is_(name, y, box, lacks=False, dx=near, dy=near):
        g = up.Grid(F(10), F(y), dx, dy, 6, 5); w, n, e, s = box; region = [[[(g.x+a*dx, g.y-b*dy) for a, b in ((w, n), (e, n), (e, s), (w, s))]]]
        files = [up.File(2017+i, g, [6+(7*i+j) % 5 for j in range(30)]) for i in range(6)]
        lines.append(' '.join([up.region_words(region), *(f.words() for f in files), '0 0']))
        want.append((name, 'refused ground' if lacks else ' '.join(f'{t},'+','.join(map(str, a)) for t, a in enumerate(change['figures'](region, files, Exact(None, g.rows(region)))))))
    q = F(1, 4); all_ = 0, 0, 6, 5; tiny = F(1, 2**20); wide = F(1, 256); big = F(17, 4096)
    is_('the row at the north pole', 90, (q, q, 5, 3)); is_('an outline past the north pole', 90, (q, -1, 5, 3), True); is_('up to the north pole', 90, all_)
    is_('the row at the south pole', 5*near-90, all_); is_('a row past the south pole', 4*near-90, all_, True); is_('maps past the south pole, and an outline that is not', 4*near-90, (0, 0, 6, 4))
    is_('pixels of a degree', 10, all_, dx=F(1), dy=tiny); is_('pixels wider than a degree', 10, all_, True, 1+near, tiny)
    is_('pixels of almost 0.2 km2', 10, all_, dx=wide, dy=wide); is_('pixels of more than 0.2 km2', 10, all_, True, big, big)
    is_('pixels of a square centimetre', 10, all_, dx=F(1, 2**23), dy=F(1, 2**23)); is_('pixels of less than half a square centimetre', 10, all_, True, F(1, 2**24), F(1, 2**24))
    r = subprocess.run([built/'run_change', 'cases'], input='\n'.join(lines)+'\n', capture_output=True, text=True); got = r.stdout.split('\n')[:-1]
    wrong = [(n, g, w) for (n, w), g in zip(want, got) if g != w]; report('edges', len(wrong)+abs(len(got)-len(want)), len(want)); print(r.stderr[:300], end='')
    for w in wrong: print(*(str(x)[:200] for x in w), sep='\n      ')

# {1 Chintamani}
def chintamani():
    india = native/'build/india'; out = built/'data'; out.mkdir(exist_ok=True)
    for years in ('2017,2018,2019,2022,2023,2024', '2017,2018,2019,2023,2024,2025'):
        files = {k: out/f'{k}-{years}.csv' for k in ('run', 'given')}; t = time.time()
        ps = [subprocess.Popen(list(map(str, (built/f'{k}_change', 'ellipsoid', india, india/'watersheds.json', india/'layer.zip', years, f)))) for k, f in files.items()]
        if any([p.wait() for p in ps]): raise SystemExit('a runner stopped')
        a, b = (list(csv.reader(open(f))) for f in files.values()); wrong = sum(x != y for r, s in zip(a, b, strict=True) for x, y in zip(r, s, strict=True))
        report(f'Chintamani, {years}, {len({r[0] for r in b})-1} watersheds, {time.time()-t:.0f} s', wrong+(len(b) != 685), sum(map(len, b[1:])))

if __name__ == '__main__':
    words = sys.argv[1:]; n = next((int(a) for a in words if a.isdigit()), 1000)
    if 'chintamani' not in words: edges(made(n, 1))
    if 'made-up' not in words: chintamani()
    print('all as expected' if not bad else f'{bad} WRONG'); sys.exit(int(bad > 0))
