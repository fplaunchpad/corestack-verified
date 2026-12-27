"""Compares change, terrain and relief that work out the ground areas with the programs that are given them. Needs
build_change.sh and build_relief.sh first, and what native/source/{change,terrain,relief}/test.py need, `relief/test.py real` too.
Usage: test_land.py [MADE-UP INPUTS] [change] [terrain] [relief] [chintamani|made-up]

1. The made-up input of the three tests, moved to pixels of 0.1 to 330 m from pole to pole. The figures come from their second
   programs, with the area of each row from the 60 digits of native/ground/test.py. No area goes into the input.
2. The three tests on files that they write themselves.
3. Rows at and past a pole, and pixels that are too wide, too large or too small, on either grid.
4. Chintamani, 114 watersheds: all figures of run_X and given_X. The areas of given_X are those of shared_files.ml, with doubles."""
import csv, importlib.util, pathlib, random, signal, subprocess, sys, time; sys.dont_write_bytecode = True
from fractions import Fraction as F
here = pathlib.Path(__file__).resolve().parent; native = here.parents[1]; source = native/'source'; built = lambda name: native/'build/source_grounded'/('change' if name == 'change' else 'relief')
sys.path.insert(0, str(source)); import shared_made_up as up
spec = importlib.util.spec_from_file_location('ground_test', native/'ground/test.py'); ground = importlib.util.module_from_spec(spec); spec.loader.exec_module(ground)
# A check that is cut off ends with an exception, so that the programs it runs are stopped too.
for s in (signal.SIGTERM, signal.SIGALRM, signal.SIGHUP): signal.signal(s, lambda *_: sys.exit('cut off'))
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
    """In the place of [Ground] of the tests: no area goes into the input, and those for the second program are exact."""
    lacking = []
    def __init__(s, rng, rows): s.g, s.n, s.first, s.known = rows.grid, len(rows), (rows[0] if rows else 0), {}
    def at(s, r):
        if r not in s.known: s.known[r] = exact(s.g, r)
        return s.known[r]
    def __getitem__(s, r): return s.at(r) or 1
    def words(s):
        s.known = {}; Exact.lacking.append(s.n <= 1000 and any(s.at(r) is None for r in range(s.first, s.first+s.n))); return '0 0'
class Lines(list):
    """The input. With each line goes which of the two grids has a row without an area."""
    def append(s, line): s.lack = getattr(s, 'lack', [])+[Exact.lacking]; Exact.lacking = []; list.append(s, line)
class Answer(str):
    def __ne__(s, got):
        lack = s.lines.lack[s.at]; names = [n for n, l in zip(('refused ground', 'refused own ground'), lack) if l]
        Answer.seen[bool(names)] += 1
        # An input can have two faults, and the contract does not say which reason comes first. Any that holds will do: a missing area,
        # and in relief a pixel of size 0, which the slopes do not have, and an outline that is too wide for the land cover too.
        if Answer.also.get(str(s)) == got: Answer.other += 1; return False
        return got not in names+([str(s)] if s.startswith('refused') else []) if names else str(got) != str(s)
class Answers(list):
    def __init__(s, lines): s.lines = lines
    def append(s, text): a = Answer(text); a.lines, a.at = s.lines, len(s); list.append(s, a)

SMALL = 1024     # the made-up grids are this much smaller, and lie anywhere
def grid(rng, *a):
    g = up_grid(rng, *a); g.dx /= SMALL; g.dy /= SMALL
    g.x = g.x/SMALL+F(rng.randint(-150*64, 150*64), 64); g.y = g.y/SMALL+(F(rng.choice([90, -90])) if rng.random() < .1 else F(rng.randint(-85*64, 85*64), 64)); return g
up_grid = up.grid

def program(name):
    """native/source/NAME/test.py on this layer, without the kinds of fault that are of given areas."""
    path = source/name/'test.py'; text = path.read_text(); text = text[:text.index("\nif what == 'made'")]
    def swap(a, b, n=1): nonlocal text; assert text.count(a) == n, (name, a, text.count(a)); text = text.replace(a, b)
    swap('Ground(rng, ', 'Exact(rng, ', text.count('Ground(rng, ')); names, empty = ('lines, want, seen', '[], [], ') if name == 'change' else ('lines, want', '[], []'); swap(f'{names} = {empty}', 'lines = Lines(); want = Answers(lines)'+('; seen = ' if name == 'change' else ''))
    if name == 'change':
        swap('for fault in range(27)', 'for fault in (f for f in range(27) if f not in (15, 16, 25))')
        swap("('ellipsoid', 'sphere')", "('ellipsoid',)"); swap("on two earths", "on the ellipsoid"); swap("go('sphere', ys)", "go('ellipsoid', ys)")
    if name == 'terrain': swap('for fault in range(26)', 'for fault in (f for f in range(26) if f not in (16, 17, 18, 19, 23, 25))')
    if name == 'relief': swap('for fault in range(27)', 'for fault in (f for f in range(27) if f not in (16, 17, 23, 24, 25))')
    old = sys.argv, sys.path[:]; sys.argv = ['test.py', 'none', str(built(name)/f'run_{name}')]
    space = dict(__file__=str(path), __name__=name); sys.modules.pop('second', None)      # each has a second program of this name
    try:
        # Names of this file take the place of those that the test imports.
        head, tail = text.split('from shared_made_up import *', 1); exec(compile(head+'from shared_made_up import *', str(path), 'exec'), space)
        space.update(grid=grid, Exact=Exact, Lines=Lines, Answers=Answers, F=F); exec(compile('\n'*head.count('\n')+tail, str(path), 'exec'), space)
    finally: sys.argv, sys.path[:] = old
    space['report'] = report; return space

def made(names, count, seed):
    out = {}
    for name in names:
        Answer.seen = [0, 0]; Answer.other = 0; Answer.also = {'refused slope grid': 'refused numbers', 'refused own too wide': 'refused too wide'} if name == 'relief' else {}; t = time.time(); print(f'{name}:'); s = out[name] = program(name); s['made'](count if name != 'relief' else count//2, seed)
        print(f'  {Answer.seen[1]} of {sum(Answer.seen)} lack an area; {Answer.other} have the other of two reasons; {time.time()-t:.0f} s'); report('  kinds of input that do not occur', int(not Answer.seen[1]), 1)
        s['through_files'](seed)
    return out

# {1 Rows at a pole and pixels of all sizes}
def edges(names, programs):
    def box(g, w, n, e, s): return [[[(g.x+a*g.dx, g.y-b*g.dy) for a, b in ((w, n), (e, n), (e, s), (w, s))]]]
    G = lambda y, dx=F(1, 1024), dy=F(1, 1024), across=6, down=5: up.Grid(F(10), F(y), dx, dy, across, down)
    q = F(1, 4); near = F(1, 1024); change, terrain = (programs.get(k) or program(k) for k in ('change', 'terrain')); lines = {'change': [], 'terrain': []}; want = {'change': [], 'terrain': []}; text = []
    def both(name, g, region, answer, own=None, number=False):
        files = [up.File(2017+i, g, [6+(7*i+j) % 5 for j in range(g.across*g.down)]) for i in range(6)]; cover = Exact(None, g.rows(region))
        own = own or g; form = up.File(0, own, [5+j % 2 for j in range(own.across*own.down)]); mine = Exact(None, own.rows(region)); o = dict(tie=0, own_side=False, empty=True, least=0, number=number)
        if not number and own is g:
            lines['change'].append(' '.join([up.region_words(region), *(f.words() for f in files), '0 0']))
            want['change'].append((name, 'refused '+answer if answer else ' '.join(f'{t},'+','.join(map(str, a)) for t, a in enumerate(change['figures'](region, files, cover)))))
        lines['terrain'].append(' '.join(['0 0 1 0', str(int(number)), up.region_words(region), *(f.words() for f in files[:3]), '0', form.words(), '0 0 0 0']))
        want['terrain'].append((name, 'refused '+answer if answer else terrain['labels'](region, files[:3], own, form.at, cover, mine, **o)[0]))
    g = G(90); both('the row at the north pole', g, box(g, q, q, 5, 3), None); both('an outline past the north pole', g, box(g, q, -1, 5, 3), 'ground')
    both('an outline up to the north pole', g, box(g, 0, 0, 6, 5), None)
    g = G(F(-90)+5*near); both('the row at the south pole', g, box(g, 0, 0, 6, 5), None)
    g = G(F(-90)+4*near); both('a row past the south pole', g, box(g, 0, 0, 6, 5), 'ground'); both('maps past the south pole and an outline that is not', g, box(g, 0, 0, 6, 4), None)
    g = G(10, F(1), F(1, 2**20)); both('pixels of a degree', g, box(g, 0, 0, 6, 5), None)
    g = G(10, 1+F(1, 1024), F(1, 2**20)); both('pixels wider than a degree', g, box(g, 0, 0, 6, 5), 'ground')
    g = G(10, F(1, 256), F(1, 256)); both('pixels of almost 0.2 km2', g, box(g, 0, 0, 6, 5), None)
    g = G(10, F(17, 4096), F(17, 4096)); both('pixels of more than 0.2 km2', g, box(g, 0, 0, 6, 5), 'ground')
    g = G(10, F(1, 2**23), F(1, 2**23)); both('pixels of a square centimetre', g, box(g, 0, 0, 6, 5), None)
    g = G(10, F(1, 2**24), F(1, 2**24)); both('pixels of less than half a square centimetre', g, box(g, 0, 0, 6, 5), 'ground')
    g = G(10); wide = G(10, F(17, 4096), F(17, 4096)); both('landforms with too large pixels', g, box(g, 0, 0, 6, 5), 'own ground', wide); both('the same, counted by number', g, box(g, 0, 0, 6, 5), 'own ground', wide, True)
    both('land cover with too large pixels', wide, box(wide, 0, 0, 6, 5), 'ground', g); big = G(10, F(1, 256), F(1, 256))
    both('landforms of other pixels', g, box(g, 0, 0, 6, 5), None, G(10+near, near*2, near*3)); both('more than 40,000 km2', big, box(big, 0, 0, 500, 500), 'large')
    for name in (n for n in lines if n in names):
        if name == 'change': keep = [i for i, w in enumerate(want[name]) if w[1] != 'refused large']; lines[name] = [lines[name][i] for i in keep]; want[name] = [want[name][i] for i in keep]
        r = subprocess.run([built(name)/f'run_{name}', 'cases', *([terrain['centres'], '8'] if name == 'terrain' else [])], input='\n'.join(lines[name])+'\n', capture_output=True, text=True); got = r.stdout.split('\n')[:-1]
        wrong = [(n, g, w) for (n, w), g in zip(want[name], got) if g != w]; report(f'edges of {name}', len(wrong)+abs(len(got)-len(want[name])), len(want[name]))
        for w in wrong: print('   ', *(str(x)[:200] for x in w), sep='\n      ')
        if r.stderr: print(r.stderr[:300])

# {1 Chintamani}
def chintamani(names):
    india = native/'build/india'; I = india, india/'watersheds.json', india/'layer.zip'; T = native/'build/terrain-scout/published/landforms.tif'; D = native/'build/source-relief/data'
    C = '2023,2024,2025', native/'build/terrain-vox/zone8.txt', '8', 'lowest', 'both', 'count', '400'
    jobs = [('change', y, ('ellipsoid', *I, y)) for y in ('2017,2018,2019,2022,2023,2024', '2017,2018,2019,2023,2024,2025')]
    for w in ('area', 'number'):
        jobs += [('terrain', w, ('labels', *I, T, *C, w))]+[('relief', f'{way}-{w}', ('labels', *I, T, D/'heights', s, '5,10,62,67', 'zone', 'relief', *C, w)) for way, s in (('heights', '-'), ('levels', D/'levels'))]
    for name, way, words in (j for j in jobs if j[0] in names):
        out = built(name)/'data'; out.mkdir(exist_ok=True); files = {k: out/f'{k}-{name}-{way}.csv' for k in ('run', 'given')}; t = time.time()
        ps = [subprocess.Popen(list(map(str, (built(name)/f'{k}_{name}', *words, f)))) for k, f in files.items()]
        try: stopped = any([p.wait() for p in ps])
        finally: [p.kill() for p in ps]
        if stopped: raise SystemExit('a runner stopped')
        a, b = (list(csv.reader(open(f))) for f in files.values()); cells = lambda r: [w for x in r for w in x.split(';')]
        n = sum(len(cells(r)) for r in b); wrong = sum(x != y for r, s in zip(a, b) for x, y in zip(cells(r), cells(s))); report(f'Chintamani, {name}, {way}, {len({r[0] for r in b})-1} watersheds, {time.time()-t:.0f} s', wrong+abs(len(a)-len(b)), n)

if __name__ == '__main__':
    words = sys.argv[1:]; n = next((int(a) for a in words if a.isdigit()), 1000); names = [k for k in ('change', 'terrain', 'relief') if k in words] or ['change', 'terrain', 'relief']
    if 'chintamani' not in words: edges(names, made(names, n, 1))
    if 'made-up' not in words: chintamani(names)
    print('all as expected' if not bad else f'{bad} WRONG'); sys.exit(int(bad > 0))
