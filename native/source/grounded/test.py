"""Compares the programs that work out the ground areas with those that are given them. Needs build.sh first, and what
native/source/whole/test.py and native/source/season/prepare.py need. Usage: test.py [MADE-UP INPUTS] [chintamani|made-up]

1. Chintamani, 114 watersheds: all figures of run and run_whole, and of run_season and run_joined, and those of run
   against the finished pipeline.
2. Made-up input of native/source/whole/test.py, moved to pixels of 0.2 to 450 m from pole to pole. The figures come from
   its second program, with the area of each row from the 60 digits of native/ground/test.py."""
import importlib.util, json, os, pathlib, subprocess, sys, time; sys.dont_write_bytecode = True
from concurrent.futures import ProcessPoolExecutor
from fractions import Fraction as F
import numpy as np
here = pathlib.Path(__file__).resolve().parent; native = here.parents[1]; built = native/'build/source_grounded'
def load(name, path):
    s = importlib.util.spec_from_file_location(name, path); m = importlib.util.module_from_spec(s); s.loader.exec_module(m); return m
whole = load('whole_test', native/'source/whole/test.py'); ground = load('ground_test', native/'ground/test.py')
india, inputs = native/'build/india', native/'build/inputs'; data = built/'data'

# {1 Chintamani}
def count(a, b):
    """How many numbers and words two answers have, and how many differ."""
    if type(a) != type(b) or isinstance(a, (list, dict)) and len(a) != len(b): return 1, 1
    if isinstance(a, dict): a, b = [(k, a[k]) for k in sorted(a)], [(k, b[k]) for k in sorted(b)]
    if not isinstance(a, (list, tuple)): return 1, int(a != b)
    pairs = [count(x, y) for x, y in zip(a, b)]; return sum(p[0] for p in pairs), sum(p[1] for p in pairs)
def chintamani():
    subprocess.run([sys.executable, native/'source/whole/prepare.py', data], check=True); bad = 0; out = {}
    for name in ('run', 'run_whole', 'run_season', 'run_joined'):
        t = time.time(); env = os.environ | {'SKY': str(native/'build/source_season/sky.bin')}
        r = subprocess.run([built/name, 'figures', india, india/'watersheds.json', india/'layer.zip', whole.YEARS, data/'sources.json',
                            inputs, '2', data/f'{name}.json'], env=env, capture_output=True, text=True)
        assert r.returncode == 0 and not r.stderr, r.stderr[-300:]
        out[name] = json.loads((data/f'{name}.json').read_text()); print(f'{name}: {time.time()-t:.0f} s')
    for a, b in (('run', 'run_whole'), ('run_season', 'run_joined')):
        n, d = count(out[a], out[b]); full = sum('extent' in x and x['ok'] and x['on']['ok'] and x['off']['ok'] for x in out[a].values())
        print(f'{a} against {b}: {n} numbers of {len(out[a])} watersheds, {d} differ; {full} have all figures'); bad += d+(full != 114)
    r = subprocess.run([sys.executable, native/'whole/compare.py', inputs, native/'build/chain.json', data/'run.json'],
                       capture_output=True, text=True); print(r.stdout.strip(), r.stderr.strip()); return bad+(r.returncode != 0)

# {1 Made-up input}
SMALL = 1024     # the made-up places are taken this much closer together
plain_made, plain_wanted = whole.made, whole.wanted
def made(seed):
    case, facts = plain_made(seed); g = np.random.default_rng([seed, 7])
    west, north, dx, dy, w, h, outline, maps, soil, slope, _, _, *rest = facts
    x0 = F(int(g.integers(-150*64, 150*64)), 64)
    y0 = F(90 if g.random() < .5 else -90) if g.random() < .1 else F(int(g.integers(-85*64, 85*64)), 64)
    mx, my = (lambda x: (x-west)/SMALL+x0), (lambda y: (y-north)/SMALL+y0)
    dx, dy = dx/SMALL, dy/SMALL
    def size(s): return dict(s, x=mx(s['x']), y=my(s['y']), sx=s['sx']/SMALL, sy=s['sy']/SMALL)
    outline = [[[(mx(x), my(y)) for x, y in r] for r in p] for p in outline]; soil, slope = size(soil), size(slope)
    n = lambda *v: [whole.number(g, x) for x in v]; frame = n(x0, y0, dx, dy)
    case = dict(case, outline=[[[n(*c) for c in r] for r in p] for p in outline], covers=[dict(c, frame=n(x0, y0, dx, dy)) for c in case['covers']],
        soil=dict(case['soil'], frame=n(*[soil[k] for k in ('x', 'y', 'sx', 'sy')])),
        slope=dict(case['slope'], frame=n(*[slope[k] for k in ('x', 'y', 'sx', 'sy')])),
        ground=dict(frame=frame, first=0, cm2=[]))      # what the runner asks for, without an area
    # The rows from 20 before the maps to 40 after them. None is a row without an area.
    cm2 = []
    for r in range(-20, 40):
        t, b = y0-r*dy, y0-(r+1)*dy; a = ground.nearest(ground.exact(t, b, dx)) if b >= -90 and t <= 90 and dx <= 1 else 0
        cm2.append(a if 1 <= a <= 2*10**9 else None)
    return case, (x0, y0, dx, dy, w, h, outline, maps, soil, slope, -20, cm2, *rest)
def wanted(facts):
    _, north, _, dy, _, _, outline, *_ = facts; cm2 = facts[11]; ys = [y for p in outline for r in p for _, y in r]; e = F(1, 2**80)
    rows = [r for r in range(-20, 40) if min(ys) < north-(r+F(1, 2))*dy+e and north-(r+F(1, 2))*dy < max(ys)]
    if any(cm2[r+20] is None for r in rows): return {'refused': 'no area'}, None
    return plain_wanted((*facts[:11], [a or 0 for a in cm2], *facts[12:]))
whole.made, whole.wanted, whole.run = made, wanted, built/'run'
def one(seeds): return whole.one(seeds)

if __name__ == '__main__':
    words = sys.argv[1:]; n = next((int(a) for a in words if a.isdigit()), 600); bad = 0
    if 'made-up' not in words: bad += chintamani()
    if 'chintamani' not in words:
        t = time.time()
        with ProcessPoolExecutor(2) as pool: parts = list(pool.map(one, [range(k, min(k+20, n)) for k in range(0, n, 20)]))
        seen = {k: sum(p[k] for p in parts) for k in parts[0]}
        print('made-up input:', ', '.join(f'{v} {k}' for k, v in seen.items()), f'in {time.time()-t:.0f} s')
        if not all(seen[k] for k in seen if k != 'WRONG'): print('WRONG a kind of input does not occur'); bad += 1
        bad += seen['WRONG']
    print('all as expected' if not bad else f'{bad} WRONG'); sys.exit(int(bad > 0))
