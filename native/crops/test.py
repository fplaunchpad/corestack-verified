"""The crops program against exact arithmetic in Python."""
import pathlib, random, sys
sys.path.insert(0, str(pathlib.Path(__file__).parent.parent))
from stage_test import answers, report
rnd = random.Random(1)

from fractions import Fraction
CALL = '''  let l = int () in let k = ints () in let o = ints () in let d = ints () in let t = ints () in
  let g = ints () in let z = ints () in let r = Crops_entry.run l k o d t g z in
  if not r.accepted then line [0] else
  line (1 :: List.concat_map (fun (f : Crops_spec.figures) ->
    [f.sown_area; f.kharif_area; f.crop_area; f.per_sown; f.share; f.per_largest]) r.rows)'''
LIMIT = 10**14
def want(l, *cols):
    if len({len(c) for c in cols}) > 1 or len(cols[0]) > 1000: return [0]
    years = list(zip(*cols))
    if any(min(y[:5]) < 0 or max(y) > LIMIT or sum(y[:5]) > y[5] for y in years): return [0]
    known = [y[4] <= l and y[4] < y[5] for y in years]
    top = max([sum(y[:4]) for y, s in zip(years, known) if s], default=0)
    part = lambda a, b: int(Fraction(a*10000, b)) if b else -1
    out = [1]
    for (k, o, d, t, g, z), s in zip(years, known):
        sown, crops = k+o+d+t, k+o+2*d+3*t
        out += [sown, k+d+t, crops, part(crops, sown), part(sown, top), part(crops, top)] if s else [-1]*6
    return out
def year():
    size = rnd.choice([3, 1000, 10**9, 10**13, LIMIT//6]); v = [rnd.choice([0, rnd.randint(0, size)]) for _ in range(5)]
    if rnd.random() < .3: v[4] = 0
    z = sum(v)+rnd.choice([0, 0, rnd.randint(0, size)]); return v+[z]
cases = []
for _ in range(20000):
    ys = [year() for _ in range(rnd.randint(0, 9))]
    if rnd.random() < .1 and ys:
        y = rnd.choice(ys); i = rnd.randrange(6); y[i] = rnd.choice([-1, y[i]-1, y[i]+1, LIMIT+1, 2**62-1, -2**62])
    cols = [list(c) for c in zip(*ys)] or [[] for _ in range(6)]
    if rnd.random() < .02: cols[rnd.randrange(6)].append(0)
    cases.append([rnd.choice([0, 0, 1, 1000, 10**14, -1, 2**62-1]), *cols])
cases += [[0, [LIMIT], [0], [0], [0], [0], [LIMIT]], [0, [0], [0], [0], [LIMIT], [0], [LIMIT]], [0]+[[0]*1001]*6, [0]+[[0]*1000]*6]
report('crops', cases, answers('crops', CALL, cases), [want(*c) for c in cases])
