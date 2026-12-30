"""A program with bounds that are 10^11 times as wide, so that they often do not decide: wide.py PROGRAM [COUNT]. In the folder of the program are all compiled files.
In the program that is built an edge is open only where the scale was made for it. So the way to this reason is tested here: [slack] of bounds_spec.ml is 10^-3 and not 10^-14, and the files
from there on are proved again. A score may be M with reason 5 only where H is within this of an edge, by model.py, and has to be where it is nearer; else it is the score of
model.py. An area with such a cell has reason 3."""
import collections, os, pathlib, shutil, subprocess, sys, tempfile
from decimal import Decimal as D
sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
import examples as e
import model
here = pathlib.Path(__file__).resolve().parent; WIDE = D('0.001'); OLD, NEW = 'slack (u : unit) : t = 10_000_000_000_000_000_000_000Z', 'slack (u : unit) : t = 1_000_000_000_000_000_000_000_000_000_000_000Z'
def nearest(x, past, a, b):
    """How near ln ((N(e) - q) / (1 - q)) comes to ln G at an edge, or none where only fractions are compared."""
    h = model.height(x, past)
    if h is None: return None
    if x == 0: k = model.index(h, a, b); return D(min(abs(model.normal(model.F((2 * j - 1) * b, 2 * a)) - h) for j in (k, k + 1)) > D('1e-15'))   # the error that is taken for N alone
    wet = [p for p in past if p]; q = D(len(past) - len(wet)) / len(past); s = model.shape(wet); share = model.gamma_share(s, s * x * len(wet) / sum(wet)); k = model.index(h, a, b)
    n = [model.normal(model.F((2 * j - 1) * b, 2 * a)) for j in (k, k + 1)]; return min([abs(((v - q) / (1 - q)).ln() - share.ln()) for v in n if D('0.000001') <= v <= D('0.999999') and v > q], default=D(1))
def right(now, past, least, weights, days, a, b, k, why):
    """The score [k] and the reason [why]."""
    t, w, *_ = model.score(now, past, least, weights, days, a, b)
    if w: return (k, why) == (t, w)
    d = nearest(model.total(now, weights, days), [model.total(p, weights, days) for p in past], a, b)
    return (k, why) == (t, 0) and d > WIDE * D('0.999') or (k, why) == (None, 5) and d < WIDE * D('1.001')
def check(built, n=1500):
    built = pathlib.Path(built).resolve().parent; names = [f.split('/')[-1] for f in (here / 'order.txt').read_text().split()]; behind = names[names.index('bounds_spec'):]; count = collections.Counter(); bad = 0
    with tempfile.TemporaryDirectory(prefix='rain-') as t:
        t = pathlib.Path(t)
        for f in built.iterdir():
            if f.suffix in ('.ml', '.mli', '.cmi', '.cmx', '.o'): shutil.copy(f, t)
        text = (t / 'bounds_spec.ml').read_text(); assert text.count(OLD) == 1; (t / 'bounds_spec.ml').write_text(text.replace(OLD, NEW)); voxc = [str(here.parent / 'areas/voxc'), '-O3', '-w', '+228-222', '-warn-error', '+228']
        for f in behind: p = subprocess.run([*voxc, '-c', f'{f}.ml'], cwd=t, capture_output=True, text=True, timeout=900); p.returncode and sys.exit(f'{f}.ml with wide bounds: {(p.stdout + p.stderr)[:600]}')
        p = subprocess.run([*voxc, *(f'{f}.cmx' for f in names[:names.index('text_laws')]), 'run.ml', '-o', 'wide'], cwd=t, capture_output=True, text=True, timeout=900); p.returncode and sys.exit(p.stderr[:600])
        every = [q for _, q, a in e.everything(n, 2) if a[0] == 0 and len(q) < 3000]; got = [[None if w == 'M' else int(w) for w in l.split()] for l in e.answers(t / 'wide', [e.text(q) for q in every])]; assert len(got) == len(every)
    for q, g in zip(every, got):
        least, *_, a, b = q[1:6]; windows, weights, days = model.parts(q[6:]); now, *past = windows; table = {d: l for d, *l in days}
        if q[0] == 4: ok = right(now, past, least, weights, table, a, b, *g[1:3]); count[f'scores with reason {g[2]}'] += 1
        else:
            cells = list(zip(g[4::2], g[5::2])); ok = len(cells) == len(weights) and all(right(now, past, least, [1], {d: [l[i]] for d, l in table.items()}, q[3], 1, *c) for i, c in enumerate(cells)); whys = [w for _, w in cells]
            k = sum(w for w, (t_, _) in zip(weights, cells) if t_ is not None); ok &= g[3] == k and g[2] == (3 if 5 in whys else 1 if not k else 2 if q[2] and any(whys) else 0) and (g[1] is None) == (g[2] != 0); count[f'areas with reason {g[2]}'] += 1
        if not ok: bad += 1; bad < 4 and print('WRONG with wide bounds', e.text(q)[:200], g[:12])
    print('wide bounds: ' + ', '.join(f'{v} {k}' for k, v in sorted(count.items())) + f'; {bad} wrong')
    usual = sum(model.rain_scores(q)[2] == 5 for q in every if q[0] == 4); more = count['scores with reason 5'] - usual; print(f'wide bounds: {more} scores more are open than with the usual ones'); return bad or more < 20 or not count['areas with reason 3']
if __name__ == '__main__': sys.exit(bool(check(sys.argv[1], *map(int, sys.argv[2:]))))
