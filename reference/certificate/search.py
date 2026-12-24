"""Untrusted search for the smallest total correction that reverses Sen's slope.

Usage: python search.py LAYER.json OUTDIR

Values are crop-hectares per year in millionths, so everything is an integer.
Sen.lean checks the thresholds and witnesses. Z3 repeats the search with a
separate encoding that also limits corrections by the land available.
"""
import collections, itertools, json, pathlib, subprocess, sys

YEARS = range(2017, 2023)
PAIRS = list(itertools.combinations(range(6), 2))
SCALE = 10**6

def rising(x): return sum(x[j] >= x[i] for i, j in PAIRS)

ORDERS = [p for p in itertools.permutations(range(6))
          if sum(p[i] < p[j] for i, j in PAIRS) >= 8]

def isotonic(a):
    """Exact L1 fit by dynamic programming. Some optimum uses the data values."""
    levels = sorted(set(a)); best = [0]*len(levels); back = []
    for v in a:
        row, arg, m = [], [], 0
        for k, u in enumerate(levels):
            if best[k] < best[m]: m = k
            row.append(best[m]+abs(v-u)); arg.append(m)
        best = row; back.append(arg)
    k = min(range(len(levels)), key=best.__getitem__); cost = best[k]; x = []
    for arg in reversed(back): x.append(levels[k]); k = arg[k]
    return cost, x[::-1]

def threshold(a):
    cost, order, fit = min(((c, p, x) for p in ORDERS for c, x in [isotonic([a[i] for i in p])]),
                           key=lambda t: t[0])
    w = [0]*6
    for i, v in zip(order, fit): w[i] = v
    assert rising(w) >= 8 and sum(abs(u-v) for u, v in zip(a, w)) == cost
    return cost, w

def pairwise(a):
    """Largest allowance settled when each pair is bounded on its own."""
    return sorted(max(0, a[i]-a[j]) for i, j in PAIRS)[7]

def load(path):
    for f in json.load(open(path))['features']:
        p = f['properties']
        get = lambda k: [round(p[f'{k}_cropped_area_{y}']*SCALE) for y in YEARS]
        s, d, t = get('single'), get('doubly'), get('triply')
        yield p['uid'], s, d, t, round(p['total_cropable_area_ever_hydroyear_2017_2025']*SCALE)

def z3_scripts(a, up, down, cost):
    decl = ''.join(f'(declare-const x{i} Real)(declare-const c{i} Real)(assert (>= c{i} (- x{i} {n(a[i])})))'
                   f'(assert (>= c{i} (- {n(a[i])} x{i})))' for i in range(6))
    count = '(assert (>= (+ ' + ' '.join(f'(ite (>= x{j} x{i}) 1 0)' for i, j in PAIRS) + ') 8))'
    total = '(+ ' + ' '.join(f'c{i}' for i in range(6)) + ')'
    caps = ''.join(f'(assert (<= x{i} {n(a[i]+up[i])}))(assert (>= x{i} {n(a[i]-down[i])}))' for i in range(6))
    yield 'below', decl+count+f'(assert (< {total} {cost}))(check-sat)'
    yield 'at', decl+count+f'(assert (<= {total} {cost}))(check-sat)'
    yield 'at_with_land', decl+count+caps+f'(assert (<= {total} {cost}))(check-sat)'

def n(v): return str(v) if v >= 0 else f'(- {-v})'

def main():
    layer, out = sys.argv[1], pathlib.Path(sys.argv[2]); out.mkdir(parents=True)
    rows, smt, kinds, zero = [], [], [], 0
    for uid, s, d, t, u in load(layer):
        a = [x+2*y+3*z for x, y, z in zip(s, d, t)]
        up = [u-z for z in t]; down = [x+y+z for x, y, z in zip(s, d, t)]
        sign = -1 if rising(a) <= 7 else 1
        if sign == 1: a, up, down = [-v for v in a], down, up
        if rising(a) > 7: zero += 1; continue
        cost, w = threshold(a)
        rows.append((uid, sign, u, a, w, cost, pairwise(a)))
        for kind, text in z3_scripts(a, up, down, cost):
            kinds.append(kind); smt.append(text)
    (out/'claims.tsv').write_text(''.join(
        '\t'.join(map(str, (uid, 'fall' if sg < 0 else 'rise', c, *(-sg*v for v in a), *(-sg*v for v in w))))+'\n' for uid, sg, u, a, w, c, _ in rows))
    (out/'check.smt2').write_text('(reset)'.join(smt))
    res = subprocess.run(['z3', str(out/'check.smt2')], capture_output=True, text=True).stdout.split()
    assert len(res) == len(kinds), res[:5]
    print(len(rows), 'watersheds with a strict sign,', sum(r[1] < 0 for r in rows), 'falling,', zero, 'with zero slope')
    print('Z3', dict(collections.Counter(zip(kinds, res))))
    # The allowance is a share of all hectare-years on land ever cropped.
    share = lambda r, k: 100*r[k]/(6*r[2])
    print('allowance%  sign  certified_joint  certified_pairwise  total')
    for pct in (0.5, 1, 2, 5, 10):
        for sg, name in ((-1, 'fall'), (1, 'rise')):
            sel = [r for r in rows if r[1] == sg]
            print(f"{pct:>9}  {name}  {sum(share(r,5)>pct for r in sel):>15}  {sum(share(r,6)>pct for r in sel):>18}  {len(sel):>5}")
    ratio = sorted(r[5]/r[6] for r in rows if r[6])
    print('joint/pairwise threshold: median %.2f, max %.2f, equal in %d' % (ratio[len(ratio)//2], ratio[-1], sum(r == 1 for r in ratio)))
    for r in rows:
        if r[0] in ('2_28863', '2_30598', '2_28284') or (r[1] < 0 and share(r, 5) < 1):
            print(r[0], 'fall' if r[1] < 0 else 'rise', 'joint %.1f ha (%.2f%%), pairwise %.1f ha' % (r[5]/SCALE, share(r, 5), r[6]/SCALE))

if __name__ == '__main__': main()
