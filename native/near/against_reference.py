#!/usr/bin/env python3
"""Compares the built program with reference/near, which another author wrote from the rule alone. A test, not a proof.

    against_reference.py [SEED] [COUNT]      needs build.sh first

COUNT cases of each section from reference/near/made_up.py. Each is one line for `near`, with the common denominator of its positions
as unit, and every number of the answer is compared: places, fields, distances, `sure`, and for section 8 the pixel by its centre.
A body whose years begin later than those of the others gets missing shares in front. A map with rows of unequal length cannot be
said: its last row is cut, and the map still differs in size from the others. Of a refusal it is compared that both refuse, and
which part of the question; the table at the end shows the words of the one beside the numbers of the other."""
import collections, fractions, math, pathlib, subprocess, sys, tempfile
sys.dont_write_bytecode = True; root = pathlib.Path(__file__).resolve().parents[2]; sys.path.insert(0, str(root / 'reference/near')); import made_up
RUN = root / 'native/build/near/near'; F = fractions.Fraction
seed = int(sys.argv[1]) if len(sys.argv) > 1 else 1; count = int(sys.argv[2]) if len(sys.argv) > 2 else 1500
FIRST = 2017
words = {}                                                            # a number for each text of a field
def number(text): return -1 if text is None else words.setdefault(text, len(words) + 1)
def many(items, write): return [len(items), *(n for i in items for n in write(i))]

def denominators(v):
    if isinstance(v, dict): v = list(v.values())
    if isinstance(v, (list, tuple)): return math.lcm(1, *(denominators(i) for i in v))
    return v.denominator if isinstance(v, F) else 1

def question(kind, c):
    """The numbers of the line, and the unit."""
    u = denominators(c)
    def at(v): w = v * u; assert w == int(w); return int(w)
    def run(r): return many(r, lambda p: [at(p[0]), at(p[1])])
    def line(l): return many(l, run)
    def outline(o): return many(o, lambda part: many(part, run))
    def feature(names):
        return lambda f: [int(f['kind'] == 'outline'), *(number(f.get(n)) for n in names), *(outline if f['kind'] == 'outline' else line)(f['shape'])]
    def features(l, names): return [-1] if l is None else many(l, feature(names))
    def layer(m):
        v = m['values']; no = m['nodata']
        return [len(v), len(v[0]) if v else 0, *map(at, m['grid']), *([0] if no is None else [1, no]), *(n for r in v for n in r)]
    def codes(m, wide): return [len(m), wide, *(n for r in m for n in r[:wide])]
    if kind == 'section 3': q = [1, u, *many(c['lines'], line), 1, *outline(c['body'])]
    elif kind == 'section 4':
        q = [2, u, c['D'], int(c['partial'] == 'unknown'), int(c['pick'] == 'first'), int(c['unnamed'] == 'skip'),
             *features(c['rivers'], ('name', 'number', 'code')), *features(c['canals'], ('name', 'code', 'project')), 1, *outline(c['body'])]
    elif kind == 'section 5':
        body = [1, *outline(c['outline'])] if c['pixels'] is None else [0, *many(c['pixels'], list)]
        q = [3, u, int(c['pick'] == 'coarse'), *map(at, c['grid']), *layer(c['order_map']), *layer(c['catchment_map']), 1, *body]
    elif kind.startswith('section 6'):
        bodies = c['bodies'] if 'bodies' in c else [[c[n] for n in ('years', 'k', 'kr', 'krz')]]
        def shares(b):
            late = b[0][0] - FIRST if b[0] else 0
            return [n for l in b[1:] for n in (len(l) + late, *[-1] * late, *l)]
        q = [4, int(c['score'] == 'sum'), int(c.get('layer') == 'votes'), *many(bodies, shares)]
    elif kind == 'section 7': q = [5, u, int(c['parts'] == 'first'), 1, *outline(c['body'])]
    elif kind == 'section 8':
        wide = len(c['maps'][0][0]) if c['maps'] and c['maps'][0] else 0
        q = [6, u, *map(at, c['point']), c['D'], c['need'], *map(at, c['grid']), *many(c['maps'], lambda m: codes(m, wide))]
    else: q = [7, u, *map(at, c['point']), c['D'], *many(c['watersheds'], outline)]
    return q, u

def told(kind, c, u, page):
    """The answer of the program in the form of reference/near. A refusal is ('refused', its number)."""
    if len(page) == 1 and page[0] != 0: return 'refused', page[0]
    assert page[0] == 0; r = page[1:]
    if kind in ('section 3', 'section 7', 'section 5') and r[0]: assert set(r[1:]) == {-1}; return 'refused', r[0]
    if kind == 'section 3': assert len(r) == 2; return bool(r[1])
    if kind == 'section 4':
        there, r = r[:2], r[2:]; assert len(r) == 11
        if r[0]: assert set(r[1:]) == {-1}; return 'refused', r[0]
        kinds = ('unknown', 'river', 'canal', 'individual'); t = kinds[r[1]]; f, g = r[3:6], r[6:9]
        assert t == 'river' or set(f) == {-1}; assert t == 'canal' or set(g) == {-1}
        return dict(type=t, match=None if r[2] == -1 else r[2], fields=f if t == 'river' else g if t == 'canal' else None, distance=r[9],
                    there=there, sure=bool(r[10]))
    if kind == 'section 5': assert len(r) == 4; return dict(order=r[1], catchment=r[2], fits=None if r[3] == -1 else bool(r[3]))
    if kind == 'section 6': return None if r[0] == -1 else FIRST + r[0]
    if kind == 'section 6, a body': assert len(r) == 3; return None if r[1:] == [-1, -1] else (FIRST + r[1], r[2])
    if kind == 'section 7':
        assert len(r) == 7; assert c['body'][r[1]][0][r[2]] == (F(r[3], u), F(r[4], u))
        return dict(corner=(F(r[3], u), F(r[4], u)), distance=r[5], sure=bool(r[6]))
    if kind == 'section 8':
        how, reaches, sure, d, row, column, x, y = r; x0, y0, dx, dy = c['grid']; how = ('none', 'here', 'near')[how]
        place = None if how == 'none' else (F(x, 2 * u), F(y, 2 * u))
        if how == 'near': assert place == (x0 + (column + F(1, 2)) * dx, y0 - (row + F(1, 2)) * dy)
        if how == 'here': assert x0 + column * dx <= place[0] <= x0 + (column + 1) * dx and y0 - (row + 1) * dy <= place[1] <= y0 - row * dy
        return dict(answer=how, reaches=bool(reaches), sure=bool(sure), distance=d, position=place)
    each = [r[i:i + 3] for i in range(1, len(r), 3)]; assert [e[0] for e in each] == sorted({e[0] for e in each})
    return dict(sure=bool(r[0]), near=[[i, d] for i, why, d in each if not why], refused=[[i, why] for i, why, _ in each if why])

def expected(kind, a):
    if isinstance(a, dict) and 'refused' in a: return 'refused', a['refused']
    if kind == 'section 4':
        return dict(type=a['type'], match=a['match'], fields=None if a['fields'] is None else [number(v) for v in a['fields'].values()],
                    distance=a['distance'], there=[int(a['rivers there']), int(a['canals there'])], sure=a['sure'])
    if kind == 'section 9': return dict(sure=a['sure'], near=[list(p) for p in a['near']], refused=[list(p) for p in a['refused watersheds']])
    return a

asked = list(made_up.cases(seed, count)); lines = [question(k, c) for k, c, _ in asked]
with tempfile.TemporaryDirectory() as t:
    t = pathlib.Path(t); (t / 'in').write_text(''.join(' '.join(map(str, q)) + '\n' for q, _ in lines))
    r = subprocess.run([RUN, t / 'in', t / 'out'], capture_output=True, text=True); assert r.returncode == 0, r
    pages = [list(map(int, l.split())) for l in (t / 'out').read_text().splitlines()]
assert len(pages) == len(asked)
done, reasons, wrong = collections.Counter(), collections.Counter(), 0
for (kind, c, a), (_, u), page in zip(asked, lines, pages):
    mine, other = told(kind, c, u, page), expected(kind, a); same = mine == other
    no = isinstance(mine, tuple) and mine[0] == 'refused', isinstance(other, tuple) and other[0] == 'refused'
    if any(no):
        same = all(no)
        if same: reasons[kind, other[1], mine[1]] += 1
    elif kind == 'section 9':
        same = {k: mine[k] for k in ('sure', 'near')} == {k: other[k] for k in ('sure', 'near')} and [i for i, _ in mine['refused']] == [i for i, _ in other['refused']]
        if same:
            for (_, n), (_, w) in zip(mine['refused'], other['refused']): reasons[kind + ', one watershed', w, n] += 1
    done[kind + (', refused' if no[1] else ', answered')] += 1
    if not same:
        wrong += 1
        if wrong < 6: print('DIFFERS', kind, 'program', mine, 'reference', other, str(c)[:600])
for k, n in sorted(done.items()): print(f'{n:8}  {k}')
print('refusals: section, words of the reference, number of the program')
for k, n in sorted(reasons.items()): print(f'{n:8}  {k[0]}: {k[1]} = {k[2]}')
print(f'{wrong} of {len(asked)} differ'); sys.exit(wrong > 0)
