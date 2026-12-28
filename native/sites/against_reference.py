#!/usr/bin/env python3
"""Compares the proved program with the program that another author wrote from the rule alone (reference/sites/rule_2.py).

    against_reference.py SEED COUNT [REFERENCE]

COUNT made-up cases for each of the seven kinds, from that folder's generator. REFERENCE is another folder with its files, such as a copy with a
mistake in it. Every figure and name is compared, and the reason of each refusal. The proved program knows the tables of the rule only, so the class of
section 3 is asked for with one of these, in turn. An aspect may differ by one step where one of the two programs says that it is not sure.
A case for each two reasons of a kind is added."""
import collections, itertools, pathlib, struct, subprocess, sys, tempfile
sys.dont_write_bytecode = True; root = pathlib.Path(__file__).resolve().parents[2]
seed, count = int(sys.argv[1]), int(sys.argv[2]); sys.path.insert(0, sys.argv[3] if len(sys.argv) > 3 else str(root / 'reference/sites')); import made_up, rule_1, rule_2 as two
PROGRAM = root / 'native/build/sites/sites'; M, FLAT = -10**18, 10**18; DRAINS = ['from0', 'from1', 'turned']; LISTED = ['before', 'after']
made_up.KINDS[:] = [k for k in made_up.KINDS if k[0].startswith('2.')]; assert len(made_up.KINDS) == 7
REASONS = {'Size': 10, 'Weight': 11, 'Value': 12, 'Percent': 13, 'Long': 30, 'Variable': 31, 'Empty': 32, 'Name': 33}; ASPECT = {'Size': 20, 'Lists': 21, 'Ground': 22, 'Map': 23, 'Height': 24}
TABLES = [two.TOPSOIL, two.SUBSOIL, two.WATER, *(two.DRAINAGE[d] for d in DRAINS)]
TOP = [f'{part} {name}' for name in ('pH', 'bulk density', 'organic carbon', 'exchange capacity') for part in ('topsoil', 'subsoil')]
SITE = [*two.SITE_MEANS, *TOP, 'topsoil texture', 'subsoil texture', 'drainage', 'available water', 'direction', *two.DISTANCES]; assert len(SITE) == 22

def number(v): return M if v is None else FLAT if v == 'flat' else v
def pixels(maps, weights=None):
    """How many pixels each map has, and then the maps, each with its weights behind it. A list that only claims its length is refused for that."""
    sizes = [len(m) for m in maps]
    if any(isinstance(m, made_up.Claimed) for m in maps): return sizes
    return sizes + [v for i, m in enumerate(maps) for v in [*map(number, m), *(weights[i] if weights else [])]]

def ask(numbers):
    (d / 'in').write_bytes(struct.pack(f'<{len(numbers)}q', *numbers)); p = subprocess.run([PROGRAM, d / 'in', d / 'out'], capture_output=True)
    assert p.returncode == 0, (p.returncode, p.stderr, numbers[:40]); return (d / 'out').read_bytes()

def lines(out):
    out = out.decode(); assert out.endswith('\n'); return out[:-1].split('\n')

def shown(v): return '-' if v is None else str(v)
def refused(a, names): return [f"{names[a['refused']]} {a['place']}" if a['refused'] == 'Name' else str(names[a['refused']])]

def text_kinds(kind, c, a):
    """Gives (what is asked, what is expected) for each question that the case makes."""
    bad = refused(a, REASONS) if isinstance(a, dict) and 'refused' in a else None
    if kind == '2.3 figures':
        zero = ['value', 'missing'].index(c['zero']); percents = c['percents'] or [0]
        if bad: percents = [p for p in percents if not 0 <= p <= 100][:1] or percents[:1]
        for i, p in enumerate(percents):
            q = [1, zero, p * 10**6, *pixels([c['values']], [c['weights']])]
            want = bad or ['0', *map(shown, (a['count'], a['known'], a['mean'], a['smallest'], *a['percentiles'][i:i + 1]))]
            yield q, want
    elif kind == '2.3 class': yield [2, ['value', 'missing'].index(c['zero']), c['which'], LISTED.index(c['listed']), *pixels([c['codes']], [c['weights']])], bad or ['0', shown(a)]
    elif kind == '2.4 soil':
        names = two.SOIL_MEANS + two.SOIL_CLASSES; yield [3, DRAINS.index(c['drains']), LISTED.index(c['listed']), *pixels([c['maps'][n] for n in names])], bad or ['0', *(shown(a[n]) for n in names)]
    elif kind == '2.5 nutrients':
        want = bad or ['0', *(shown(v) for n in two.NUTRIENTS for v in (a[n]['count'], a[n]['known'], a[n]['mean'], *a[n]['percentiles']))]; yield [4, *pixels([c['maps'][n] for n in two.NUTRIENTS])], want
    elif kind == '2.6 site':
        maps = [c['maps'][n] for n in SITE]; claimed = any(isinstance(m, made_up.Claimed) for m in maps)
        q = pixels(maps) if claimed else pixels([[v for v, _ in m] for m in maps], [[w for _, w in m] for m in maps])
        yield [5, DRAINS.index(c['drains']), *q], bad or ['0', *(shown(v) for n in SITE[:14] for v in (a[n]['mean'], a[n]['known'])), *(shown(a[n]) for n in SITE[14:])]
    else: yield [6, DRAINS.index(c['drains']), len(c['variable']), len(c['text']), *map(ord, c['variable'] + c['text'])], bad or ['0', *(f'{code} {mark}' for code, mark in a)]

def aspect(c, a):
    rows, wide = c['heights'], next((len(row) for row in c['heights'] if len(row) != c['W']), c['W'])
    out = ask([7, c['H'], c['W'], len(c['east']), len(c['south']), len(rows), wide, *c['east'], *c['south'], *(number(v) for row in rows for v in row)])
    if isinstance(a, dict): return lines(out), refused(a, ASPECT)
    assert out[:2] == b'0\n'; got, want = list(struct.iter_unpack('<BBI', out[2:])), []
    for v in (v for row in a for v in row): want.append((9, 2, 2**32 - 1) if v is None else (8, 2, 2**32 - 1) if v == 'flat' else (v[0], v[2], v[1]))
    for i, (g, w) in enumerate(zip(got, want)):
        done['pixels with a direction' if g[0] < 8 else 'pixels, flat or missing'] += 1
        if g != w and g[0] == w[0] < 8 and 0 in (g[1], w[1]) and (g[2] - w[2]) % 360_000 in (0, 1, 359_999): want[i] = g; done['aspects where one of the two is not sure'] += 1
    return got, want

# For each kind a good case, and for each reason, in the order of the rule, what makes the case wrong. Lists are joined, so two reasons can meet in one.
MANY = made_up.Claimed(10**9 + 1)
SOIL = {n: [1] for n in two.SOIL_MEANS + two.SOIL_CLASSES}; FOOD = {n: [1] for n in two.NUTRIENTS}; PLACE = {n: [(1, 1)] for n in SITE}
GOOD = {'2.2 aspect': dict(H=2, W=2, heights=[[0, 1], [2, 3]], east=[1000] * 2, south=[1000] * 2), '2.3 figures': dict(values=[1], weights=[1], zero='value', percents=[]),
        '2.3 class': dict(codes=[1], weights=[1], table=[], zero='value', listed='before'), '2.4 soil': dict(maps=SOIL, drains='from0', listed='before'),
        '2.5 nutrients': dict(maps=FOOD), '2.6 site': dict(maps=PLACE, drains='from0'), '2.7 profile': dict(variable='topsoil', text='Fine', drains='from0')}
WRONG = {'2.2 aspect': [dict(W=0), dict(south=[1000]), dict(east=[999]), dict(heights=[[0, 1, 2]]), dict(heights=[[-10**6, 0]])],
         '2.3 figures': [dict(values=MANY, weights=MANY), dict(values=[2], weights=[0]), dict(values=[10**14], weights=[1]), dict(percents=[101])],
         '2.3 class': [dict(codes=MANY, weights=MANY), dict(codes=[2], weights=[0]), dict(codes=[10**7], weights=[1])],
         '2.4 soil': [dict(maps={'subsoil pH': MANY}), dict(maps={'drainage': [10**7]})], '2.5 nutrients': [dict(maps={'OC_OLM': MANY}), dict(maps={'N': [10**14]})],
         '2.6 site': [dict(maps={'settlements': MANY}), dict(maps={'slope': [(1, 0)]}), dict(maps={'rain': [(10**14, 1)]})],
         '2.7 profile': [dict(text=' ' * 10_001), dict(variable='Topsoil'), dict(text=' ,'), dict(text='Fine,fine')]}

def join(c, change):
    out = dict(c)
    for k, v in change.items():
        if k == 'maps': out[k] = {**c[k], **v}
        elif k in ('east', 'south', 'heights') and c is not GOOD['2.2 aspect']: out[k] = v if len(c[k]) != 2 else c[k][:2 - len(v)] + v if k != 'heights' else [c[k][0], *v]
        elif k in ('east', 'heights'): out[k] = c[k][:1] + v
        else: out[k] = v if isinstance(v, (int, str)) or v is MANY or c[k] is MANY or k == 'south' else c[k] + v
    return out

def two_wrong():
    """Each two reasons of a kind in one case, which the generator makes by chance only."""
    answers = {k[0]: k[2] for k in made_up.KINDS}
    for kind, faults in WRONG.items():
        assert len(faults) == len(next(k[3] for k in made_up.KINDS if k[0] == kind).split(', '))
        for pair in itertools.permutations(faults, 2):
            c = join(join(GOOD[kind], pair[0]), pair[1])
            try: answers[kind](**c)
            except rule_1.Refused as e: yield kind, c, {'refused': str(e), 'place': e.place}
            else: raise AssertionError(('not refused', kind, c))

done, wrong, asked = collections.Counter(), 0, 0
with tempfile.TemporaryDirectory() as d:
    d = pathlib.Path(d)
    for i, (kind, c, a) in enumerate(itertools.chain(made_up.cases(seed, count), two_wrong())):
        if kind == '2.3 class':
            which = i // 7 % 6; c = {**c, 'table': TABLES[which], 'which': which + 1}
            try: a = two.most_frequent(**{k: v for k, v in c.items() if k != 'which'})
            except rule_1.Refused as e: a = {'refused': str(e), 'place': e.place}
        for got, want in [aspect(c, a)] if kind == '2.2 aspect' else ((lines(ask(q)), w) for q, w in text_kinds(kind, c, a)):
            asked += 1; done[f"{kind}, " + (f"refused {a['refused']}" if isinstance(a, dict) and 'refused' in a else 'answered')] += 1
            if kind == '2.3 figures' and not c['percents'] and want[0] == '0': got = got[:-1]
            if got != want:
                wrong += 1
                if wrong < 6: print('DIFFERS', kind, str(c)[:400], 'program', str(got)[:250], 'reference', str(want)[:250])
for k, n in sorted(done.items()): print(f'{n:7}  {k}')
print(f'{wrong} of {asked} differ'); sys.exit(wrong > 0)
