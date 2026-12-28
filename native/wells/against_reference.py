"""Compares the program with reference/wells, which another author wrote from the rule alone.
usage: against_reference.py [SEED] [COUNT]
COUNT cases of the whole rule and one of 40 years, 20 times as many archives and periods of ET. A period is asked for
in a run of three years without rain and runoff. A date that does not exist cannot be written to the input of the
program, so these cases are left out and counted. This is a test, not a proof."""
import importlib.util, pathlib, sys, tempfile
from collections import Counter
from datetime import date
here = pathlib.Path(__file__).resolve().parent
sys.path.insert(0, str(here.parents[1] / 'reference/wells'))
import made_up
spec = importlib.util.spec_from_file_location('own', here / 'test.py'); own = importlib.util.module_from_spec(spec); spec.loader.exec_module(own)
M = own.M; seen = Counter()
def month(k, year): return (k[0] - year) * 12 + k[1] - 7
def grids(size, at, values, zones):
    return dict(size=size, at=at, values=values, centre=[z['centre'] for z in zones], touched=[[c for c, _ in z['touched']] for z in zones], share=[[s for _, s in z['touched']] for z in zones])
def whole(c):
    i, a = c['input'], c['args']; y, m, d = i['day0']; day0 = date(y, m, d)
    return dict(year=y, month=m, day=d, days=i['D'], cells=i['C'], sheds=i['W'], need=a['need'], start=a['begin'], strict=a['strict'], gaps=a['gaps'], low=a['low'], gap=a['gap'],
        weight=a['weight'], each=a['each'], part=a['part'], n=a['n'], hours=[h for h, _ in i['hours']], rates=[r for _, r in i['hours']], id=[p for p, _ in i['pixels']], cell=[q for _, q in i['pixels']],
        daily=grids(i['daily_cells'], [(date(*k) - day0).days for k, _ in i['daily']], [g for _, g in i['daily']], i['daily_zones']),
        monthly=grids(i['monthly_cells'], [month(k, y) for k, _ in i['monthly']], [g for _, g in i['monthly']], i['monthly_zones']),
        covered=[int(v) for v in i['covered']], known=i['known'], first=[], last=[], runoff=i['runoff'], **{'yield': i['yield']})
def period(c):
    first, last = date(*c['first']), date(*c['last']); y = first.year - 1; day0 = date(y, 7, 1); D = (date(y + 3, 7, 1) - day0).days
    lonely = {'centre': [], 'touched': []}; cells = lambda gs, z: max([len(g) for _, g in gs] + [1 + x for x, _ in z['touched']] + [1])
    return dict(year=y, month=7, day=1, days=D, cells=1, sheds=2, need=24, start=0, strict=0, gaps=0, low=c['low'], gap=c['gap'], weight=c['weight'], each=c['each'], part=0, n=1, hours=[], rates=[], id=[], cell=[],
        daily=grids(cells(c['daily'], c['daily_zone']), [(date(*k) - day0).days for k, _ in c['daily']], [g for _, g in c['daily']], [c['daily_zone'], lonely]),
        monthly=grids(cells(c['monthly'], c['monthly_zone']), [month(k, y) for k, _ in c['monthly']], [g for _, g in c['monthly']], [c['monthly_zone'], lonely]),
        covered=[int(c['covered']), int(c['covered'] and c['all_covered'])], known=[M, M], first=[(first - day0).days], last=[(last - day0).days], runoff=[[] for _ in range(D)], **{'yield': [M, M]})
def archive(c):
    g, a = c['grid'], c['area']
    return dict(strict=c['strict'], marked=int(c['marked']), west=g[0], north=g[1], dx=g[2], dy=g[3], nx=g[4], ny=g[5], area_west=a[0], area_south=a[1], area_east=a[2], area_north=a[3], have=c['have'], want=c['want'], rain=c['rain'])
seed, count = (int(sys.argv[i]) if len(sys.argv) > i else d for i, d in ((1, 1), (2, 40)))
with tempfile.TemporaryDirectory() as t:
    a, b = t + '/input', t + '/runoff'
    for n, (kind, c, answer) in enumerate(made_up.cases(seed, count)):
        def same(what, x, y):
            seen['figures'] += len(x) if isinstance(x, list) else 1
            if x != y: sys.exit(f'seed {seed}, case {n}, {kind}, {what}: {x} and {y}')
        refused = isinstance(answer, dict) and 'refused' in answer
        if kind == 'steps 5 to 7': continue
        if kind == 'archive':
            own.write_archive(a, archive(c)); got = next(iter(own.run(a)))[0]
            same('verdict', got, 'refused_archive' if refused and got == 'refused_archive' else 'refused_input' if refused else 'archive_' + answer)
        else:
            try: i = whole(c) if kind == 'whole' else period(c)
            except ValueError: seen['no such date'] += 1; same('refused', refused, True); continue
            own.write_run(a, b, i); got = own.run(a, b); out = any(k[0].startswith(('refused', 'runoff_file', 'no_input')) for k in got)
            if kind == 'period': same('et', got['period_et', '1'][0], answer)
            else:
                same('refused', out, refused)
                if not refused:
                    for name, mine, first in (('rain', 'day_rain', 0), ('runoff', 'day_runoff', 0), ('P', 'year_rain', i['year']), ('Q', 'year_runoff', i['year']), ('E', 'year_et', i['year']), ('change', 'year_change', i['year']), ('depth', 'well_depth', i['year']), ('net', 'net_change', i['year'])):
                        want = list(map(list, zip(*answer[name]))); lines = sum(k[0] == mine for k in got); same(name + ' lines', lines, len(want))
                        for k, row in enumerate(want): same(f'{name} {k}', got[mine, str(first + k)], row)
        seen[kind + (', refused' if refused else ', answered')] += 1
print(f'seed {seed}: all agree;', dict(sorted(seen.items())))
