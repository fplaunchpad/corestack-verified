"""Small inputs, one for each change that compiled: the output of the changed program, of the original, and of the rule worked out in test.py.
usage: small.py NUMBER ...  (with the original built in tree/native/build and change N in work/cN)"""
import copy, importlib.util, os, pathlib, subprocess, sys, tempfile
here = pathlib.Path(__file__).resolve().parent
spec = importlib.util.spec_from_file_location('own', here / 'tree/native/wells/test.py'); own = importlib.util.module_from_spec(spec); spec.loader.exec_module(own)
M, F = own.M, 34_722_222
def base(years=1, pixels=((1, 1), (1, 1)), runoff=(100, 300)):
    import datetime
    D = (datetime.date(2017 + years, 7, 1) - datetime.date(2017, 7, 1)).days
    zone = dict(centre=[[0]], touched=[[0]], share=[[1_000_000]])
    return dict(year=2017, month=7, day=1, days=D, cells=1, sheds=1, need=24, start=0, strict=0, gaps=0, low=1, gap=0, weight=0, each=0, part=5000, n=1,
        hours=list(range(24 * D)), rates=[[100]] * (24 * D), id=[a for a, _ in pixels], cell=[b for _, b in pixels],
        daily=dict(size=1, at=[], values=[], **copy.deepcopy(zone)), monthly=dict(size=1, at=list(range(12 * years)), values=[[F // 10]] * (12 * years), **copy.deepcopy(zone)),
        covered=[1], known=[10_000], first=[], last=[], runoff=[list(runoff)] * D, **{'yield': [20_000_000]})
def gap_daily():     # daily grids for all days, day 0 wholly missing, gap 1
    i = base(); D = i['days']; i['gap'] = 1; i['daily'].update(at=list(range(D)), values=[[M]] + [[F // 10]] * (D - 1)); i['first'], i['last'] = [0], [14]; return i
def gap_monthly():
    i = base(); i['gap'] = 1; i['monthly']['values'] = [[M]] + [[F // 10]] * 11; i['first'], i['last'] = [25], [40]; return i
def uneven(): return base(pixels=((1, 1), (0, 1)))
def dry(): return base(runoff=(9_000, 9_000))
CASES = {10: lambda: base(9), 15: base, 16: base, 17: uneven, 18: base, 19: dry, 20: base, 21: base, 22: base, 23: base, 24: gap_daily, 25: gap_monthly}
EXTRA = {22: b'\1\0\0\0' * 5}
def go(run, a, b):
    try: p = subprocess.run([run, a, b], capture_output=True, text=True, timeout=30)
    except subprocess.TimeoutExpired: return ['no answer after 30 s']
    return p.stdout.splitlines() or ['exit %d: %s' % (p.returncode, p.stderr.strip())]
for n in map(int, sys.argv[1:]):
    i = CASES[n]()
    with tempfile.TemporaryDirectory() as t:
        a, b = t + '/i', t + '/r'; own.write_run(a, b, i)
        if n in EXTRA: open(b, 'ab').write(EXTRA[n])
        if n == 20: s = open(b, 'rb').read(); open(b, 'wb').write(s[:-4])
        x, y = (go(r, a, b) for r in (here / f'work/c{n}/native/build/wells/run', here / 'tree/native/build/wells/run'))
    rule = own.answer(i); show = lambda l: [s[:110] for s in l if not s.startswith(('cell_rain', 'day_'))][:8]
    agrees = {tuple(l.split()[:2]): [M if v == 'M' else int(v) for v in l.split()[2:]] for l in y} == rule if len(y) > 3 else None
    print(n, 'DIFFERS' if x != y else 'same', '| original equals the rule:', agrees); print('  changed ', show(x) if show(x) != show(y) else [p for p, q in zip(x, y) if p != q][:2]); print('  original', show(y) if show(x) != show(y) else [q[:110] for p, q in zip(x, y) if p != q][:2])
