"""For each change that compiles: an input, the output of the program as given, and that of the changed one.
The figures of the program as given are first compared with reference/water_use."""
import pathlib, subprocess, sys
O = pathlib.Path(__file__).resolve().parent
sys.path[:0] = [str(O / 'tree/native/water_use'), '/Users/kc/corestack-verified/reference/water_use']
import water_use; from pixels import numbers, M
from patches import P
U = dict(aet=2500, pet=5000, ndvi=600_000, sun=230_000, warm=297_500, cold=289_500, damp=1_200_000, press=92_000)
def year(kind=12, **o): return {k: v if isinstance(v, list) else [v] * (12 if k in ('aet', 'pet') else 14) for k, v in (U | o).items()} | {'kind': kind}
def go(prog, text):
    r = subprocess.run([prog], input=text, capture_output=True, text=True); return r.returncode, r.stdout.splitlines(), r.stderr.strip()
txt = lambda *px: '\n'.join(' '.join(map(str, p)) for p in px) + '\n'
one = numbers(2022, [year()]); bad = numbers(2022, [year(256)]); F = year(aet=[M, 1500, M, 2000] + [4500] * 8)
two = [year(), year(aet=1000)]
odd = numbers(2022, [year(aet=[2500] * 11)]); assert len(odd) == len(one) - 1
W = {1: txt(one, one[:50]), 2: txt(one, one), 3: txt(numbers(2022, [year(None or M)])), 4: txt(*[numbers(2022, [year()] * 100)] * 9), 19: txt(one),
     21: txt(numbers(2022, [year(aet=[2000] + [4500] * 11)], dry=1, need=3)), 22: txt(numbers(2022, two)), 23: txt(one, one[:50]), 24: txt(bad, one), 25: txt(numbers(2022, two + [year()])),
     26: txt(odd, one), 27: txt(numbers(2022, [year(warm=289_500, cold=297_500)])), 28: txt(numbers(2022, [year(press=110_000)])),
     29: txt(one).replace(' 12 2500 2500', ' 12 2500,2500', 1), 30: txt(numbers(2022, [year(sun=1_500_000)])), 40: txt(numbers(2022, [year()] * 101))}
W |= {31: W[30], 32: txt(numbers(2022, [year(warm=265_150, damp=100_000, cold=280_000, sun=2_000_000, ndvi=10**6)])), 33: txt(numbers(2022, [year(ndvi=950_000)])),
      34: txt(numbers(2022, [year(warm=312_150, cold=298_150, damp=300_000)])), 35: txt(numbers(2022, [year(sun=1_500_000)]))}
for n, where, lean, note, _ in P:
    prog = O / f'work/{n}/run'
    if not prog.exists(): continue
    a, b = go(O / 'base/run', W[n]), go(prog, W[n]); print(f'--- {n} {note}\n    exit {a[0]} and {b[0]}; lines {len(a[1])} and {len(b[1])}; error {a[2]!r} and {b[2]!r}')
    i = 0
    for x, y in zip(a[1], b[1]):
        if x != y and i < 4: print('    right', x[:90], '\n    wrong', y[:90]); i += 1
    if a == b: print('    SAME')
# the program as given against the reference, for the inputs whose figures are used above
def ref(first, years, **g):
    a = dict(again=1, land=0, months=1, least=1, season=[7, 8, 9, 10], limit=500_000, dry=1, need=1, blank=1) | g
    return water_use.whole_rule(first, years, **a)
print(ref(2022, [year(aet=[2000] + [4500] * 11)], dry=1, need=3)['return period'])
for o in (dict(sun=1_500_000), dict(press=110_000), dict(warm=289_500, cold=297_500), dict(ndvi=950_000), dict(warm=312_150, cold=298_150, damp=300_000), dict(warm=265_150, damp=100_000, cold=280_000, sun=2_000_000, ndvi=10**6)):
    y = year(**o); print(o, water_use.gpp_month(*[y[k][0] for k in ('ndvi', 'sun', 'warm', 'cold', 'damp', 'press')], water_use.TABLE[12])[0])
try: ref(2022, [year()] * 101)
except water_use.Refused as e: print('refused', e)
