"""The 14 worked examples of the rule, run, with every number copied from rule_2.md. Then the ends of each range, and the text."""
import os, subprocess
from pixels import M, RUN, numbers, run
USUAL = dict(sun=230_000, warm=297_500, cold=289_500, damp=1_200_000, press=92_000, ndvi=600_000, aet=2500, pet=5000)
def year(kind=12, **o):
    v = USUAL | o; return {k: x if isinstance(x, list) else [x] * (12 if k in ('aet', 'pet') else 14) for k, x in v.items()} | {'kind': kind}
ask, want = [], []
def check(name, get, expected, *years, first=2022, **given): ask.append(numbers(first, years, **given)); want.append((name, get, expected))
y0 = lambda f: lambda r: r['years'][0][f]
def drought(name, expected, *years, **given): check(name, lambda r: (r['return_period'], r['intensity']), expected, *years, **given)
# A MAI of v needs an AET and a PET up to 100,000 with this ratio. There is none for 500,001 and 400,001: the next
# ones are 500,005 and 400,002. So C has 500,005, and F has 300,001 and 400,000, which have the same sum.
def of_mai(v):
    if v == M: return M, 5000
    for p in range(100_000, 0, -1):
        a = round(v * p / 10**6)
        if (2 * 10**6 * a + p) // (2 * p) == v: return a, p
    raise ValueError(v)
def summer(*v):          # July to October, and 900,000 later
    pairs = [of_mai(x) for x in v] + [(4500, 5000)] * 8; return year(aet=[a for a, _ in pairs], pet=[p for _, p in pairs])
# 1: a season of one month sees that place alone
for m, k in ((7, 0), (12, 5), (1, 6), (6, 11)):
    aet = [4500] * 12; aet[k] = 1000
    drought(f'1 place of month {m}', (1000, 200_000), year(aet=aet), season=[m]); drought(f'1 not month {m}', (M, M), year(aet=aet), season=[m % 12 + 1])
# 2: with pet 100,000 the MAI is 10 times aet, so the fill is seen in NDVI by way of g, and here in MAI: 5, M, 8, M, M, M, 4 in tens of millionths
check('2 fill', lambda r: r['years'][0]['mai'][:7], [50, 65, 80, 80, M, 40, 40], year(aet=[5, M, 8, M, M, M, 4] + [9] * 5, pet=100_000))
check('2 fill of two', lambda r: r['years'][0]['mai'], [M] * 12, year(aet=M))
# 3
check('3 mean', y0('mai_mean'), 150_000, year(aet=[1000, 2000] + [M] * 10, pet=10_000), again=0)
check('3 least', y0('mai_mean'), M, year(aet=[1000, 2000] + [M] * 10, pet=10_000), again=0, least=3)
check('3 none', y0('mai_mean'), M, year(aet=M))
# 4
check('4 2022', y0('aet'), 1_095_000, year(aet=3000)); check('4 2023', y0('aet'), 1_098_000, year(aet=3000), first=2023)
half = [3000] * 6 + [M] * 6
check('4 half', y0('aet'), 1_095_000, year(aet=half), first=2023); check('4 months', y0('aet'), M, year(aet=half), first=2023, months=12)
check('4 none', y0('aet'), M, year(aet=M))
check('4 parts', y0('pet'), 1_095_000, year(pet=[4000] * 6 + [M] * 3 + [1000] * 3)); check('4 all', y0('pet'), 917_000, year(pet=[4000] * 6 + [1000] * 6))
# 5 to 8
def growth(name, g, kind=12, given={}, **o): check(name, lambda r: r['years'][0]['g'], [g] * 14, year(kind, **o), **given)
growth('5', 4_442_591)
for n, g in ((135_000, 0), (135_484, 1), (135_485, 11), (941_935, 7_712_827), (941_936, 7_712_832), (1_000_000, 7_712_832), (M, M)): growth(f'6 NDVI {n}', g, ndvi=n)
cold = dict(warm=272_150, damp=300_000)
growth('7 -8', 0, cold=265_150, **cold); growth('7 a little more', 2_686, cold=265_160, **cold); growth('7 12.02', 4_442_591, cold=285_170); growth('7 sun', 0, sun=-5000)
growth('8 dry', 0, warm=312_150, cold=298_150, damp=300_000); growth('8 damp', 5_377_459, damp=1_900_000); growth('8 zero', 1_343_022, warm=273_150, cold=270_150, damp=200_000)
# 9
for k in (17, 255, 10): growth(f'9 class {k}', 3_825_219, kind=k); growth(f'9 class {k}, land 1', 3_825_219 if k == 10 else M, kind=k, given=dict(land=1))
growth('9 no class', M, kind=M)
# 10
def ratio(name, a, p, mai, rwdi): check(name, lambda r: (r['years'][0]['mai'][3], r['years'][0]['rwdi'][3]), (mai, rwdi), year(aet=a, pet=p))
ratio('10 half', 2500, 5000, 500_000, 500_000); ratio('10 thirds', 2, 3, 666_667, 333_333); ratio('10 above', 6000, 5000, 1_200_000, 0); ratio('10 no pet', 6000, 0, M, M); ratio('10 no aet', 0, 5000, 0, 1_000_000)
# 11: g is 4,442,591, so AET of 2,500 gives 1,777,036.4
check('11 wue', y0('wue'), [1_777_036] * 12, year()); check('11 no aet', y0('wue'), [M] * 12, year(aet=0)); check('11 no g', y0('wue'), [0] * 12, year(sun=0))
# 12
A = summer(800_000, 700_000, 600_000, 700_000); B = summer(500_000, 700_000, 600_000, 700_000); C = summer(500_005, 700_000, 600_000, 700_000)
E = year(aet=M); F = summer(M, 300_001, M, 400_000)
drought('12 ABC', (3000, 625_000), A, B, C, again=0); drought('12 AC', (M, M), A, C, again=0); drought('12 E', (M, M), E, again=0)
drought('12 ABE', (3000, 625_000), A, B, E, again=0); drought('12 ABE blank', (2000, 625_000), A, B, E, again=0, blank=0)
drought('12 BF', (1000, 487_501), B, F, again=0); drought('12 BF dry', (2000, 350_001), B, F, again=0, dry=2); drought('12 ABF', (2000, 625_000), A, B, F, again=0, need=3, blank=0)
# 13
D = year(aet=[1500, M, M] + [2500] * 9)
check('13', lambda r: (r['years'][0]['mai'][:4], r['years'][0]['mai_mean']), ([300_000, 300_000, 500_000, 500_000], 466_667), D)
check('13 again 0', lambda r: (r['years'][0]['mai'][:4], r['years'][0]['mai_mean']), ([300_000, M, M, 500_000], 480_000), D, again=0)
# 14
N = year(ndvi=[300_000] + [M] * 4 + [700_000] * 9)
check('14', lambda r: r['years'][0]['gpp'][:5], [1_573_418, 1_573_418] + [5_398_982] * 3, N)
check('14 again 0', lambda r: r['years'][0]['gpp'][:5], [1_573_418, M, M] + [5_398_982] * 2, N, again=0)
# what is refused, at each end and just beyond
def refused(name, bad, *years, **given): check(name, lambda r: r is None, bad, *years, **given)
for k, lo, hi in (('aet', 0, 100_000), ('pet', 0, 100_000), ('ndvi', -10**6, 10**6), ('sun', -100_000, 2_000_000), ('warm', 180_000, 340_000), ('cold', 180_000, 340_000), ('damp', 0, 10**7), ('press', 40_000, 110_000)):
    n = 12 if k in ('aet', 'pet') else 14
    for v, bad in ((lo, False), (hi, False), (lo - 1, True), (hi + 1, True), (M, False), (M - 1, True), (M + 1, True)):
        for at in (0, n - 1): refused(f'{k} {v} at {at}', bad, year(**{k: [v if i == at else USUAL[k] for i in range(n)]}))
    for d in (-1, 1): refused(f'{k} of {n + d}', True, year(**{k: [USUAL[k]] * (n + d)}))
for v, bad in ((0, False), (255, False), (-1, True), (256, True), (M, False)): refused(f'kind {v}', bad, year(v))
for v, bad in ((1900, False), (2100, False), (1899, True), (2101, True)): refused(f'first {v}', bad, year(), first=v)
for n, bad in ((0, True), (1, False), (100, False), (101, True)): refused(f'{n} years', bad, *[year()] * n)
for k, lo, hi in (('again', 0, 1), ('land', 0, 1), ('months', 1, 12), ('least', 1, 12), ('limit', 0, 10**9), ('dry', 1, 4), ('need', 1, 4), ('blank', 0, 1)):
    for v, bad in ((lo, False), (hi, False), (lo - 1, True), (hi + 1, True)): refused(f'{k} {v}', bad, year(), **{k: v})
for s, bad in (([], True), ([1], False), ([12], False), ([0], True), ([13], True), ([3, 4, 3], True), (list(range(12, 0, -1)), False), (list(range(1, 13)) + [1], True)): refused(f'season {s}', bad, year(), season=s)
# the text itself: what is written, the message and the exit code
def text(name, given, pages, code):
    r = subprocess.run([RUN], input=given, capture_output=True, text=True); got = [p.split('\n')[1].split()[0] for p in r.stdout.split('pixel ')[1:]], r.returncode, bool(r.stderr)
    want.append((name, None, None)); wrong.extend([(name, got, (pages, code))] if got != (pages, code, code != 0) else [])
wrong = []; say = lambda p: ' '.join(map(str, p)); good, bad = say(numbers(2022, [year()])), say(numbers(2022, [year(256)])); short = say(numbers(2022, [year(aet=[2500] * 11)])); R, N = 'return_period', 'refused'
text('nothing', '', [], 0); text('one', good, [R], 0); text('two lines', good + '\n' + good + '\n', [R, R], 0); text('blanks', '\t\r\n ' + good.replace(' ', '\t\r\n '), [R], 0)
text('a good one after a refused one', bad + ' ' + good, [N, R], 0); text('a good one after a short row', short + '\n' + good, [N, R], 0); text('no row at all', f'2022 1 0 1 1 500000 1 1 1 1 7 1 0 0 0 0 0 0 0 0 12 {good}', [N, R], 0)
text('cut', good + ' ' + good[:-3], [R], 2); text('cut at the class', good + ' ' + good.rsplit(' ', 1)[0], [R], 2); text('a comma', good.replace('2500', '2,500', 1), [], 2); text('a decimal point', good + ' 1.0', [R], 2); text('form feed', good + ' \f', [R], 2); text('a form feed after the last digit', good + '\f', [], 2)
text('a length below 0', good + ' ' + good.replace(' 12 2500', ' -1 2500', 1) + ' ' + good, [R], 2); text('a season below 0', good + ' ' + good.replace(' 4 7 8', ' -1 7 8', 1), [R], 2)
text('a length that leads beyond the end', good.replace(' 12 2500', ' 1200 2500', 1), [], 2); text('a length above all numbers', good.replace(' 12 2500', ' 99999999999999999999 2500', 1), [], 2)
many = say(numbers(2022, [year()] * 100)); text('9 pixels of 100 years, over 100,000 numbers', '\n'.join([many] * 9), [R] * 9, 0); text('100,000 years', say(numbers(2022, [year()] * 100_000)) + ' ' + good, [N, R], 0)
missing = say(numbers(2022, [year(kind=M, aet=M)])); out = subprocess.run([RUN], input=missing, capture_output=True, text=True).stdout.split('\n'); want.append(('missing', None, None))
if out[6] != ' '.join(['g'] + ['-1000000000000'] * 14) or out[4] != 'aet -1000000000000': wrong.append(('missing', out[4:7]))
# what holds run.ml and the parts of program.ml that are not total: each byte, each length of the season, many pixels, the message, exceptions
def raw(name, given, right, **o):
    try: r = subprocess.run([RUN], input=given, timeout=20, **{'stdout': subprocess.PIPE, 'stderr': subprocess.PIPE} | o); got = right(r)
    except subprocess.TimeoutExpired: got = 'no end in 20 s'
    want.append((name, None, None)); wrong.extend([] if got is True else [(name, got)])
lines = lambda r: r.stdout.decode().split('\n')
said = lambda used, all: f'the input ends or is no pixel; numbers used, and numbers in the text: {used} {all}\n'.encode()
for b in range(256):
    blank = b in (9, 10, 13, 32); raw(f'byte {b}', good.encode().replace(b' ', bytes([b]), 1), lambda r: (r.returncode, r.stdout.count(b'pixel')) == ((0, 1) if blank else (2, 0)) or r)
for k in range(1, 13):
    for n in (1, 2, 3):       # pixels of 128 to 353 numbers
        raw(f'season of {k}, {n} years', say(numbers(2022, [year(aet=1500)] * n, season=list(range(k, 0, -1)), dry=k, need=k)).encode(),
            lambda r: (r.returncode, lines(r)[1:3], r.stdout.count(b'year ')) == (0, ['return_period 1000', 'intensity 300000'], n) or r)
raw('1500 pixels', '\n'.join(say(numbers(2022, [year(aet=k)])) for k in range(1500)).encode(), lambda r: (r.returncode, [l for l in lines(r) if l[:4] in ('aet ', 'pixe')]) == (0, [l for k in range(1500) for l in (f'pixel {k + 1}', f'aet {365 * k}')]) or 'wrong lines')
raw('1500 refused', b'0 0 0 0 0 0 0 0 0 0 0\n' * 1500, lambda r: (r.returncode, lines(r)[:-1]) == (0, [l for k in range(1500) for l in (f'pixel {k + 1}', 'refused')]) or 'wrong lines')
raw('message', (good + ' 5').encode(), lambda r: r.stderr == said(132, 133) or r.stderr); raw('message for nothing read', b'x', lambda r: r.stderr == said(0, 0) or r.stderr); raw('no message', good.encode(), lambda r: r.stderr == b'' or r.stderr)
with open(os.devnull) as closed: raw('nowhere to write', good.encode(), lambda r: (r.returncode, r.stderr[:9]) == (3, b'no answer') or r, stdout=closed)
with open(os.devnull) as closed: raw('nowhere to write, and no error channel', good.encode(), lambda r: r.returncode == 3 or r, stdout=closed, stderr=None, preexec_fn=lambda: os.close(2))
check('MAI of 10^11', y0('mai'), [10**11] * 12, year(aet=100_000, pet=1)); check('WUE of 7.7 10^9', y0('wue'), [7_712_832_000] * 12, year(aet=1, ndvi=1_000_000))
for n, g in ((941_934, 7_712_818), (941_935, 7_712_827), (941_936, 7_712_832), (10**6, 7_712_832)): growth(f'leaf cap {n}', g, ndvi=n)
asked = [w for w in want if w[1]]
wrong += [(n, got, e) for (n, f, e), r in zip(asked, run(ask)) for got in [f(r) if r is not None or 'refused' in n or e in (True, False) else None] if got != e]
for w in wrong: print('WRONG', *w)
print(f'{len(want)} examples, {len(wrong)} wrong')
raise SystemExit(bool(wrong))
