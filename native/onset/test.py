"""Made-up rain: known answers with a value on each limit, and 500 inputs against second.py. usage: test.py [PROGRAM FOLDER]"""
import random
from collections import Counter
from data import *
import second
PROGRAM = pathlib.Path(sys.argv[1]) if sys.argv[1:] else OUT / 'run'; FOLDER = pathlib.Path(sys.argv[2]) if sys.argv[2:] else OUT
def made(years, row=800, down=1, across=1, first=None, col=5000):
    """Dry everywhere, but for a Kerala date on day 15, 22 May, of each year."""
    n = (down + 20) * (across + 20); last = 1980 + years; r = dict(part=(row, col, down, across), last=last, first_season=first or last)
    r['rain'] = [np.zeros(n, int) for _ in range(117 * years)]; r['rain_days'] = [1000 * d.year + d.timetuple().tm_yday for y in range(1981, last + 1) for d in second.days_of(y)]
    r['station_days'] = list(r['rain_days']); r['stations'] = [np.zeros(12, int) for _ in range(117 * years)]
    for y in range(years):
        for d in 14, 15: r['stations'][117 * y + d][:6] = 15_000
    return r
def wet(r, y, *days, v=500):
    for d in days: r['rain'][117 * y + d][:] = v
def known():
    """Pairs of a name, a task, and what has to come out of the last season: some fields, or the number of a refusal."""
    out = []
    def case(name, r, want, cells=(0,)): out.append((name, (r, [list(cells)]), want))
    def kerala(name, days, count, v, want):
        r = made(2); 
        for d in 14, 15: r['stations'][117 + d][:] = 0
        for d in days: r['stations'][117 + d][:count] = v
        case(name, r, want)
    kerala('22 May, with 21 May', (14, 15), 6, 15_000, dict(kerala=142)); kerala('21 May is too early', (13, 14, 40, 41), 6, 15_000, dict(kerala=168))
    kerala('20 and 21 May, then 22 May', (13, 14, 15), 6, 15_000, dict(kerala=142)); kerala('31 August', (115, 116), 6, 15_000, dict(kerala=243, day=243, mark=FALLBACK))
    kerala('no second day', (116,), 6, 15_000, KERALA); kerala('five stations', (14, 15), 5, 15_000, KERALA); kerala('under 15 mm', (14, 15), 12, 14_999, KERALA)
    kerala('not in a row', (15, 17, 19), 12, 90_000, KERALA)
    # Row 800 has its centre south of 10 degrees north, and row 799 a fortieth of a degree north of it: a day later.
    for row, day in (800, 142), (799, 143), (790, 143), (789, 144), (400, 182), (2789, 142): 
        r = made(2, row); [wet(r, y, *range(117)) for y in (0, 1)]; case(f'row {row}', r, dict(day=day, mark=RAIN))
    r = made(2, 10); case('79 days to the first row', r, dict(day=221, mark=FALLBACK, week=32))
    def cell(name, *days, v=500, less=0, want=None):
        r = made(2); wet(r, 0, 14, 15); wet(r, 1, *days, v=v); r['rain'][117 + days[-1]][220] -= less; case(name, r, want)
    cell('0.5 mm', 20, 21, want=dict(day=148, mark=RAIN, week=22)); cell('a micrometre less in the box', 20, 21, less=1, want=dict(day=142, mark=FALLBACK))
    cell('the first day before the earliest', 14, 15, want=dict(day=142, mark=RAIN)); cell('the second too', 13, 14, want=dict(mark=FALLBACK))
    cell('31 August for rain', 115, 116, want=dict(day=243, mark=RAIN, week=35)); cell('a pair in three days', 20, 22, 23, want=dict(day=150, mark=RAIN))
    # Last day of a week, first of the next. 28 May is day 21.
    cell('week 21', 19, 20, want=dict(day=147, week=21)); cell('week 22', 20, 21, want=dict(day=148, week=22))
    # The usual lag less 5 days. Lags of 20, and of 20 and 21, and of 20, 21 and 40.
    def usual(name, lags, want):
        r = made(len(lags) + 1)
        for y, l in enumerate(lags): wet(r, y, 14 + l, 15 + l)
        wet(r, len(lags), *range(117)); case(name, r, want)
    leap = lambda n: 1 if (1981 + n) % 4 == 0 else 0
    for name, lags, more in ('a year', [20], 15), ('two years', [20, 22], 16), ('half a day', [21, 20], 16), ('three years', [40, 20, 21], 16), ('four years', [40, 21, 20, 22], 17), ('a lag of 5', [5], 0), ('a lag of 6', [6], 1), ('a lag of 4', [4], 0), ('101 days', [101], 96):
        usual(f'usual lag, {name}', lags, dict(day=142 + leap(len(lags)) + more, mark=RAIN))
    # Half of the pixels. The rain of the second cell comes from the column that only its box has.
    def half(name, cells, want):
        r = made(2, across=2); wet(r, 0, *range(117)); wet(r, 1, *range(20, 117)); w = 22
        for d in 15, 14: r['rain'][117 + d].reshape(21, w)[0, 21] = 220_500
        case(name, r, want, cells)
    half('half', [0, 0, 1, 1], dict(day=142, on=2, dry=0)); half('less than half', [0, 0, 1], dict(day=148, on=2)); half('one of one', [1], dict(day=142, on=1))
    r = made(2, across=2); wet(r, 0, 14, 15); r['rain'][117 + 14].reshape(21, 22)[0, 21] = r['rain'][117 + 15].reshape(21, 22)[0, 21] = 220_500
    case('rain and fallback on one day', r, dict(day=142, mark=BOTH, on=3, on_dry=2, dry=2), [0, 1, 0])
    def bad(name, want, cells=(0,), **k):
        r = made(2); f = k.pop('do', None); r.update(k); f and f(r); case(name, r, want, cells)
    bad('no year before', YEARS, first_season=1981); bad('no season', YEARS, first_season=1983); bad('no rows', PLACE, part=(10, 10, 0, 1))
    for name, *p in ('row 9', 9, 10), ('beyond the south pole', 2790, 10), ('column 9', 10, 9), ('column 7190', 10, 7190): bad(name, PLACE, part=(*p, 1, 1))
    bad('row 2789 and column 7189', dict(day=142), part=(2789, 7189, 1, 1)); bad('row and column 10', dict(day=221), part=(10, 10, 1, 1))
    bad('a day less', IMAGES, do=lambda r: r['rain'].pop()); bad('a day of stations more', IMAGES, do=lambda r: r['stations'].append(np.zeros(12, int)))
    def short(r): r['rain'][7] = r['rain'][7][1:]
    def eleven(r): r['stations'][233] = r['stations'][233][1:]
    bad('a cell less', IMAGES, do=short); bad('eleven stations', IMAGES, do=eleven)
    for k in 'rain', 'stations':
        for v in -1, 2_000_001, 2_000_000: bad(f'{k} of {v}', VALUES if v != 2_000_000 else dict(kerala=142), do=lambda r: r[k][233].__setitem__(-1, v))
    for k in 'rain_days', 'station_days':
        def off(r, by=1000): r[k] = [d + by for d in r[k]]
        bad(f'{k} a year late', DATES, do=off); bad(f'{k} a day late', DATES, do=lambda r: off(r, 1)); bad(f'{k}: the last day is another', DATES, do=lambda r: r[k].__setitem__(-1, r[k][-1] + 1))
        bad(f'{k}: too few', DATES, do=lambda r: r[k].pop())
    bad('no pixels', PIXELS, []); bad('no cell', PIXELS, [0, -1]); bad('a cell beyond', PIXELS, [0, 1])
    def dateless(r): r['stations'][14][:] = 0
    bad('no date in the first year', KERALA, do=dateless); bad('100,001 pixels', PIXELS, [0] * 100_001); bad('100,000 pixels', dict(on=100_000), [0] * 100_000)
    return out
def random_input(g):
    years = g.randint(2, 7); down, across = g.randint(1, 3), g.randint(1, 3); row = g.choice([800, 799, 790, 780, 725, 600, 400, 40, g.randrange(10, 2780)]); r = made(years, row, down, across, g.randint(1982, 1980 + years))
    H, W = down + 20, across + 20; p = g.choice([.02, .4, .8]); late = g.random() < .15
    for y in range(years):
        q = g.choice([.2, .6])
        for d in range(117):
            k = 117 * y + d; r['stations'][k][:] = [g.choice([14_999, 0]) for _ in range(12)]
            ok = g.random() < (q if not late or d > 85 else 0); s = g.sample(range(12), 6 if ok else 5); r['stations'][k][s] = 15_000
            if g.random() < p:
                a = r['rain'][k].reshape(H, W); a[:] = 500 if g.random() < .5 else 0
                if g.random() < .7: a[g.choice([0, H - 1, 10]), g.choice([0, W - 1, 10])] += g.choice([-a[0, 0], 220_500, 110_000, 1])
        # Rain for the box of one corner cell only, on the day on which the other cells fall back.
        k = second.kerala(1981 + y, [s.tolist() for s in r['stations'][117 * y:117 * y + 117]])
        if k and g.random() < .5:
            d = (k - second.days_of(1981 + y)[0]).days + max(0, (1599 - 2 * row + 19) // 20)
            for e in d - 1, d:
                if e <= 116: r['rain'][117 * y + e].reshape(H, W)[0, W - 1] = 220_500
    return r, [[g.randrange(down * across) for _ in range(g.randint(1, 6))] for _ in range(3)]
if __name__ == '__main__':
    cases = known(); got = answers([t for _, t, _ in cases], 'known', PROGRAM, FOLDER); bad = 0
    for (name, _, want), a in zip(cases, got):
        if not (a == want if isinstance(want, int) else isinstance(a, list) and all(a[-1][k] == v for k, v in want.items())): bad += 1; print('WRONG', name, want, a)
    if bad: sys.exit(1)
    assert len(got) == len(cases); assert {w for _, _, w in cases if isinstance(w, int)} == set(range(1, 8)); print(f'{len(cases) - bad} of {len(cases)} known answers')
    g = random.Random(3); tasks = [random_input(g) for _ in range(500)]; got = answers(tasks, 'random', PROGRAM, FOLDER); at = 0; seen = Counter()
    for r, cells in tasks:
        for want, mine in zip(second.watersheds(r, cells), cells):
            a = got[at]; at += 1
            if a != (KERALA if want is None else want): bad += 1; bad < 6 and print('WRONG', r['part'], want, a)
            if want is None: seen['no Kerala date'] += 1; continue
            for s in want:
                seen[('', 'rain', 'rain and fallback', 'fallback')[s['mark']]] += 1; seen['31 August'] += s['day'] == 243 + (s['year'] % 4 == 0); seen['on the Kerala date'] += s['day'] == s['kerala']
                seen['some pixels without rain'] += 0 < s['dry'] < len(mine); seen['leap year'] += s['year'] % 4 == 0
    print(dict(seen)); assert at == len(got) and len(seen) == 8 and min(seen.values()) >= 20
    print('no difference' if not bad else f'{bad} WRONG'); sys.exit(bool(bad))
