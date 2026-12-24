"""Compare the Lean calendar with CoRE Stack's local and Earth Engine drought code.

Usage: python check_calendar.py BACKEND_GIT
1. Every day, week and window of 2000 to 2030, and every onset week, against the local weeks.py.
2. The local calendar tests, run on the Lean calendar.
3. The Earth Engine functions, run without Earth Engine: `ee` is a small stand-in below whose images
   record which days they hold. It follows the documented rules that matter here: List.sequence and
   calendarRange include both ends, filterDate excludes its end, day_of_year starts at 1.
Needs `lake build`."""
import ast, collections, datetime as dt, io, json, pathlib, re, subprocess, sys, types, unittest
here = pathlib.Path(__file__).resolve().parent
repo, REV, D = sys.argv[1], 'origin/dev', 'computing/drought/'
FIRST, LAST = 2000, 2030
day = dt.date.fromordinal

def text(path): return subprocess.run(['git', '-C', repo, 'show', f'{REV}:{path}'], capture_output=True, text=True, check=True).stdout
def pick(path, names, env):
    for n in ast.walk(ast.parse(text(path))):
        if isinstance(n, (ast.FunctionDef, ast.ClassDef)) and n.name in names: exec(compile(ast.Module([n], []), path, 'exec'), env)
    return env

config = {t.id: ast.literal_eval(n.value) for n in ast.parse(text(D+'local/config.py')).body if isinstance(n, ast.Assign)
          for t in n.targets if t.id in ('ONSET_FIRST_WEEK', 'SEASON_LAST_WEEK', 'VCI_HISTORY_START', 'WINDOW_WEEKS')}
local = dict(config)
exec(re.sub(r'from computing\.drought\.local\.config import \([^)]*\)', '', text(D+'local/weeks.py')), local)

lean = collections.defaultdict(dict)
for line in subprocess.run([here/'.lake/build/bin/calendar', str(FIRST), str(LAST)], capture_output=True, text=True, check=True).stdout.splitlines():
    kind, *v = line.split(); v = list(map(int, v))
    if kind == 'day': lean[kind][day(v[1])] = (v[0], v[2], v[3], v[4])
    elif kind in ('week', 'window'): lean[kind][v[0], v[1]] = (day(v[2]), day(v[3]))
    elif kind == 'season': lean[kind][v[0]] = v[1:]
    else: lean[kind][v[0], v[1]] = v[2:]

print(f'1. Local calendar, {FIRST} to {LAST}')
days = [day(i) for i in range(dt.date(FIRST, 1, 1).toordinal(), dt.date(LAST, 12, 31).toordinal()+1)]
assert list(lean['day']) == days
print(f"  dates: {sum(lean['day'][d][:3] != (d.year, d.month, d.day) for d in days)} of {len(days)} differ from Python's")
print(f"  week of a day: {sum(lean['day'][d][3] != local['week_of'](d) for d in days)} of {len(days)} differ")
print(f"  first and last day of a week: {sum(v != (local['week_start'](*k), local['week_end'](*k)) for k, v in lean['week'].items())} of {len(lean['week'])} differ")
print(f"  first and last day of a window: {sum(v != local['window_dates'](*k) for k, v in lean['window'].items())} of {len(lean['window'])} differ")
print(f"  window starts for an onset week: {sum(v != list(local['season_window_starts'](o)) for o, v in lean['season'].items())} of {len(lean['season'])} differ")
judges = {k: [s for s in local['season_window_starts'](k[0]) if local['window_dates'](2023, s)[0] <= local['week_start'](2023, k[1]) <= local['window_dates'](2023, s)[1]] for k in lean['windows']}
print(f"  windows that contain a season week: {sum(judges[k] != v for k, v in lean['windows'].items())} of {len(judges)} differ")
plain = lambda d: min((d-dt.date(d.year, 1, 1)).days//7+1, 52)
print(f"  control, weeks of 7 days with no rule for 29 February: {sum(lean['day'][d][3] != plain(d) for d in days)} days differ")

env = dict(unittest=unittest, dt=dt, D=dt.date, week_of=lambda d: lean['day'][d][3], week_start=lambda y, w: lean['week'][y, w][0],
           week_end=lambda y, w: lean['week'][y, w][1], window_dates=lambda y, s: lean['window'][y, s], season_window_starts=lambda o: lean['season'][o])
tests = unittest.defaultTestLoader.loadTestsFromTestCase(pick(D+'local/test_rules.py', {'WeekTests'}, env)['WeekTests'])
r = unittest.TextTestRunner(io.StringIO()).run(tests)
print(f'2. Their calendar tests on the Lean calendar: {r.testsRun} run, {len(r.failures)+len(r.errors)} fail')

# ---- the stand-in for ee
class Number(float):
    for n, f in dict(add=lambda a, b: a+b, subtract=lambda a, b: a-b, multiply=lambda a, b: a*b, divide=lambda a, b: a/b, max=lambda a, b: a if a > b else b,
                     min=lambda a, b: a if a < b else b, eq=lambda a, b: a == b, lt=lambda a, b: a < b, gt=lambda a, b: a > b, gte=lambda a, b: a >= b).items():
        locals()[n] = lambda self, o, f=f: Number(f(float(self), float(o)))
    def format(self): return str(int(self))
class List(list):
    @staticmethod
    def sequence(a, b, step=1): return List(Number(a+i*step) for i in range(int((b-a)//step)+1))
    def map(self, f): return List(map(f, self))
    def zip(self, o): return List(List(p) for p in zip(self, o))
    def get(self, i): return self[int(i)]
    def slice(self, a, b=None): return List(self[a:b])
    def size(self): return Number(len(self))
    def iterate(self, f, x):
        for v in self: x = f(v, x)
        return x
    def add(self, x): return List([*self, x])
    def reduce(self, pct): s = sorted(self); return s[min(len(s)-1, round(pct/100*len(s)))]
    def gt(self, x): return List(float(v) > float(x) for v in self)
    def argmax(self): return List([self.index(max(self))])
class Date:
    def __init__(self, d): self.d = d.d if isinstance(d, Date) else d
    @staticmethod
    def fromYMD(y, m, d): return Date(dt.date(int(y), int(m), int(d)))
    @staticmethod
    def parse(_, s): return Date(dt.date(*map(int, s.split('_'))))
    def advance(self, n, _): assert n == int(n); return Date(self.d+dt.timedelta(days=int(n)))
    def difference(self, o, _): return Number((self.d-o.d).days)
    def get(self, u): return Number(getattr(self.d, u))
    def millis(self): return Number(self.d.toordinal()*86400000)
def doy(d): return d.timetuple().tm_yday
class Image:
    """A sum of images: how often each day is in it, and its value."""
    def __init__(self, days=(), value=0): self.days, self.value, self.props = collections.Counter(days), value, {}
    def set(self, p): self.props = p; return self
    def reduceRegion(self, *a): return types.SimpleNamespace(get=lambda _: Number(self.value))
    def reduceRegions(self, *a): raise Reached
    def __getattr__(self, n):
        if n.startswith('_'): raise AttributeError(n)
        return lambda *a: self
class Reached(Exception): pass
log = []
class Images(list):
    """A collection. Combining the images of a collection of dated ones records the days in `log`."""
    fromImages = staticmethod(lambda x: Images(x))
    def filter(self, f): return Images(i for i in self if f(min(i.days)))
    def filterDate(self, a, b): return self.filter(lambda d: a.d <= d < b.d)
    def sum(self):
        out = Image((), sum(i.value for i in self))
        for i in self: out.days.update(i.days)
        log.append(out); return out
    def mean(self): return self.sum()
    def reduce(self, _): return self.sum()
    def select(self, _): return self
    def map(self, f): return Images(map(f, self))
    def aggregate_array(self, k): return List(min(i.days).strftime('%Y_%m_%d') if k == 'system:index' else i[k] for i in self)
    def toList(self, _): return List(self)
    def size(self): return len(self)
class Feature(dict):
    def __init__(self, x=None): super().__init__(x or {})
    def set(self, k, v): return Feature({**self, k: v})
class Text(str):
    def cat(self, o): return Text(self+o)
    encodeJSON = staticmethod(lambda n: Text(int(n)))
FIELDS = dict(year=lambda d: d.year, day_of_year=doy)
def in_range(a, b=None, field='day_of_year'): return lambda d: int(a) <= FIELDS[field](d) <= int(a if b is None else b)
ee = types.SimpleNamespace(Number=Number, List=List, Array=List, Date=Date, Image=lambda x: x, ImageCollection=Images, Feature=Feature, String=Text,
    FeatureCollection=lambda x: x, Filter=types.SimpleNamespace(calendarRange=in_range), Reducer=collections.defaultdict(lambda: None),
    Algorithms=types.SimpleNamespace(If=lambda c, a, b: a if c else b))
ee.Reducer = types.SimpleNamespace(sum=lambda: None, mean=lambda: None, stdDev=lambda: None, min=lambda: None, max=lambda: None, percentile=lambda p: p[0])

NAMES = {'get_day_of_year', 'concat', 'date2str', 'on_set', 'get_monsoon_cessation_date', 'get_week_start_dates', 'get_rainfall_deviation', 'get_spi',
         'get_weekly_deviation_for_dry_spell', 'get_monthly_dry_spell', 'get_monthly_vci', 'calculate_weight', 'get_monthly_mai', 'get_weekly_labels'}
def theirs(year, first=None, rain=lambda d: 0):
    """Their functions for one season. Daily rain starts in year `first`, 8-day images carry their first day."""
    first = first or year-1
    every = [day(i) for i in range(dt.date(first, 1, 1).toordinal(), dt.date(year, 12, 31).toordinal()+1)]
    eight = Images(Image([d]) for d in every if doy(d) % 8 == 1)
    return pick(D+'generate_layers.py', NAMES, dict(ee=ee, chirps=Images(Image([d], rain(d)) for d in every), chirps_available_from_year=first,
        modis=eight, modis_ndvi=eight, modis_ndwi=eight, modis_available_from_year=first, modis_scale=500, current_year=year, year=year, rename_column=None))
def read(env, name, start, *more):
    """The days that the function adds up for the window from `start`, in the season's year and in the year before."""
    log.clear()
    try: env[name](Date(start), Image(), *more)
    except Reached: pass
    return [max(([d for d in i.days if d.year == y] for i in log), key=len) for y in (start.year, start.year-1)]
show = lambda ds: f'{min(ds)} to {max(ds)}, {len(ds)} days'

print('3. Earth Engine code')
for start in (dt.date(2023, 6, 12), dt.date(2024, 6, 12)):
    env = theirs(start.year); print(f'  season with onset {start}')
    for name, more in (('get_rainfall_deviation', [28]), ('get_spi', [])):
        a, b = read(env, name, start, *more); print(f'    {name}: {show(a)}; past year {show(b)}')
    weeks = []
    env['get_weekly_deviation_for_dry_spell'] = lambda a, b, _: weeks.append(len(List.sequence(a, b))) or types.SimpleNamespace(aggregate_array=lambda _: List())
    env['dry_spell_label'] = None; env['get_monthly_dry_spell'](Date(start), Images())
    print(f'    get_monthly_dry_spell: weeks of {weeks} days, {sum(weeks)} in all')
    starts = [x.d for x in env['get_week_start_dates'](Date(start), env['get_monsoon_cessation_date']())]
    w = lean['day'][start][3]; win = lean['season'][w]; y = start.year
    print(f'    Earth Engine: {len(starts)} weeks and windows, starting {starts[0]} to {starts[-1]}; the last one reads to {starts[-1]+dt.timedelta(days=28)}')
    print(f"    local: onset week {w}, {43-w+1} weeks starting {lean['week'][y, w][0]} to {lean['week'][y, 43][0]}, {len(win)} windows, the last one {lean['window'][y, win[-1]][0]} to {lean['window'][y, win[-1]][1]}")

print('  windows that judge each week, onset 2023-06-12')
env = theirs(2023); starts = env['get_week_start_dates'](Date(dt.date(2023, 6, 12)), env['get_monsoon_cessation_date']())
class Asked(dict):
    def get(self, k): self[k] = 1; return Number(0)
    def set(self, *a): return self
counts = []
for s in starts:
    f = Asked(); env['get_weekly_labels'](s, starts[0], types.SimpleNamespace(map=lambda g: g(f))); counts.append(len(f))
print(f"    Earth Engine {counts}\n    local        {[len(lean['windows'][24, w]) for w in range(24, 44)]}")

print('  8-day images for the local window of week 27 of 2023, 2023-07-02 to 2023-07-29')
start, end = lean['window'][2023, 27]; got = {}; weight = env['calculate_weight']
def recorded(d, a, b): got[Date(d).d] = float(weight(d, a, b)); return Number(got[Date(d).d])
env['calculate_weight'] = recorded; read(env, 'get_monthly_mai', start, Image()); want = local['mai_weights'](start, end)
for d in sorted({*got, *want}): print(f'    ET image of {d} to {d+dt.timedelta(days=7)}: Earth Engine {got.get(d, 0):.3f}, local {want.get(d, 0):.3f}')
a, _ = read(env, 'get_monthly_vci', start, Image())
print(f"    VCI images: Earth Engine {sorted(map(str, a))}, local {[str(d) for d in local['vci_composites'](start, end)]}")
days = range(127, 305)
print(f'    {sum((s+28)%8 == 1 for s in days)} of the {len(days)} window starts from year day 127 to 304 take one more VCI image because day 29 is read')
print('  the example in the comment of get_monthly_mai, window 2 to 26 July 2023: the comment gives 2/8 for the image of 4 July and 6/8 for 28 July')
print('    calculate_weight gives '+' and '.join(f'{weight(Date(dt.date(2023, 7, d)), Number(183), Number(207))*8:.0f}/8' for d in (4, 28)))

print('  onset search')
def onset(year, rain):
    env = theirs(year, rain=rain); log.clear()
    return env['on_set'](None, env['chirps'], 7, year-1, 'precipitation', 75).d
onset(2023, lambda d: 1)
weekly = [sorted(doy(d) for d in i.days if d.year == 2023) for i in log[:52]]
twice = sum(c > 1 for c in collections.Counter(d for w in weekly for d in w).values())
print(f'    "weekly" totals: {len(weekly)}, year days {weekly[0][0]}-{weekly[0][-1]}, {weekly[1][0]}-{weekly[1][-1]}, {weekly[2][0]}-{weekly[2][-1]} ... {weekly[-1][0]}-{weekly[-1][-1]}; {twice} days are in two of them')
for year in (2023, 2024):
    # Heavy rain the year before makes the search choose the week from year day 155.
    first = dt.date(year, 1, 1)+dt.timedelta(days=154); got = []
    for k in range(8):
        jump = first+dt.timedelta(days=k)
        got.append(f'{jump:%-d %b}: {onset(year, lambda d: 1e6 if d.year < year and 155 <= doy(d) <= 160 else float(d.year == year and d >= jump)):%-d %b}')
    print(f'    {year}, first rainy day and the onset found: '+', '.join(got))
early = [dt.date(y, 1, 1)+dt.timedelta(days=126) for y in (2023, 2024)]
print(f"    first week searched: {early[0]} and {early[1]}; local week 19: {lean['week'][2023, 19][0]} and {lean['week'][2024, 19][0]}")

print('4. An Earth Engine layer kept in their repository (Bhavnagar, 2017 to 2022)')
rows = [f['properties'] for f in json.loads(text('docs/challenges/core_stack_innovation_2025/data/drought_Gujarat_Bhavnagar_Bhavnagar.geojson'))['features']]
n = bad = 0; seen = {}
for p in rows:
    for y in range(2017, 2023):
        o = dt.date(*map(int, p[f'm_ons_{y}'].split('-'))); seen[y] = o; n += 1
        want = {d.d for d in theirs(y)['get_week_start_dates'](Date(o), Date(dt.date(y, 10, 31)))} if (y, o) not in seen else seen[y, o]
        seen[y, o] = want
        have = {dt.date(2000+int(m[1]), int(m[2]), int(m[3])) for k in p for m in [re.fullmatch(r'rd(\d\d)-(\d+)-(\d+)', k)] if m and int(m[1]) == y-2000}
        bad += have != want or p[f't_wks_{y}'] != len(want)
print(f'    window dates and week counts differ from the ones above in {bad} of {n} seasons')
print('    onset and last window start: '+', '.join(f'{o} and {max(seen[y, o])}' for y, o in seen.items() if isinstance(y, int)))
print('    days from 1 January to onset, modulo 7: '+', '.join(str((o-dt.date(y, 1, 1)).days % 7) for y, o in seen.items() if isinstance(y, int)))
