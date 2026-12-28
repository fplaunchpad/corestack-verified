"""The runs behind ../faults.md. CoRE Stack's own functions on a stand-in for Earth Engine. Run with .tools/venv/bin/python, a few seconds."""
import calendar
import contextlib
import datetime as dt
import io

import numpy as np

import project as p
from rule import pixel

CLASS = ['resistance_class', 'resilience_class']


def quiet(f, *a, **k):
    with contextlib.redirect_stdout(io.StringIO()): return f(*a, **k)


def fires(days, end=2024, green=lambda y, m, i: 0.5, months=(12,), start=None):
    """days: for each pixel a list of (date, raw MaxFRP). Returns the z-scores and the two class images."""
    n = len(days); p.reset(n)
    dates = sorted({d for x in days for d, _ in x} | {f'{y}-07-02' for y in range(2004, end + 1)})
    p.DATA['MODIS/061/MOD14A1'] = [p.on(p.Image.of('MaxFRP', [dict(x).get(d, 0) for x in days]), *map(int, d.split('-'))) for d in dates]
    quiet(p.fire_index.fire_index, 1, end_year=end)
    p.period(np.full(n, 2004) if start is None else np.array(start), np.full(n, end), end)
    for y in range(2004, end + 3):
        for m in months:
            if (y, m) >= (2004, 7) and (y, m) <= (min(end + 2, 2026), 6): p.scene([green(y, m, i) for i in range(n)], True, y, m, 10)
    yearly = p.fire.forest_fire_sensitivity(1, end_year=end)[1] if end < 2025 else None
    return p.DATA[p.FIRE], yearly and p.DATA[yearly]


def show(image, name, i): v, m = p.band(image, name); return f'{v[i]:.2f}' if m[i] and v[i] % 1 else str(int(v[i])) if m[i] else '-'


print('1. A forest burns on one day, loses 60% of its greenness, and has it back after a year. Clear images every month from October to May')
day = ['2014-10-01', '2014-12-20', '2015-02-15', '2015-03-15', '2015-04-15']
def after(y, m, i):
    b = dt.date.fromisoformat(day[i]); k = (y - b.year) * 12 + m - b.month + (10 < b.day and -1)
    return 0.5 if k < 0 or k > 12 else 0.2 + 0.3 * k / 12 if k > 5 else 0.2
_, c = fires([[(d, 3000)] for d in day], green=after, months=(10, 11, 12, 1, 2, 3, 4, 5))
print('day of the fire   year   resistance class   resilience class')
for i, d in enumerate(day): print(f'{d}        2014   {show(c, CLASS[0] + "_2014", i):18} {show(c, CLASS[1] + "_2014", i)}')

print('\n2. A forest with a fire of the same strength in k of the 21 years. Greenness 0.50 in years without fire, 0.35 with fire')
kinds = [3, 7, 10, 11, 15]
burnt = [set(2004 + int(j * 21 / k) for j in range(k)) for k in kinds]
z, c = fires([[(f'{y}-12-01', 1000) for y in sorted(b)] for b in burnt], green=lambda y, m, i: 0.35 if y in burnt[i] else 0.5)
print('years with fire   z with   z without   class of the fire years   mean of the years that count as normal')
for i, b in enumerate(burnt):
    y = min(b); n = next(v for v in range(2004, 2025) if v not in b)
    r = pixel([1000 * (v in b) for v in range(2004, 2025)], [1] * 21, [350000 if v in b else 500000 for v in range(2004, 2025)] + [500000])
    print(f'{len(b):15}   {show(z, f"zScore_{y}", i):6}   {show(z, f"zScore_{n}", i):9}   {show(c, f"{CLASS[0]}_{y}", i):23}   {r["base"] / 1e6:.2f} (from the rule)')

print('\n3. A weak and a strong fire. The weak one is in the baseline')
z, c = fires([[('2010-12-01', 3000), ('2015-12-01', 400), ('2018-12-01', 400)]], green=lambda y, m, i: 0.3 if y in (2010, 2015, 2018) else 0.5)
for y in (2010, 2015, 2018): print(y, 'z', show(z, f'zScore_{y}', 0), 'class', show(c, f'{CLASS[0]}_{y}', 0))

print('\n4. A forest that burns for the first time in 2025, and one that had a small fire in 2010 too. End year 2025')
z, _ = fires([[('2025-12-01', 5000)], [('2010-12-01', 400), ('2025-12-01', 5000)]], end=2025)
for i in (0, 1): print('FRP in 2025', show(z, 'FRP_2025', i), ' z in 2025', show(z, 'zScore_2025', i))

print('\n5. Forest that is cut in July 2023: the classes of an earlier fire, by end year')
for end in (2024, 2025):
    p.reset(1)
    on = lambda y: [y < 2023]
    asset = p.trees({y: on(y) for y in range(2003, 2023)}, {y: on(y) for y in range(2015, end + 1)}, {y: on(y) for y in range(2017, end + 1)}, end)
    print('end year', end, {k: show(p.DATA[asset], k, 0) for k in ('length', 'start_year', 'end_year')})

print('\n6. Years that the maps call trees, out of 2004 to 2024, and the forest period')
for name, years in (('one year in five', {2004, 2009, 2014, 2019, 2024}), ('planted in 2015', set(range(2015, 2025))), ('only 2024', {2024})):
    p.reset(1)
    glc = {y: [y in years] for y in range(2003, 2023)}          # a calendar map also gives the crop year before it
    asset = p.trees(glc, {y: [y in years] for y in range(2015, 2025)}, {y: [y in years] for y in range(2017, 2025)}, 2024)
    print(f'{name:18}', {k: show(p.DATA[asset], k, 0) for k in ('length', 'start_year', 'end_year')})

print('\n7. Evapotranspiration of 4 mm on every day, as a total of the month, mm')
d = p.load('computing.hazards.generate_spei.download_base_datasets')
class Label(str): getInfo = lambda self: self
p.Date.format = lambda self, f: Label(f'{self.d:%Y%m}')
p.reset(1)
for y in range(2004, 2025):
    for k in range(46):
        t = dt.date(y, 1, 1) + dt.timedelta(days=8 * k); long = min(8, (dt.date(y + 1, 1, 1) - t).days)
        p.DATA.setdefault('PET', []).append(p.on(p.Image.of('PET', [40 * long]), t.year, t.month, t.day))
pet = lambda y, m: p.band(d.make_modis_pet_image(p.ImageCollection('PET'), None, p.Date(f'{y}-{m:02d}-01'), 'monthly')[0], 'PET')[0][0]
print('month  ' + ''.join(f'{calendar.month_abbr[m]:>5}' for m in range(1, 13)))
print('right  ' + ''.join(f'{4 * calendar.monthrange(2023, m)[1]:5}' for m in range(1, 13)))
for y in (2023, 2024): print(f'{y}   ' + ''.join(f'{pet(y, m):5.0f}' for m in range(1, 13)))
print('same as 2024 in every leap year:', all(pet(y, m) == pet(2024, m) for y in range(2004, 2025, 4) for m in range(1, 13)),
      ' same as 2023 in every other:', all(pet(y, m) == pet(2023, m) for y in range(2004, 2025) if y % 4 for m in range(1, 13)))
