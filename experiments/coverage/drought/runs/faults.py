"""The runs behind ../faults.md on made-up input: python faults.py. Needs numpy, rasterio, shapely and pandas."""
import datetime as dt, pathlib, tempfile, types
import numpy as np
from fractions import Fraction as F
import project, rule_1 as A, rule_2 as R


def whole_percent():
    print('1. VCI and MAI in whole percent in the 500 m layer')
    V, M, L, U, W = (project.local(n) for n in ('vegetation', 'moisture', 'classify', 'rules', 'rainfall')); S = project.local('weeks')
    out = {}
    V.load_grid = lambda p: types.SimpleNamespace(transform=None, crs=None); V.window_transform = lambda *a: None; V.vci_file = lambda *a: None; V.window_max_file = lambda p, y: y
    V.write_stack = lambda path, data, t, crs, names, *a: out.update(zip(names, data))
    for true, et, sown in ((39.6, 45, 80), (59.7, 60, 100), (50, 75.3, 100), (39.4, 45, 80)):
        index = {2000: 0., 2001: 10_000.}                             # lowest and highest of the history; the season lies at `true` percent
        V._read_band = lambda y, name: np.full((1, 1), 0. if 'fallback' in name else index.get(y, true * 100), np.float32)
        V.season_vci(types.SimpleNamespace(region_key='x'), 2023, None); stored = out['vci_w25'][0, 0]
        M._read = lambda p, s, suffix, w: np.full((1, 1), et * 10 if suffix == 'ET' else 1000, np.int16)
        m = M.block_mai(types.SimpleNamespace(), 2023, types.SimpleNamespace(height=1, width=1))[6, 0, 0]
        cls = lambda a, b: int(L.window_classes(np.full((1, 1), 21.), np.ones((22, 1, 1)), np.full((22, 1, 1), float(a)), np.full((22, 1, 1), float(b)), np.full((1, 1), float(sown)))[6, 0, 0])
        print(f'   VCI {true} stored {stored}, MAI {et} stored {m}, area sown {sown}: class {cls(stored, m)}, with the values not rounded {cls(true, et)}')


def late_tile():
    print('2. A tile that is late for all composites of the year so far')
    D = project.local('download'); real = D.dt
    for late, name in (((25, 7), 'tile h25v07 is late in both composites'), (None, 'the same tile is late in the second only')):
        D.dt = types.SimpleNamespace(date=type('d', (real.date,), {'today': staticmethod(lambda: real.date(2026, 5, 20))}), timedelta=real.timedelta, datetime=real.datetime)
        with tempfile.TemporaryDirectory() as f:
            tiles = [(24, 7), (25, 6), (25, 7)]; entry = lambda doy, t: dict(title=f'MOD09A1.A2026{doy}.h{t[0]:02d}v{t[1]:02d}.061.2026140000000', links=[dict(href='https://x/a.hdf')])
            got = [entry(121, t) for t in tiles if t != late] + [entry(129, t) for t in tiles if t != (25, 7)]
            D.load_modis_grid = lambda *a, **k: types.SimpleNamespace(tiles=tiles, transform=[0] * 6, width=1, height=1, mask=None); D.cmr_search = lambda *a: got; done = []
            def process(spec, day, granules, missing, grid, folder, *a):
                done.append((day, sorted(granules), missing))
                for s in spec['layers']: p = D.layer_path(folder, spec['short_name'], day, s); p.parent.mkdir(parents=True, exist_ok=True); p.touch()
            D.process_composite = process; args = types.SimpleNamespace(mod09a1_start_year=2026, end_year=2026, dry_run=False, boundary=None, workers=1, keep_raw=False)
            D.SINUSOIDAL = types.SimpleNamespace(to_proj4=lambda: ''); D.run_modis('mod09a1', pathlib.Path(f), None, None, args)
            first = [(str(d), t, m) for d, t, m in done]; done.clear()
            got = [entry(doy, t) for doy in (121, 129) for t in tiles]; D.run_modis('mod09a1', pathlib.Path(f), None, None, args)
            print(f'   {name}\n      first run writes', first or 'nothing', '\n      after the tile is out, the next run writes', [(str(d), t) for d, t, _ in done] or 'nothing', '; partial in the manifest:', D.read_json(pathlib.Path(f) / 'mod09a1/manifest.json')['partial'])
    D.dt = real


def zone():
    print('3. The onset on Earth Engine')
    import shapely
    def run(box, rain, season=1982):
        days = project.Days([project.Day(rain(y, d), dt.date(y, 1, 1) + dt.timedelta(days=d - 1)) for y in (1981, 1982) for d in range(1, 366)])
        (f,) = project.inner(['get_monsoon_on_set_date'], ee=project.stand_in(), chirps=days); return f(season, project.Feature(shapely.box(*box))).d
    print('   1981 makes week 22 the week of the onset, from 4 June. The rain of 1982 begins on')
    for t in (155, 156, 158, 160, 161, 170):
        rain = lambda y, d: (11_000 if 154 <= d <= 161 else 10_000 if 161 < d <= 300 else 0) if y == 1981 else 10 if t <= d <= 300 else 0
        print(f'      {dt.date(1982, 1, 1) + dt.timedelta(days=t - 1)}: onset {run((77, 28, 78, 29), rain)}')
    try: A.zone([[[(F(92), F(11)), (F(93), F(11)), (F(93), F(12)), (F(92), F(12))]]])
    except A.Refused as e: print('   South Andaman, 92 to 93 E, 11 to 12 N: area in the five boxes 0, the rule refuses:', e)
    used = []; ee = project.stand_in(); keep = ee.Reducer.percentile; ee.Reducer.percentile = lambda p: used.append(p) or keep(p)
    days = project.Days([project.Day(1 + d % 7, dt.date(y, 1, 1) + dt.timedelta(days=d)) for y in (1981, 1982) for d in range(365)]); (f,) = project.inner(['get_monsoon_on_set_date'], ee=ee, chirps=days)
    f(1982, project.Feature(shapely.box(92, 11, 93, 12))); f(1982, project.Feature(shapely.box(77, 12, 78, 13))); print('   percentile that the code takes there, and in Tamil Nadu:', used)


def script():
    print('4. The older script for the causes'); import pandas as pd
    X = project.script(); g = pd.DataFrame(dict(uid=['a', 'b'])); row = lambda uid, v: dict(uid=uid, percent_of_area_cropped_kharif_2020=90., **{f'{n}_2020-7-{k}': x for k in range(4) for n, x in v.items()}, dryspell_length_2020=7)
    o = X.calculation_df(2020, pd.DataFrame([row('no values', dict(vci=np.nan, mai=np.nan, spi=np.nan, dryspell=0, meteorological_drought=0)), row('b', dict(vci=80., mai=80., spi=1.2, dryspell=1, meteorological_drought=1))]), pd.DataFrame(dict(uid=['no values', 'b'])))
    for _, r in o.iterrows(): print(f"   {r['uid']}: VCI {r['vci_2020_mode']} of 3, MAI {r['mai_2020_mode']} of 3, SPI {r['spi_2020_mode']} of 8 (the last is the driest); dry spells {r['drySpells_2020']}")


def small():
    print('5. Smaller things'); W = project.local('mws'); C = project.local('classify')
    for lab in ([1] + [0] * 15, [2, 1] + [0] * 14, [3] + [0] * 15):
        l = np.array([[255] * 9 + lab]).T.astype(np.uint8); rain = dict(onset_week=np.array([28.]), onset_day=np.array([190.]), longest_dry_spell=np.zeros(1), dry_spell_weeks=np.zeros(1))
        cols = {k: v for k, _, v in W.layer_columns(2023, rain, l, np.zeros((10, 1), np.uint8), np.ones(1), np.ones(1))}; print(f'   16 weeks with a sum of {sum(lab)}: mean {sum(lab) / 16}, given {cols["intensity_of_drought_2023_at_threshold_0"][0]}')
    from shapely.geometry import box; from rasterio.transform import Affine
    m, p = W.mws_pixels([box(0, 0, 3, 3), box(1, 1, 5, 5), box(0, 0, 3, 3)], Affine(1, 0, 0, 0, -1, 5), (5, 5)); print('   three outlines of 9, 16 and 9 pixels, the first and the last the same: pixels given', np.bincount(m, minlength=3).tolist())
    R_ = 6371007.181; from math import radians, cos, sin
    for lon, lat in ((68.5, 23.5), (77, 8.5), (77, 34), (97, 28)):
        ground = []
        for t in np.linspace(0, 2 * np.pi, 720, False):
            y = R_ * radians(lat) + 10_000 * sin(t); x = R_ * radians(lon) * cos(radians(lat)) + 10_000 * cos(t); a = y / R_; b = x / R_ / cos(a); ground.append(np.hypot((a - radians(lat)), (b - radians(lon)) * cos(radians(lat))) * R_)
        print(f'   10 km on the plane of MODIS at {lon} E, {lat} N: {min(ground) / 1000:.1f} to {max(ground) / 1000:.1f} km on the ground')


if __name__ == '__main__': whole_percent(); late_tile(); zone(); script(); small()
