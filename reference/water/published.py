"""The published water bodies of Chintamani, and CoRE Stack's own functions, against second.py.

usage: published.py CHECKOUT LAYER.json DATA_DIR [COUNT]        DATA_DIR is filled by inputs.py

1. The bodies: areas, extents, shares and size classes from the pixels against the layer.
2. The watersheds: the project's functions run on the layer, against both entries of second.py.
3. COUNT made-up layers with missing values, through the project's functions and `layer`.
4. The extent of COUNT made-up bodies, from the two versions of the project that run here.

The functions are read out of the checkout and run as they are; nothing of them is copied here. The
sheets are caught where they would be written. Rounding to 0.01 ha is switched off, and once more
left on to show what it does. Every number may differ by a bound that is worked out from the rounding
of its own inputs, and not more. Anything beyond needs one of the explanations named in the output,
and each explanation is itself checked. Exits with 1 if something is left.
"""
import ast, json, logging, math, pathlib, random, re, sys
import pandas as pd
import cases, second

HA = 10 ** 8        # cm2
YEARS = range(2017, 2026)
LABELS = {'0-500': 0, '500-1000': 1, '1000-5000': 2, '5000 and above': 3}
SEASONS = ('kharif', 'rabi', 'zaid')
bad = []


def say(good, text):
    print(('' if good else 'NOT EXPLAINED: ') + text)
    if not good: bad.append(text)


# The project's functions

class Project:
    def __init__(self, checkout):
        c = pathlib.Path(checkout); self.sheets = {}
        class Keys(dict):
            def __missing__(self, k): return k
        self.space = {'pd': pd, 're': re, 'logger': logging.getLogger('project'), 'EXCEL_SHEET_BY_KEY': Keys(), 'SQM_PER_HECTARE': 10000.0}
        self.load(c / 'stats_generator/utils.py', '_swb_ored_area', 'create_excel_for_swb', 'create_excel_crop_inten')
        self.load(c / 'stats_generator/mws_indicators.py', 'compute_avg_season_water_to_cropped_percent', 'compute_avg_season_surface_water_percent')
        self.load(c / 'computing/surface_water_bodies/area_utils.py', 'ANNUAL_AREA_PATTERN', '_discover_annual_area_columns', 'add_area_ored_to_gdf')
        # The means and the ratio are inside a long function: take the one `try` that sets them.
        source = ast.parse((c / 'stats_generator/mws_indicators.py').read_text()); names = {'mean_kharif_water_surface_area', 'mean_rabi_water_surface_area', 'mean_kharif_rabi_ratio'}
        sets = lambda n: {t.id for a in ast.walk(n) if isinstance(a, ast.Assign) for t in a.targets if isinstance(t, ast.Name)}
        blocks = [n for n in ast.walk(source) if isinstance(n, ast.Try) and names <= sets(n)]
        block = min(blocks, key=lambda n: n.end_lineno - n.lineno)
        self.lines = block.lineno, block.end_lineno
        self.means_code = compile(ast.Module([block], []), 'mws_indicators.py', 'exec')

    def load(self, path, *names):
        found = [n for n in ast.parse(path.read_text()).body if getattr(n, 'name', None) in names
                 or isinstance(n, ast.Assign) and getattr(n.targets[0], 'id', None) in names]
        assert len(found) == len(names), f'{names} are not all in {path}'
        exec(compile(ast.Module(found, []), path.name, 'exec'), self.space)

    def sheet(self, function, features, years, rounded):
        kept = pd.DataFrame.to_excel, pd.DataFrame.round; caught = []
        pd.DataFrame.to_excel = lambda frame, *a, **k: caught.append(frame.copy())
        if not rounded: pd.DataFrame.round = lambda frame, *a, **k: frame
        try: self.space[function]({'features': features}, None, None, years[0], years[-1])
        finally: pd.DataFrame.to_excel, pd.DataFrame.round = kept
        return caught[0]

    def watersheds(self, bodies, crops, names, years, rounded=False):
        """Areas and figures for each watershed in `names`, in the units of the rule. Missing is None."""
        empty = pd.DataFrame(columns=['UID'])
        water = self.sheet('create_excel_for_swb', bodies, years, rounded) if bodies else empty
        land = self.sheet('create_excel_crop_inten', crops, years, rounded); out = {}
        for name in names:
            w, c = water[water.UID == name], land[land.UID == name]
            unit = lambda v, u: None if v is None or v == -9999 or pd.isna(v) else float(v) * u
            space = dict(self.space, sheets={'surfaceWaterBodies_annual': water}, specific_mws_id=name, print=lambda *a: None,
                         mean_kharif_water_surface_area=-9999, mean_rabi_water_surface_area=-9999, mean_kharif_rabi_ratio=-9999)
            exec(self.means_code, space)
            out[name] = dict(
                areas=None if w.empty else [[w[f'{s}_area_in_ha_{y}-{y + 1}'].iloc[0] * HA for s in SEASONS] for y in years],
                extent=None if w.empty else w.total_swb_area_in_ha.iloc[0] * HA,
                of_water=[unit(self.space['compute_avg_season_surface_water_percent'](w, s), 10 ** 4) for s in SEASONS],
                of_crops=[unit(self.space['compute_avg_season_water_to_cropped_percent'](w, c, s), 10 ** 4) for s in SEASONS],
                mean_area=[unit(space[f'mean_{s}_water_surface_area'], HA) for s in SEASONS[:2]], ratio=unit(space['mean_kharif_rabi_ratio'], 10 ** 4))
        rest = water[~water.UID.isin(names)]
        out[None] = dict(areas=[[rest[f'{s}_area_in_ha_{y}-{y + 1}'].sum() * HA for s in SEASONS] for y in years] if bodies else [[0] * 3 for _ in years],
                         extent=rest.total_swb_area_in_ha.sum() * HA if bodies else 0)
        return out


def crop_features(crops, names, years):
    keys = ('single_kharif', 'single_non_kharif', 'doubly', 'triply')
    return [{'properties': {'uid': u, **{f'{k}_cropped_area_{y}': None if a == -1 else a / HA for y, four in zip(years, land) for k, a in zip(keys, four)}}}
            for u, land in zip(names, crops)]


# The comparison of watersheds

def against(ours, theirs, names, off, crops, extents=True):
    """Differences beyond the bound, and the largest differences. `off[w]` is how far the area of watershed w may be."""
    beyond, most = [], {k: 0 for k in ('areas, cm2', 'extent, cm2', '8a', '8b', '8c, cm2', '8d')}
    def look(kind, name, a, b, bound):
        if (a == -1) != (b is None): beyond.append((kind, name, a, b))
        elif b is not None:
            most[kind] = max(most[kind], abs(a - b))
            if abs(a - b) > bound: beyond.append((kind, name, a, b, bound))
    for i, name in enumerate([*names, None]):
        t, d = theirs[name], off[name]; areas, extent = (ours.ws_areas[i], ours.ws_extent[i]) if name is not None else (ours.left_areas, ours.left_extent)
        for y, year in enumerate(areas):
            for s in range(3): look('areas, cm2', name, year[s], None if t['areas'] is None else t['areas'][y][s], d)
        if extents: look('extent, cm2', name, extent, t['extent'], d)
        if name is None: continue
        def bound(pairs):           # of a mean of shares a / b, both off by at most d, with three roundings
            each = [(d + d * a / b) / max(b - d, 1e-9) * 10 ** 6 for a, b in pairs]
            return 1.5 + 1e-3 + (sum(each) / len(each) if each else 0)
        for s in range(3):
            look('8a', name, ours.of_water[i][s], t['of_water'][s], bound([(y[s], y[0]) for y in areas if y[0] > 0]))
            land = [sum(max(0, four[j]) for j in ((0, 2, 3), (1, 2, 3), (3,))[s]) for four in crops[i]]
            each = [d / l * 10 ** 6 for y, l in zip(areas, land) if l > 0 and y[s] >= 0]
            look('8b', name, ours.of_crops[i][s], t['of_crops'][s], 1.5 + 1e-3 + (sum(each) / len(each) if each else 0))
        k, r = ours.mean_area[i]; tail = 5_000 + d + 1      # the project rounds means to 0.0001 ha
        for s in (0, 1): look('8c, cm2', name, ours.mean_area[i][s], t['mean_area'][s], tail)
        look('8d', name, ours.ratio[i], t['ratio'], 1.001 + (10 ** 4 * (tail + tail * r / k) / max(k - tail, 1e-9) if k > 0 else 0))
    return beyond, most


def spread(names, lists, amount):
    """How far the area of each watershed may be, when each body may be `amount` off."""
    off = {n: 0 for n in [*names, None]}
    for touched, a in zip(lists, amount):
        for w in touched: off[names[w - 1] if w else None] += a / len(touched) + 1
    return off


def words(most): return ', '.join(f'{k} {v:.4g}' for k, v in most.items())


# 1. Bodies

def cut_shapes(features, grid):
    """The bodies whose outline does not follow the edges of pixels: something cut them."""
    west, north, step = grid; out = set()
    for i, f in enumerate(features):
        g = f['geometry']; rings = g['coordinates'] if g['type'] == 'Polygon' else [r for p in g['coordinates'] for r in p]
        for x, y in (p for r in rings for p in r):
            a, b = (x - west) / step, (north - y) / step
            if max(abs(a - round(a)), abs(b - round(b))) > 1e-3: out.add(i); break
    return out


def compare_bodies(features, names, given, listed, ours, layered):
    wet = [0] * len(features)
    for p in given['pixels']: wet[p[1] - 1] += any(2 <= c <= 4 for c in p[3])
    cut = cut_shapes(features, names['grid']); smaller, wrong, sizes, most, most_share = [], 0, 0, 0, 0
    for i, f in enumerate(features):
        e, l = ours.extent[i], listed['extents'][i]; p = f['properties']
        near = lambda a, b: abs(a - b) <= .5 * wet[i] + 1 + l * 5e-7
        rows = [(a[s], b[s]) for a, b in zip(ours.areas[i], layered.areas[i]) for s in range(3)] + [(a[0], y[0]) for a, y in zip(ours.areas[i], listed['values'][i])]
        if near(e, l) and all(near(a, b) for a, b in rows):
            most = max([most, abs(e - l)] + [abs(a - b) for a, b in rows])
            for a, y in zip(ours.shares[i], listed['values'][i]):
                for s in range(3):
                    most_share = max(most_share, abs(a[s] - y[1 + s])); wrong += abs(a[s] - y[1 + s]) > 1.001 + 2 * (.5 * wet[i] + 1) * 1e6 / l
            sizes += ours.size[i] != LABELS[p['category_sq_m']]
        elif i in cut and e < l and all(a <= b + .5 * wet[i] + 1 + l * 5e-7 for a, b in rows): smaller.append(i)
        else: wrong += 1; print('  body', names['bodies'][i], e, l)
    outside = [i for i in smaller if 0 in given['lists'][i]]
    say(not wrong, f'1. bodies: {len(features) - len(smaller) - wrong} of {len(features)} agree: the areas within half a cm2 for each pixel, at most {most} cm2, the shares within {most_share} of a ten-thousandth of a percent; {wrong} not explained')
    say(not sizes, f'   size classes: {sizes} of them differ')
    say(sum(layered.size[i] != LABELS[f['properties']['category_sq_m']] for i, f in enumerate(features)) == 0, '   size classes from the extents of the layer: the same for all')
    print(f'   explained: {len(smaller)} have fewer pixels than the layer says. The outline of each leaves the edges of the pixels, so the shape was cut, '
          f'and the layer keeps the areas of the whole body. {len(cut)} bodies are cut like this. {len(outside)} of the {len(smaller)} list a watershed outside; '
          f'the others are {", ".join(names["bodies"][i] for i in smaller if i not in outside)}')
    say(all(e == t for e, t in zip(listed['extents'], listed['totals'])), '   total_area is area_ored for every body')
    return smaller, wet


# 3 and 4. Made-up layers

def made_up(R):
    """A layer without the smallest numbers, where rounding to whole cm2 would hide everything else."""
    _, g = cases.random_layer(R); g['values'] = []; g['split'] = g['base'] = g['bare'] = 0
    for b in range(len(g['lists'])):
        e = R.randint(10 ** 7, 10 ** 11); years = []
        for _ in range(g['n']):
            ks = sorted((R.choice([0, 1_000_000, R.randint(10_000, 1_000_000)]) for _ in range(3)), reverse=True)
            a = second.nearest(e * ks[0], 10 ** 6); lost = R.choice([0] * 20 + [1, 3])
            if lost: a, ks = (-1, [-1] * 3) if lost == 3 else (a, [*ks[:2], -1])       # the whole year, or its zaid share
            years.append((a, *ks))
        g['extents'][b] = R.choice([e, e, e, e, e, 0, -1]); g['totals'][b] = e; g['values'].append(years)
    return g


def body_features(g, names):
    out = []
    for i, touched in enumerate(g['lists']):
        p = {'mws_uid_list': '|'.join(names[w - 1] if w else '9_999' for w in touched), 'total_area': g['totals'][i] / HA}
        if g['extents'][i] != -1: p['area_ored'] = g['extents'][i] / HA
        for y, year in enumerate(g['values'][i]):
            for key, v, u in zip(('area', 'k', 'kr', 'krz'), year, (HA, 10 ** 4, 10 ** 4, 10 ** 4)):
                if v != -1: p[f'{key}_{17 + y}-{18 + y}'] = v / u
        out.append({'properties': p})
    return out


def as_the_project_reads(g):
    """Missing shares and crops are 0, and a body without an extent, or a year to find it from, is dry."""
    g = dict(g); fill = lambda t: tuple(max(0, v) for v in t); g['crops'] = [[fill(y) for y in land] for land in g['crops']]
    found, values = [], []
    for e, years in zip(g['extents'], g['values']):
        e = second.find_extent(e, -1, years); dry = e == -1; found.append(1 if dry else e)
        values.append([(-1, 0, 0, 0) if dry else (-1, *fill(y[1:])) for y in years])
    g['extents'], g['values'] = found, values
    return g


def compare_made_up(project, count):
    R = random.Random(11); same = explained = left = 0
    for _ in range(count):
        g = made_up(R); names = [f'1_{w}' for w in range(1, g['W'] + 1)]; years = range(2017, 2017 + g['n'])
        theirs = project.watersheds(body_features(g, names), crop_features(g['crops'], names, years), names, years)
        gaps = any(-1 in y for v in g['values'] for y in v) or any(e < 1 for e in g['extents']) or any(-1 in y for land in g['crops'] for y in land)
        whole = as_the_project_reads(g); off = spread(names, g['lists'], [2 + 1e-6 * e for e in whole['extents']])
        ours = second.layer(**g)
        kinds, _ = against(ours, theirs, names, off, g['crops'], extents=all(e > 0 for e in g['extents']))
        if not kinds: same += 1; continue
        # the total of the sheet is 0 for a body whose extent was recovered, so it is compared only when all are given
        rest, _ = against(second.layer(**whole), theirs, names, off, whole['crops'], extents=all(e > 0 for e in g['extents']))
        if gaps and not rest: explained += 1
        else:
            left += 1
            if left < 4: print('  ', gaps, rest[:3], g)
    say(not left, f'3. {count} made-up layers: {same} the same, {explained} differ only because the project reads a missing share, crop area or extent as 0, {left} not explained')


def compare_extents(project, count):
    R = random.Random(5); years = range(2017, 2021); rows, ours = [], []
    for _ in range(count):
        e = R.randint(10 ** 6, 10 ** 11); p = {}; g = []
        given = R.choice([e, 0, -1, -1, -1]); total = R.choice([e + 10 ** 6, 0, -1])
        for y in years:
            k = R.choice([0, 0, -1, R.randint(10_000, 1_000_000)]); a = R.choice([-1, 0]) if R.random() < .3 else second.nearest((e + R.randint(0, 10 ** 6)) * max(k, 0), 10 ** 6)
            g.append((a, k, 0, 0)); tag = f'{y - 2000}-{y - 1999}'
            p[f'area_{tag}'] = None if a == -1 else a / HA; p[f'k_{tag}'] = None if k == -1 else k / 10 ** 4
        p['area_ored'] = None if given == -1 else given / HA; p['total_area'] = None if total == -1 else total / HA
        rows.append(p); ours.append((given, total, g))
    layer_code = project.space['add_area_ored_to_gdf'](pd.DataFrame(rows, dtype=float)).area_ored
    counts = {}; wrong = 0
    for p, (given, total, g), l in zip(rows, ours, layer_code):
        mine = second.find_extent(given, total, g); sheet = project.space['_swb_ored_area'](p, years) * HA
        l = -1 if pd.isna(l) else l * HA; same = lambda a, b: abs(a - b) <= 1
        no_year = not any(a > 0 and k > 0 for a, k, _, _ in g)
        why = 'the same' if same(mine, sheet) else 'no use of the total area, and 0 where nothing is known' if given < 1 and no_year and sheet == 0 else None
        counts['sheet', why] = counts.get(('sheet', why), 0) + 1; wrong += why is None
        newest = next(((a, k) for a, k, _, _ in g[::-1] if a >= 0 and k > 0), None)
        why = ('the same' if same(mine, l) else 'an extent of 0 is kept' if given == 0 and l == 0 else
               'a year with a share and an area of 0 gives an extent of 0' if given == -1 and newest and newest[0] == 0 and l == 0 else
               'a total area of 0 is kept' if given == -1 and not newest and total == 0 and l == 0 else None)
        counts['layer', why] = counts.get(('layer', why), 0) + 1; wrong += why is None
    say(not wrong, f'4. extents of {count} made-up bodies, {wrong} not explained')
    for (where, why), n in sorted(counts.items(), key=str): print(f'   {dict(sheet="_swb_ored_area", layer="add_area_ored_to_gdf")[where]}: {n} {why}')


def main(checkout, layer, data, count=600):
    data = pathlib.Path(data); project = Project(checkout); count = int(count)
    features = json.loads(pathlib.Path(layer).read_text())['features']; names = json.loads((data / 'names.json').read_text())
    _, given = second.read(data / 'pixels.txt'); _, listed = second.read(data / 'layer.txt')
    ours, layered = second.pixels(**given), second.layer(**listed)
    smaller, wet = compare_bodies(features, names, given, listed, ours, layered)

    sheds = names['watersheds']; land = crop_features(given['crops'], sheds, YEARS)
    theirs = project.watersheds(features, land, sheds, YEARS)
    beyond, most = against(layered, theirs, sheds, spread(sheds, listed['lists'], [2 + 1e-6 * e for e in listed['extents']]), listed['crops'])
    say(not beyond, f'2. watersheds from the layer, {len(sheds)} and the left-over: {len(beyond)} numbers beyond the bound of rounding; largest differences: {words(most)}')
    for b in beyond[:5]: print('  ', b)
    touched = {w for i in smaller for w in given['lists'][i]}; whole = [w for i, w in enumerate(sheds, 1) if i not in touched]
    off = spread(sheds, given['lists'], [2 + 1e-6 * e + .5 * p for e, p in zip(listed['extents'], wet)])
    beyond, _ = against(ours, theirs, sheds, off, given['crops'])
    inside = [b for b in beyond if b[1] in whole]; differ = {b[1] for b in beyond} - {None}
    say(not inside, f'   watersheds from the pixels: {len(whole)} have no cut body, {len(inside)} numbers beyond the bound')
    index = [i for i, w in enumerate(sheds) if w in whole]
    part = ours._replace(**{f: [getattr(ours, f)[i] for i in index] for f in ('ws_areas', 'ws_extent', 'of_water', 'of_crops', 'mean_area', 'ratio')})
    _, most = against(part, {**theirs, None: dict(areas=ours.left_areas, extent=ours.left_extent)}, whole, off, [given['crops'][i] for i in index])
    print(f'   largest differences: {words(most)}')
    # What the pixels lack has to be the parts of the cut bodies, no more and no less.
    lacking = {n: [0] * (3 * len(YEARS) + 1) for n in [*sheds, None]}; flat = lambda areas, extent: [a for y in areas for a in y] + [extent]
    for i in smaller:
        gone = [b - a for a, b in zip(flat(ours.areas[i], ours.extent[i]), flat(layered.areas[i], layered.extent[i]))]
        for w in given['lists'][i]:
            row = lacking[sheds[w - 1] if w else None]
            for c, v in enumerate(gone): row[c] += v / len(given['lists'][i])
    wrong = 0
    for i, w in enumerate([*sheds, None]):
        mine = flat(ours.ws_areas[i], ours.ws_extent[i]) if w else flat(ours.left_areas, ours.left_extent)
        wrong += any(abs(t - a - g) > 2 * off[w] for t, a, g in zip(flat(theirs[w]['areas'], theirs[w]['extent']), mine, lacking[w]))
    say(not wrong, f'   explained: {len(differ)} of the other {len(sheds) - len(whole)} differ. With what the pixels of the {len(smaller)} cut bodies lack, the areas of all {len(sheds)} and the left-over agree; {wrong} do not')
    rounded = project.watersheds(features, land, sheds, YEARS, rounded=True)
    _, most = against(layered, rounded, sheds, off, listed['crops']); print(f'   with the project\'s rounding to 0.01 ha, the largest differences are: {words(most)}')
    print(f'   the means and the ratio are lines {project.lines[0]} to {project.lines[1]} of mws_indicators.py, run as they are')
    compare_made_up(project, count); compare_extents(project, count * 5)
    print('everything is explained' if not bad else 'NOT ALL IS EXPLAINED'); sys.exit(bool(bad))


if __name__ == '__main__': main(*sys.argv[1:])
