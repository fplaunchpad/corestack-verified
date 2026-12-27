"""Which years do the published change layers of Chintamani compare, and do their areas agree?

usage: published.py RASTER_DIR LAYER_ZIP PUBLISHED_DIR
PUBLISHED_DIR is the folder that fetch.sh fills.
"""
import itertools, json, pathlib, sys
import numpy as np, rasterio
sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
import second
tifs, layer, published = sys.argv[1], sys.argv[2], pathlib.Path(sys.argv[3])
# Property of the vectors for each code, in order.
NAMES = {'Urbanization': 'bu_bu w_bu tr_bu b_bu', 'Degradation': 'f_f f_bu f_ba f_sc',
         'Deforestation': 'fo_fo fo_bu fo_fa fo_ba fo_sc', 'Afforestation': 'fo_fo bu_fo fa_fo ba_fo sc_fo',
         'CropIntensity': 'do_si tr_si tr_do si_do si_tr do_tr si_si do_do tr_tr',
         'ShrubChange': 'sh_sh sh_fa sh_tr sh_bu sh_wa sh_ba'}
maps, at = second.load(tifs, range(2017, 2026))
shape = maps[2017].shape
places = list(second.zones(layer, at, shape))
inside = np.zeros(shape, bool)
for _, where, own in places: inside[where] |= own
three = {y: second.triples([maps[y], maps[y + 1], maps[y + 2]]) for y in range(2017, 2024)}
earth = dict(zip(('sphere', 'ellipsoid'), (a / 1e8 for a in second.row_areas(at.f, -at.e, at.a, shape[0]))))
windows = [(a, b + 2) for a, b in itertools.product(range(2017, 2021), range(2020, 2024)) if b >= a + 3]

def areas(code, kinds, e):
    return np.array([[((code[w] == k) & own).sum(1) @ e[w[0]] for k in kinds] for _, w, own in places])

print('Rasters: pixels in a watershed whose code differs from ours, by first and last year compared')
print(f'{"":14}' + ''.join(f'{a}-{b % 100}'.rjust(9) for a, b in windows))
rasters = {}
for theme in NAMES:
    with rasterio.open(published / f'{theme}.tif') as r:
        if (r.transform, r.shape) != (at, shape): sys.exit(f'{theme}: another grid')
        rasters[theme] = r.read(1)
    line = ''
    for a, b in windows:
        code = second.codes(theme, three[a], three[b - 2])
        line += f'{((np.where(code < 10, code, 0) != rasters[theme]) & inside).sum():9}'
    print(f'{theme:14}{line}   beyond watersheds: {(rasters[theme][~inside] > 0).sum()}')

print('\nVectors: hectares over all watersheds; largest gap of one area; how far small areas are from whole pixels')
for theme, names in NAMES.items():
    names = names.split(); kinds = range(1, len(names) + 1)
    rows = {f['properties']['uid']: f['properties'] for f in json.loads((published / f'{theme}.json').read_text())['features']}
    if set(rows) != {u for u, *_ in places}: sys.exit(f'{theme}: other watersheds')
    theirs = np.array([[rows[u][k] or 0 for k in names] for u, *_ in places])
    total = [k for k in rows[places[0][0]] if k.startswith('total')][0]
    counted = [k - 1 for k in second.TOTAL[theme]]
    parts = max(abs(rows[u][total] - theirs[i, counted].sum()) for i, (u, *_) in enumerate(places))
    print(f'{theme}: {total} {theirs[:, counted].sum():.3f} ha; differs from the sum of its parts by at most {parts:.1e} ha')
    for name, e in earth.items():
        ours = areas(rasters[theme], kinds, e)
        pixel = np.array([np.average(e[w[0]], weights=own.sum(1)) for _, w, own in places])[:, None]
        count = theirs / pixel; small = count[(count > 0) & (count < 60)]
        print(f'  {name:9} raster total {ours[:, counted].sum():.3f} ha; largest gap {abs(ours - theirs).max():.6f} ha; '
              f'{len(small)} areas under 60 pixels, off a whole number by {abs(small - small.round()).max():.4f} at most')
    if abs(ours * 0 + areas(rasters[theme], kinds, earth["sphere"]) - theirs).max() > 1e-3:
        print('  part, vector, raster:', '; '.join(f'{n} {t:.1f} {o:.1f}' for n, t, o in
              zip(names, theirs.sum(0), areas(rasters[theme], kinds, earth['sphere']).sum(0))))
        best = []
        for (a, b), tie in itertools.product(windows, ('smallest', 'largest', 'latest', 'unknown')):
            d = np.abs(areas(second.codes(theme, three[a], three[b - 2], tie), kinds, earth['sphere']) - theirs)
            best.append((d.sum(), a, b, tie))
        d, a, b, tie = min(best)
        print(f'  closest of {len(best)} choices of years and tie rule: {a} to {b}, {tie}; still {d:.0f} ha apart, summed over areas')
