"""Compares second.py with the published layers of Chintamani: terrain, plains and slopes.

usage: published.py PIXELS.json WORK_DIR PUBLISHED
WORK_DIR is the folder that inputs.py fills, PUBLISHED has cluster.json, lulc_plain.json, lulc_slope.json.
Exit status 1 when a label differs, or a share or a number of pixels differs by more than the pixels at the
edge of the tehsil that have no landform in the published raster can explain.
"""
import json, math, pathlib, sys
from fractions import Fraction
import numpy as np
sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
import inputs, second

FIVE = ['slopy_area', 'plain_area', 'ridge_area', 'valley_area', 'hill_slopes_area']
SEVEN = {'plains': ['barren', 'double_crop', 'shrubs_scrubs', 'sing_crop', 'sing_non_kharif_crop', 'forest', 'triple_crop'],
         'slopes': ['barren', 'double', 'shrub_scrub', 'sing_kharif', 'sing_non_kharif', 'forests', 'triple']}


def whole(shares, near, reach):
    """The number of pixels nearest to `near` of which all published shares are whole numbers of pixels."""
    for d in range(reach):
        for n in (near + d, near - d):
            if n > 0 and all(abs(s / 100 * n - round(s / 100 * n)) < 1e-6 for s in shares):
                return n, [round(s / 100 * n) for s in shares]
    return None, None


def slack(top, step, rows, lacking=0, of=1):
    """How far a share by ground area, rounded down, can be from one by number of pixels, in points of percent:
    the rounding, the spread of pixel areas between the first and the last row, and pixels left out."""
    a, b = (math.cos(math.radians(top - step * r)) for r in rows)
    return .01 + 100 * abs(a / b - 1) * 1.01 + 100 * lacking / of


def exact(work, zone='8'):
    """The project's centres without rounding, and shares as fractions."""
    t = json.loads((pathlib.Path(work) / 'centres.json').read_text())
    f = lambda c: tuple(tuple(Fraction(x) * 10_000 for x in v) for v in c['exact'])
    return {'exact': True, 'terrain': f(t['terrain']), 'zone': {s: f(c) for s, c in t['zones'][zone].items()}}


def main(index, work, folder):
    faults = []
    def expect(good, what):
        if not good: faults.append(what); print('  FAULT:', what)
    read = lambda n: {f['properties']['uid']: f['properties'] for f in json.loads((pathlib.Path(folder) / n).read_text())['features']}
    terrain, layers = read('cluster.json'), {'plains': read('lulc_plain.json'), 'slopes': read('lulc_slope.json')}
    key = {'plains': 'LxP_cluster', 'slopes': 'LxS_cluster'}
    draft = second.DRAFT; count = draft._replace(limit=0, **exact(work))
    grid = json.loads((pathlib.Path(work) / 'coarse.json').read_text()); px = json.loads(pathlib.Path(index).read_text())
    fine = {u: (l, m, g, i) for u, l, m, g, i in inputs.windows(index, pathlib.Path(work) / 'landform.bin', range(2017, 2026))}
    expect(set(fine) == set(terrain) == set(layers['plains']) and len(fine) == 114, 'the watersheds of the layers are not ours')

    # Terrain, from the 30 m pixels and from the 10 m pixels, by number of pixels and by ground area.
    def tell(name, results, allowed):
        gap = max(abs(float(a) / 100 - terrain[u][n]) for u, (_, s) in results.items() for a, n in zip(s, FIVE))
        same = sum(results[u][0] == terrain[u]['terrainClusters'] for u in results)
        expect(same == len(results), f'{name}: labels')
        far = [u for u, (_, s) in results.items() if any(abs(float(a) / 100 - terrain[u][n]) > allowed(u) for a, n in zip(s, FIVE))]
        expect(not far, f'{name}: shares of {len(far)} watersheds')
        print(f'  {name:42} {same} of {len(results)} labels; largest gap of a share {gap:.6f} points')
    def forms(l, ground, inside, ch):
        n = {k: ((l == k) & inside).sum(1) for k in range(1, 12)}
        return second.terrain_of({k: sum(int(a) * int(b) for a, b in zip(v, ground)) for k, v in n.items()}, ch)
    print('Terrain')
    big = {u: (l, g, i) for u, l, g, i in inputs.coarse(work)}
    coarse = {u: forms(l, [1] * len(g), i, count) for u, (l, g, i) in big.items()}
    place = {v['uid']: v for v in px['windows']}; rough = {v['uid']: v for v in grid['windows']}
    span = lambda g, v: (g['y'], g['dy'], (v['row'], v['row'] + len(v['ground'])))
    # At 10 m a pixel can be in another place only where the edge crosses a 30 m pixel. No more than the
    # nine pixels of each 30 m pixel on the edge, inside or outside.
    def rim(u):
        i = np.pad(big[u][2], 1); near = np.zeros_like(i)
        for d in (-1, 1):
            for x in (0, 1): near |= np.roll(i, d, x) != i
        return int(near.sum()) / int(i.sum())
    tell('30 m, pixels, exact centres', coarse, lambda u: 1e-9)
    tell('30 m, ground area, as in the draft', {u: forms(l, g, i, draft) for u, (l, g, i) in big.items()},
         lambda u: slack(*span(grid, rough[u])))
    tell('10 m, pixels, exact centres', {u: forms(l, [1] * len(g), i, count) for u, (l, _, g, i) in fine.items()}, lambda u: 100 * rim(u))
    tell('10 m, ground area, as in the draft', {u: forms(l, g, i, draft) for u, (l, _, g, i) in fine.items()},
         lambda u: 100 * rim(u) + slack(*span(px, place[u])))
    exactly = down = 0
    for u, (l, g, i) in big.items():
        mine = [sum(int(((l == k) & i).sum()) for k in range(1, 12) if second.kind(k) == j) for j in range(5)]
        n, parts = whole([terrain[u][n] for n in FIVE], sum(mine), 50); exactly += (sum(mine), mine) == (n, parts)
        down += n is not None and forms(l, [1] * len(g), i, draft)[1] == [p * 10_000 // n for p in parts]
    print(f'  numbers of 30 m pixels behind the published shares equal to ours, all five and the whole: {exactly} of {len(big)}')
    print(f'  shares of the draft equal to those of the published numbers, rounded down: {down} of {len(big)}')
    expect(exactly == down == len(big), 'numbers of 30 m pixels, or shares from them')
    # A 30 m pixel is three by three 10 m pixels. Their row areas come from class-areas, not from inputs.py.
    at = {v['row'] + k: a for v in px['windows'] for k, a in enumerate(v['ground'])}; rows = checked = 0; worst = 0
    for v in grid['windows']:
        for k, a in enumerate(v['ground']):
            first = round((px['y'] - (grid['y'] - (v['row'] + k) * grid['dy'])) / px['dy']); rows += 1
            if all(first + j in at for j in range(3)): checked += 1; worst = max(worst, abs(a - 3 * sum(at[first + j] for j in range(3))))
    print(f'  area of a 30 m pixel against nine of 10 m: {checked} of {rows} rows, at most {worst} cm2 apart')
    expect(worst <= 5 and checked > .98 * rows, 'row areas of the 30 m pixels')      # nine times half a square centimetre, and a half
    size = {u: sum(int(a) * int(b) for a, b in zip(i.sum(1), g)) / 1e10 * 100 for u, (_, _, g, i) in fine.items()}
    gap = max(abs(size[u] / terrain[u]['area_in_ha'] - 1) for u in size)
    print(f'  smallest watershed {min(size.values()):.1f} ha; ours from the published area by at most {100 * gap:.3f}%')

    expect(gap < .01, 'area of a watershed')
    lacking = {u: int((i & (l == inputs.MISSING)).sum()) for u, (l, _, _, i) in fine.items()}
    full = [u for u in fine if not lacking[u]]
    print(f'\nYears: labels equal, and largest gap of a share in the {len(full)} watersheds where every 10 m pixel has a landform')
    expect(full, 'no watershed is complete')
    results, fit = {}, []
    for first in range(2017, 2024):
        for tie in ('smallest', 'latest', 'none'):
            ch = count._replace(tie=tie); same = {'plains': 0, 'slopes': 0}; gap = 0.0; got = {}
            for u, (l, maps, g, i) in fine.items():
                r = second.tally(l, maps[first - 2017:first - 2014], [1] * len(g), i, ch, coarse[u]); got[u] = r
                for s, layer in layers.items():
                    same[s] += r[s] == (layer[u][key[s]] if u in layer else -1)
                    if u in full and u in layer:
                        gap = max(gap, *(abs(float(a) / 100 - layer[u][n]) for a, n in zip(r[s + '_shares'], SEVEN[s])))
            results[first, tie] = got
            if gap < 1e-9 and same['plains'] == same['slopes'] == len(fine): fit.append((first, tie))
            print(f'  {first} to {first + 2}, tie {tie:8}: plains {same["plains"]}, slopes {same["slopes"]} of {len(fine)}; {gap:.12f} points')

    expect(fit == [(2023, 'smallest')], f'years and tie rules that fit: {fit}')
    # Watersheds with pixels that have no landform in the published raster.
    print('\nPixels behind the published shares of 2023 to 2025, less ours')
    covered = np.zeros((grid['h'], grid['w']), bool)
    for v in grid['windows']:
        i = big[v['uid']][2]; covered[v['row']:v['row'] + i.shape[0], v['col']:v['col'] + i.shape[1]] |= i
    edge = holes = 0; free_edge = {}
    for v in px['windows']:
        l, _, _, i = fine[v['uid']]; r, c = np.nonzero(i & (l == inputs.MISSING))
        y = np.floor((grid['y'] - (px['y'] - (v['row'] + r + .5) * px['dy'])) / grid['dy']).astype(int)
        x = np.floor((px['x'] + (v['col'] + c + .5) * px['dx'] - grid['x']) / grid['dx']).astype(int)
        n = int(covered[y, x].sum()); holes += n; edge += len(r) - n; free_edge[v['uid']] = len(r) - n
    print(f'  10 m pixels without a landform: {edge} under a 30 m pixel whose centre is in no watershed, {holes} under a gap of the raster')
    gaps = 9 * sum(int((i & (l == inputs.MISSING)).sum()) for l, _, i in big.values())
    expect(holes <= gaps, f'{holes} pixels in gaps of the raster, which have room for {gaps}')
    for s, layer in layers.items():
        alike = more = beyond = unknown = 0; largest = 0.0
        for u, p in layer.items():
            l, maps, g, i = fine[u]; r = results[2023, 'smallest'][u]
            a = r[s + '_areas']; mine = [a[k] for k in range(1, 8)]
            of = sum(a[k] for k in (*range(1, 10), 11))
            n, theirs = whole([p[k] for k in SEVEN[s]], of, lacking[u] + 1)
            largest = max(largest, *(abs(float(x) / 100 - p[k]) for x, k in zip(r[s + '_shares'], SEVEN[s])))
            if n is None: unknown += 1; continue
            # What the pixels without a landform could add, if all of them were on this side.
            free = np.where(i & (l == inputs.MISSING), {'plains': 5, 'slopes': 6}[s], 0)
            most = second.tally(free, maps[6:9], [1] * len(g), i, count)[s + '_areas']
            extra = [t - m for t, m in zip(theirs, mine)]
            if n == of and not any(extra): alike += 1
            elif 0 <= n - of <= free_edge[u] and all(0 <= e <= most[k] for k, e in enumerate(extra, 1)): more += 1
            else: beyond += 1
        print(f'  {s}: {alike} the same; {more} differ within the pixels without a landform; {beyond} beyond them; '
              f'{unknown} not found; largest gap of a share {largest:.4f} points')
        expect(not beyond and not unknown, f'{s}: numbers of pixels that the edge does not explain')

    print('\nThe draft as it is (ground area, rounded centres, shares rounded down), 2023 to 2025')
    for name, given in (('terrain from 30 m pixels', True), ('terrain from 10 m pixels', False)):
        same = {'terrain': 0, 'plains': 0, 'slopes': 0}; worst = {'plains': 0.0, 'slopes': 0.0}; far = 0
        for u, (l, maps, g, i) in fine.items():
            t = forms(*big[u][:2], big[u][2], draft) if given else None
            r = second.tally(l, maps[6:9], g, i, draft, t); same['terrain'] += r['terrain'] == terrain[u]['terrainClusters']
            for s, layer in layers.items():
                same[s] += r[s] == (layer[u][key[s]] if u in layer else -1)
                if u in layer:
                    of = sum(results[2023, 'smallest'][u][s + '_areas'][k] for k in (*range(1, 10), 11))
                    room = slack(*span(px, place[u]), lacking[u], of)
                    far += any(abs(a / 100 - layer[u][n]) > room for a, n in zip(r[s + '_shares'], SEVEN[s]))
                    worst[s] = max(worst[s], *(abs(a / 100 - layer[u][n]) for a, n in zip(r[s + '_shares'], SEVEN[s])))
        print(f'  {name}: labels equal {same} of {len(fine)}; largest gap of a share', {k: round(v, 4) for k, v in worst.items()})
        expect(set(same.values()) == {len(fine)}, f'labels of the draft, {name}'); expect(not far, f'shares of the draft, {name}, in {far} cases')
    print(f'\n{len(faults)} faults' + ''.join(f'\n  {f}' for f in faults))
    return bool(faults)


if __name__ == '__main__': sys.exit(main(*sys.argv[1:]))
