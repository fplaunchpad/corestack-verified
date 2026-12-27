"""How often the drought rules give different classes in Chintamani, on the same inputs.

Usage: python rules_compared.py        (after reference/inputs; asks no server)

The rules turn the levels of three indicators (vegetation, soil moisture, sown area) into a class. Their
tables are evaluated by Lean from spec/Envspec, so this file has no second copy of them. The onset, the
trigger from rain, VCI and MAI are the same for all rules. 0 none, 1 mild, 2 moderate, 3 severe."""
import itertools, os, pathlib, subprocess, sys
import numpy as np
HERE = pathlib.Path(__file__).resolve().parent; ROOT = HERE.parent.parent
sys.path.insert(0, str(HERE.parent / 'inputs'))
from common import json, OUT, UIDS, SEASONS
from common import land_cover, shapes, members
KHARIF = [8, 10, 11]                            # classes of the map with a kharif crop

LEAN = {'local': 'official (classOf true a b c)', 'printed': 'kharif true a b c',
        'printed, three severe is severe': 'kharifLenient true a b c', 'winter rule': 'rabi a b c', '2016 edition': 'rule2016 a b c',
        'Earth Engine rule': 'official (classGEE true a b c)'}
text = 'import Envspec.DroughtManual\nopen Envspec.Drought Envspec.DroughtManual\n' + ''.join(
    f'#eval [0,1,2].flatMap fun a => [0,1,2].flatMap fun b => [0,1,2].map fun c => {e}\n' for e in LEAN.values())
lake = os.path.expanduser('~/.elan/bin/lake')
subprocess.run([lake, 'build', 'Envspec.DroughtManual'], cwd=ROOT / 'spec', check=True, capture_output=True)
said = subprocess.run([lake, 'env', 'lean', '--stdin'], input=text, cwd=ROOT / 'spec', check=True, capture_output=True, text=True).stdout
rows = [json.loads(l) for l in said.replace(',\n', ',').splitlines()]
assert len(rows) == len(LEAN) and all(len(r) == 27 for r in rows)
RULE = {k: np.array(r).reshape(3, 3, 3) for k, r in zip(LEAN, rows)}

def load(name):
    e = json.loads((OUT / 'arrays.json').read_text())[name]
    return np.fromfile(OUT / e['file'], '<i4' if e['type'] == 'int32' else '<i8').reshape(e['shape']).astype(np.int64)
rain, usual, vci, mai, sown, spi, onset, area = (load(n) for n in ('week_rain', 'week_normal', 'vci', 'mai', 'sown', 'spi', 'onset_week', 'unit_area'))
first = np.arange(19, 41); S, W, N = vci.shape
four = lambda a, f: np.stack([f(a[:, s - 1:s + 3], 1) for s in first], 1)
fired = four(2 * rain < usual, np.all) | (5 * four(rain, np.sum) <= 2 * four(usual, np.sum)) | (spi < -15000)
fired &= first[None, :, None] >= onset[:, None]
assert min(rain.min(), usual.min(), vci.min(), mai.min(), sown.min()) >= 0        # nothing is missing here
under = lambda v, severe, moderate: (v < severe).astype(int) + (v < moderate)
upto = lambda v, severe, moderate: (v <= severe).astype(int) + (v <= moderate)
wide = lambda a: np.broadcast_to(a[:, None], (S, W, N))
v, m, s = under(vci, 4000, 6000), upto(mai, 5000, 7500), wide((sown <= 7500).astype(int) + (sown < 8500))

# Earth Engine divides by the land that was sown in kharif in any year up to the season.
grid = [land_cover(y) for y in SEASONS]; (x, y, dx, dy) = grid[0][1]; share = np.zeros((S, N))
for i, shape in enumerate(shapes()):
    r, c = members(shape, x, y, dx, dy, *grid[0][0].shape[::-1])
    crop = np.stack([np.isin(g[0][r, c], KHARIF) for g in grid]); ever = np.logical_or.accumulate(crop)
    share[:, i] = 100 * crop.sum(1) / np.maximum(ever.sum(1), 1)
gm, gs = upto(mai, 2500, 5000), wide(upto(share, 33.3, 50))

window = {k: np.where(fired, t[v, m, s], 0) for k, t in RULE.items()}
window['2016 edition, Earth Engine limits'] = np.where(fired, RULE['2016 edition'][v, gm, gs], 0)
window['Earth Engine rule and limits'] = np.where(fired, RULE['Earth Engine rule'][v, gm, gs], 0)
season = np.arange(19, 44)[None, :, None] >= onset[:, None]
weeks = {k: np.stack([c[:, max(w - 3, 0):w + 1].max(1) for w in range(25)], 1) for k, c in window.items()}   # worst window with the week
def table(what, got, among):
    print(f'\n{what}: {among.sum()}\n{"":34}normal moderate severe | other class than printed, milder, worse')
    for k, c in got.items():
        d = c[among] - got['printed'][among]
        print(f'{k:34}{(c[among] == 0).sum():6} {(c[among] == 2).sum():8} {(c[among] == 3).sum():6} | {(d != 0).sum():6} {(d < 0).sum():6} {(d > 0).sum():6}')
print(f'{N} watersheds, seasons {SEASONS[0]} to {SEASONS[-1]}')
table('Windows of four weeks with the trigger from rain', window, fired)
table('Weeks from the onset on', weeks, np.broadcast_to(season, weeks['local'].shape))
print('\nWindows with the trigger, by the levels of the indicators in any order (0 normal, 1 moderate, 2 severe)')
kind = np.sort(np.stack([v, m, s]), 0)
for t in itertools.combinations_with_replacement(range(3), 3):
    n = (fired & (kind == np.array(t)[:, None, None, None]).all(0)).sum()
    print(' ', *t[::-1], f'{n:6}', '  ' + ', '.join(f'{k} {RULE[k][t]}' for k in ('printed', 'local', 'Earth Engine rule')))

print('\nWeeks moderate or severe by season; windows with the trigger:', *fired.sum((1, 2)))
for k, c in weeks.items(): print(f'{k:34}', *(c >= 2).sum((1, 2)))

years = {k: (c >= 2).sum(1) > 5 for k, c in weeks.items()}      # CoRE Stack's drought year
print(f'\nDrought years, more than 5 weeks moderate or severe, of {S * N} watershed seasons')
for k, c in years.items():
    print(f'{k:34}{c.sum():5}   differ from printed {(c != years["printed"]).sum():4}, from local {(c != years["local"]).sum():4}   by season', *c.sum(1))

print('\nWorse in every figure or equal, but a milder class')
for k in ('printed', 'printed, three severe is severe', 'local', 'winter rule', '2016 edition', 'Earth Engine rule'):
    c = window[k]; pairs = total = 0; hit = np.zeros_like(fired)
    for q, w in itertools.product(range(S), range(W)):
        i = np.flatnonzero(fired[q, w]); f = np.stack([vci[q, w, i], mai[q, w, i], sown[q, i]])
        worse = (f[:, :, None] <= f[:, None, :]).all(0) & (f[:, :, None] < f[:, None, :]).any(0)
        bad = worse & (c[q, w, i][:, None] < c[q, w, i][None, :])
        total += worse.sum(); pairs += bad.sum(); hit[q, w, i[bad.any(1)]] = True
    a, b = slice(None, -1), slice(1, None)
    step = fired[:, a] & fired[:, b] & (vci[:, b] <= vci[:, a]) & (mai[:, b] <= mai[:, a])
    print(f'{k:34}{pairs:6} of {total} pairs of watersheds in the same window, {hit.sum()} windows on the worse side; '
          f'{(step & (c[:, b] < c[:, a])).sum()} of {step.sum()} steps to the next window of one watershed')

edge = (vci == 4000) | (vci == 6000) | ((mai > 5000) & (mai < 5100)) | ((mai > 7500) & (mai < 7600))
v2, m2 = upto(vci, 4000, 6000), (mai < 5100).astype(int) + (mai < 7600)
other = np.where(fired, RULE['printed'][v2, m2, s], 0)
print(f'\nThe tables give two classes or none in {(edge & fired).sum()} of {fired.sum()} windows. Taking the worse side changes the printed class in {(other != window["printed"]).sum()}')
print('Rain exactly on a limit is not counted. Sown share of Earth Engine:', *np.round(np.median(share, 1), 1), 'median by season; of the usual area:', *np.round(np.median(sown, 1) / 100, 1))
known = [(int(p >= 2) * p, int(q)) for q0, w0, l0 in zip(load('published_labels').reshape(-1, 22), onset.ravel(), weeks['local'].transpose(0, 2, 1).reshape(-1, 25))
         for p, q in zip(q0[q0 >= 0], l0[max(w0 - 19, 0):])]
same = sum(p == q for p, q in known); assert same > .999 * len(known), (same, len(known))
print(f'Check: the local rule gives the published class, mild as normal, in {same} of {len(known)} weeks')
