"""Chintamani, 114 watersheds and seasons 2017 to 2025: compare.py [PROGRAM]. The program works out the cropland, the onset and the ground areas. Needs
build.sh here, and ../season/joined.sh and prepare.py. Asks no server. Stops with 1 when a figure is not the one of README.md."""
import subprocess, time; import numpy as np; from data import *
bad = 0; program = Path(sys.argv[1]) if sys.argv[1:] else OUT / 'run'; place = program.parent
def figure(name, got, want):
    global bad; bad += bool(got != want); print(f'{name}: {got}', '' if got == want else f'  WRONG, expected {want}')
r, days, D = chintamani(); sky = place / 'sky.bin'; sky.write_bytes(record(r, days)); t0 = time.time()
new = figures(sky, place / 'out.json', program); print(f'the program: {time.time() - t0:.0f} s in two processes')
if 'stopped' in new: print(new); sys.exit(1)
figure('watersheds with an answer', sum('drought' in o for o in new.values()), 114)
if any('refused' in o for o in new.values()): print({o['refused'] for o in new.values() if 'refused' in o}); sys.exit(1)

print('\n== The run of ../season, with the cropland, the onset and the ground areas given ==')
S = NATIVE / 'build/source_joined'; sky_old = NATIVE / 'build/source_season/sky.bin'; old = figures(sky_old, S / 'out.json', S / 'run'); uids = list(old)
flat = lambda l: [v for q in l for v in q]
def differ(pairs): l = list(pairs); return len(l), sum(a != b for a, b in l)
for k, n in ('labels', 25_650), ('windows', 22_572):
    figure(f'weekly {k}, and other ones than there', differ(p for u in uids for a, b in zip(old[u]['drought'], new[u]['drought'],
        strict=True) for p in zip(a[k], b[k], strict=True)), (n, 0))
figure('onsets and dry spells', differ((a[k], b[k]) for u in uids for a, b in zip(old[u]['drought'], new[u]['drought'], strict=True)
    for k in ('onset', 'spell')), (2052, 0))
figure('crops', differ(p for u in uids for p in zip(flat(old[u]['crops']), flat(new[u]['crops']), strict=True)), (6156, 0))
figure('runoff of a day', differ(p for u in uids for k in ('on', 'off') for p in zip(old[u][k]['daily'], new[u][k]['daily'], strict=True)),
    (746928, 0))
figure('balance', differ(p for u in uids for k in ('on', 'off') for p in zip(flat(old[u][k]['balance']), flat(new[u][k]['balance']),
    strict=True)), (480168, 0))

print('\n== The cropland, the rain cells and the onset of reference/inputs ==')
figure('lists of cropland that differ', sum(o['crop'] != p.tolist() for o, p in zip(new.values(), D.CROP)), 0)
figure('  pixels', sum(len(o['crop']) for o in new.values()), sum(map(len, D.CROP)))
figure('lists of rain cells that differ', sum(o['cells'] != D.cell.ravel()[p].tolist() for o, p in zip(new.values(), D.OF)), 0)
week = np.array([o['onset_week'] for o in new.values()])
figure('weeks of onset that differ', int((week != np.array(D.onset_week).T).sum()), 0)
figure('  beside the classes', sum(s[0] != 2017 + j or s[3] != w[j] for o, w in zip(new.values(), week) for j, s in enumerate(o['onsets'])), 0)
marks = [s[4] for o in new.values() for s in o['onsets']]; figure('marks 1, 2 and 3', [marks.count(k) for k in (1, 2, 3)], [1026, 0, 0])
figure('the least number of map pixels with data in a pixel', min(o['least_known'] for o in new.values()), 6_120)


print('\n== Classes that would be the same whatever the missing indices were ==')
def sure(k): p = [(c, y) for o in new.values() for d, m in zip(o['drought'], o['certain'], strict=True) for c, y in zip(d[('windows', 'labels')[k]], m[k], strict=True)]; return len(p), sum(y for _, y in p)
figure('windows, and certain ones', sure(0), (22_572, 22_572)); figure('weeks, and certain ones', sure(1), (25_650, 25_650))
# The three cases: what the classes would be with an index taken away in every season, by the rule of the second program, and which of them are certain.
import json; test = load('drought_test', Path(__file__).resolve().parent / 'test.py')
def without(what):
    windows = weeks = other_windows = other_weeks = 0
    for o in new.values():
        o = json.loads(json.dumps(o)); kharif = [c[1] for c in o['crops']]; n = 22 * len(o['drought'])
        for k in what: o[k] = [{'spi_known': 0}.get(k, -1)] * n if k != 'land' else None
        for j, d in enumerate(o['drought']):
            e = dict(d, sown=-1, usual=-1) if 'land' in what else dict(d, sown=8 * kharif[j], usual=sum(kharif[:8]));
            e['windows'], e['labels'] = test.classes(o, j, e); a, b = test.sure(o, j, e)
            windows += sum(a); weeks += sum(b); other_windows += sum(x != y for x, y in zip(d['windows'], e['windows'])); other_weeks += sum(x != y for x, y in zip(d['labels'], e['labels']))
    return windows, weeks, other_windows, other_weeks
print('certain windows and weeks, and windows and weeks with a milder class:')
figure('  nothing taken away', without([]), (22_572, 25_650, 0, 0))
figure('  no share of sown land', without(['land']), (22_205, 24_314, 36, 129))
figure('  no VCI and MAI', without(['vci', 'mai']), (22_163, 24_155, 344, 1277))
figure('  every SPI open', without(['spi_known']), (4_315, 5_048, 125, 371))

print('\n== The finished pipeline, native/build/chain.json, and the published classes from the onset on ==')
chain = json.loads((NATIVE / 'build/chain.json').read_text())
for k, n in ('labels', 12), ('windows', 3):
    figure(f'other {k}', differ(p for u in uids for a, b in zip(new[u]['drought'], chain[u]['drought'], strict=True) for p in zip(a[k],
        b[k], strict=True))[1], n)
P = np.fromfile(NATIVE / 'build/inputs/published_labels.bin', '<i4').reshape(9, 114, 22); pairs = []
for i, o in enumerate(new.values()):
    for j, d in enumerate(o['drought']): pairs += zip([v for v in P[j, i] if v >= 0], d['labels'][d['onset']:], strict=True)
figure('published weeks', len(pairs), 21_619); figure('  with the class here', sum(a == b for a, b in pairs), 21_582)
print('\nfigures that are wrong:', bad); sys.exit(bad > 0)
