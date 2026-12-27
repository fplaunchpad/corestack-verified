"""The way from the numbers of the files to all figures of the pipeline, joined.ml, on Chintamani. joined_test.py [PROGRAM] [refusals]
Needs joined.sh, and prepare.py of this folder and of native/source/whole. Stops with 1 when a figure is not the one of README.md."""
import json, os, subprocess, sys, time; from prepare import *
OUT2 = NATIVE / 'build/source_joined'; named = [a for a in sys.argv[1:] if a != 'refusals']
program = named[0] if named else str(OUT2 / 'run'); bad = 0
india = NATIVE / 'build/india'; sources = OUT2 / 'data/sources.json'
place = Path(program).parent
if not sources.exists(): subprocess.run([sys.executable, str(here.parent / 'whole/prepare.py'), str(sources.parent)], check=True)
def figure(name, got, want):
    global bad; bad += bool(got != want); print(f'{name}: {got}', '' if got == want else f'  WRONG, expected {want}')
def run(sky):
    """The answers by watershed, and what was refused."""
    r = subprocess.run([program, 'figures', india, india / 'watersheds.json', india / 'layer.zip', ','.join(map(str, C.SEASONS)),
        sources, NATIVE / 'build/inputs', '3', place / 'out.json'],
        env=dict(os.environ, SKY=str(sky)), capture_output=True, text=True)
    return json.loads((place / 'out.json').read_text()), dict(l.split(': ')
        for l in r.stderr.splitlines()) if r.returncode == 0 else {'stopped': r.stderr[-200:]}
r, tasks, D = real(); few = tasks[:3]; names = [t['name'] for t in few]
def small(name, r, tasks):
    p = place / f'{name}.bin'; p.write_bytes(record(r) + b''.join(map(task, tasks))); o, no = run(p); p.unlink()
    return o, {k: v for k, v in no.items() if v != 'no images'}
if 'refusals' not in sys.argv:
    t0 = time.time(); all_, no = run(OUT / 'sky.bin'); print(f'the program: {time.time() - t0:.0f} s in three processes')
    figure('watersheds without an answer', len(no), 0)
    chain = json.loads((NATIVE / 'build/chain.json').read_text())
    K = ['sown', 'kharif', 'cropped', 'intensity', 'ofLargest', 'perLargest']
    P = ['first', 'days', 'rain', 'runoff', 'et', 'known', 'change', 'storageKnown', 'storage']
    parts = [answers(OUT / f'real{p}.bin') for p in range(3)]; light = {u: parts[i % 3][i // 3] for i, u in enumerate(C.UIDS)}
    differ = lambda pairs: (lambda l: (len(l), sum(a != b for a, b in l)))(list(pairs)); flat = lambda l: [v for q in l
        for v in q]
    figure('crops: figures, and different from the finished pipeline', differ(p for u in C.UIDS
        for p in zip(flat(all_[u]['crops']), flat([c[k] for k in K] for c in chain[u]['crops']), strict=True)), (6156, 0))
    figure('runoff of a day', differ(p for u in C.UIDS for i, k in enumerate(('on', 'off')) for p in zip(all_[u][k]['daily'],
        chain[u]['daily'][i], strict=True)), (746928, 0))
    figure('balance', differ(p for u in C.UIDS for k in ('on', 'off') for p in zip(flat(all_[u][k]['balance']), flat([int(q[n])
        for n in P] for q in chain[u][k]), strict=True)), (480168, 0))
    for k, n in (('labels', 12), ('windows', 3)):
        figure(f'drought, {k}', differ(p for u in C.UIDS for a, b in zip(all_[u]['drought'], chain[u]['drought'], strict=True)
            for p in zip(a[k], b[k], strict=True))[1], n)
    figure('drought, different from run.ml', sum(a[k] != b[k] for u in C.UIDS for a, b in zip(all_[u]['drought'],
        light[u]['drought'], strict=True) for k in ('labels', 'windows', 'onset', 'spell')), 0)
one, no = small('few', r, few); figure('three watersheds', (no, [one[u].get('ok') for u in names]), ({}, [True] * 3))
o, no = small('exchanged', r, [dict(t, outline=q['outline']) for t, q in zip(few, few[1:] + few[:1])])
figure('the outline beside the images is not looked at', (no, all(o[u] == one[u] for u in names)), ({}, True))
_, no = small('later', dict(r, first_green=2001, first_water=2018, first_rain=1982), [dict(t, seasons=[(y + 1, *q) for y,
    *q in t['seasons']]) for t in few]); figure('images of a year later', no, dict.fromkeys(names, 'other years'))
_, no = small('short', r, [dict(t, seasons=t['seasons'][1:]) for t in few])
figure('a season too few', no, dict.fromkeys(names, 'other years'))
row, *q = r['images']; _, no = small('north', dict(r, images=(row - 121, *q)), few)
figure('images of the next part of the grid', no, dict.fromkeys(names, 'reach'))
row, *q = r['rain_part']; _, no = small('rain', dict(r, rain_part=(row + 11, *q)), few)
figure('rain of the next part of the grid', no, dict.fromkeys(names, 'cells'))
print('figures that are wrong:', bad); sys.exit(bad > 0)
