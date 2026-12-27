"""Compares the joined program for the labels of terrain and land cover with a second one on made-up input, and with real maps.

usage: test.py made BUILD [COUNT] [SEED] | test.py real BUILD      BUILD is native/build, or for `made` a runner.
Exit status 1 when anything differs that must not."""
import csv, json, pathlib, random, subprocess, sys, tempfile
from collections import Counter
sys.dont_write_bytecode = True
here = pathlib.Path(__file__).resolve().parent; root = here.parents[2]; sys.path[:0] = [str(here.parent), str(root / 'reference/terrain')]
import second
from shared_made_up import *
what, where, *rest = sys.argv[1:]; where = pathlib.Path(where).resolve(); run = where if where.is_file() else where / 'source-terrain/run'
centres = root / 'native/build/terrain-vox/zone8.txt'; bad = 0
def report(text, wrong, of): global bad; bad += bool(wrong) or not of; print(f'{text}: {wrong} of {of} differ', flush=True)
TIES = ['smallest', 'latest', 'none']

def figures(shares, whole, total, parts, points, used, wanted, possible, sure):
    """One label. `sure`: rounding has not changed what is asked for."""
    label = gap = slack = -1; safe = sure or not possible
    if wanted and whole:
        d = second.distances([shares[i] for i in used], points); label = d.index(min(d)); others = [i for i in range(len(d)) if i != label]
        lead = lambda i: sum(2 * max(b - a, 0) + abs(shares[u] - a) + abs(shares[u] - b) + 2 for u, a, b in zip(used, points[label], points[i]))
        near = min(others, key=lambda i: (d[i], i)); gap = d[near] - d[label]; slack = lead(near); safe = sure and all(d[i] - d[label] > lead(i) for i in others)
    text = lambda l: ';'.join(map(str, l)); return label, safe, f'{label},{gap},{slack},{str(bool(safe)).lower()},{whole},{total},{text(parts)},{text(shares)}'

def share(parts, whole): return [p * 10_000 // whole if whole else -1 for p in parts]

def labels(region, files, own, landform, ground, own_ground, tie, own_side, empty, least, number):
    """The three labels, one pixel after another."""
    g = files[0].g; ch = second.DRAFT._replace(tie=TIES[tie], own=own_side, empty='count' if empty else 'leave')
    forms = Counter()
    for r, c in own.pixels(region): forms[landform(r, c)] += 1 if number else own_ground[r]
    five = [sum(a for k, a in forms.items() if second.kind(k) == n) for n in range(5)]; whole = sum(five)
    label, sure, text = figures(share(five, whole), whole, sum(forms.values()), five, ch.terrain, range(5), True, True, True); out = [text]
    sides = {s: Counter() for s in second.SIDES}; size = total = 0
    for r, c in g.pixels(region):
        i, j = own.holder(*g.centre(r, c)); v = landform(i, j) if i >= 0 and j >= 0 else 255; w = 1 if number else ground[r]; size += ground[r]; total += w
        for s in sides: sides[s][second.code(s, True, v, [f.at(r, c) for f in files], ch)] += w
    for s, k in sides.items():
        whole = sum(k[n] for n in (*range(1, 9), second.NO_CLASS)) + (0 if own_side else k[second.OTHER_SIDE]); parts = [k[n] for n in range(1, 8)]
        out.append(figures(share(parts, whole), whole, total, parts, ch.zone[s], second.USED[s], size > least and label in getattr(ch, s), size > least, sure)[2])
    return ','.join(out), size, label

def made(count, seed):
    rng = random.Random(seed); lines, want = [], []; seen = Counter()
    def one():
        g = grid(rng); year = rng.randint(1990, 2020); q = rng.choice([F(3), F(3), F(1), F(1, 2), F(5, 4)]); shift = lambda: rng.choice([F(0), F(0), F(1, 2), F(-1, 2), F(1, 8), F(-3), F(4)])
        own = Grid(g.x + shift() * g.dx, g.y + shift() * g.dy, g.dx * q, g.dy * q, max(1, math.ceil(g.across / q) + rng.randint(-1, 2)), max(1, math.ceil(g.down / q) + rng.randint(-1, 2)))
        few = rng.choice([list(range(14)) + [15, 77, 254, 255], [7, 10, 12, 8, 6], [255, 6, 7], [1, 5]]); lie = rng.choice([list(range(13)) + [15, 254, 255], [5, 6], [5, 5, 5, 6, 255], [6, 8, 7, 1]])
        files = [File(year + k, g, [rng.choice(few) for _ in range(g.across * g.down)]) for k in (0, 1, 2 + rng.randint(0, 2))]
        form = File(0, own, [rng.choice(lie) for _ in range(own.across * own.down)]); region = outline(rng, g)
        o = dict(tie=rng.randrange(3), own_side=rng.random() < .5, empty=rng.random() < .5, least=0, number=rng.random() < .3)
        # The landforms as a raster, or as a map that begins in some row and column of its grid.
        top, left = (rng.randint(0, 2), rng.randint(0, 2)) if rng.random() < .4 else (None, None)
        return g, own, region, files, form, Ground(rng, g.rows(region)), Ground(rng, own.rows(region)), o, top, left
    def case(region, files, form, ground, own_ground, o, top, left, answer, grids=None, own=None):
        rule = f"{o['tie']} {int(o['own_side'])} {int(o['empty'])} {o['least']} {int(o['number'])}"
        lines.append(' '.join([rule, region_words(region), *(f.words(grids and grids[i]) for i, f in enumerate(files)),
          '0' if top is None else f'1 {top} {left}', form.words(own), ground.words(), own_ground.words()])); want.append(answer)
    for _ in range(count):
        g, own, region, files, form, ground, own_ground, o, top, left = one()
        landform = form.at if top is None else lambda r, c: form.at(r - top, c - left)
        size = labels(region, files, own, landform, ground, own_ground, **o)[1]; o['least'] = rng.choice([0, 0, max(0, size - 1), size, size + 1])
        files[rng.randrange(3)].twice = True
        answer, size, label = labels(region, files, own, landform, ground, own_ground, **o); case(region, files, form, ground, own_ground, o, top, left, answer)
        f = answer.split(','); seen['holes'] += any(len(p) > 1 for p in region); seen['parts'] += len(region) > 1; seen['nothing'] += size == 0; seen['landforms as a map'] += top is not None
        seen['terrain label'] += label >= 0; seen['plains label'] += f[8] != '-1'; seen['slopes label'] += f[16] != '-1'; seen['not safe'] += 'false' in f
        seen['beyond the rasters'] += any(not (0 <= r < g.down and 0 <= c < g.across) for r, c in g.pixels(region))
    faults = 0
    for _ in range(max(1, count // 25)):
        for fault in range(24):
            g, own, region, files, form, ground, own_ground, o, top, left = one(); grids = [g] * 3; mine = own; k = rng.randrange(1, 3)
            if not len(g.rows(region)) or not len(own.rows(region)): continue
            def other(g, **v): h = Grid(g.x, g.y, g.dx, g.dy, g.across, g.down); [setattr(h, *i) for i in v.items()]; return h
            corner = region[0][0][0]
            if fault == 0: files[1].year = files[2].year; answer = 'years'
            elif fault == 1: files.reverse(); answer = 'years'
            elif fault in (2, 3, 4, 5): grids[k] = other(g, **[dict(x=g.x + g.dx / 1024), dict(y=g.y - g.dy), dict(dx=g.dx * 2), dict(dy=g.dy / 2)][fault - 2]); answer = 'grids'
            elif fault == 6: h = other(g, across=g.across + 1); files[k] = File(files[k].year, h, [1] * h.across * h.down); answer = 'grids'
            elif fault in (7, 8): files[rng.randrange(3)].extra = [1, -1][fault - 7]; answer = 'bytes'
            elif fault == 9: top = left = None; form.extra = rng.choice([1, -1]); answer = 'bytes'
            elif fault == 10: top, left = rng.choice([(-1, 0), (0, -1)]); answer = 'bytes'
            elif fault in (11, 12, 13): mine = other(own, **[dict(dx=F(0)), dict(dy=-own.dy), dict(y='1/-101')][fault - 11]); answer = 'numbers'
            elif fault == 14: grids = [other(g, dx=-g.dx)] * 3; answer = 'numbers'
            elif fault == 15: region[0][0][0] = (corner[0], '3/-101'); answer = 'numbers'
            elif fault == 16: ground.first += 1 + max(0, g.rows(region)[0] - ground.first); answer = 'ground'
            elif fault == 17: ground.cells = ground.cells[:g.rows(region)[-1] - ground.first]; answer = 'ground'
            elif fault == 18: own_ground.first += 1 + max(0, own.rows(region)[0] - own_ground.first); answer = 'own ground'
            elif fault == 19: own_ground.cells = own_ground.cells[:own.rows(region)[-1] - own_ground.first]; answer = 'own ground'
            elif fault == 20: region[0][0].append((g.x + 50_000 * g.dx, corner[1])); answer = 'too wide'
            elif fault == 21:
                own = other(own, dx=g.dx / 1024); mine = own; region[0][0].append((g.x + 99 * g.dx, corner[1])); answer = 'own too wide'
            elif fault == 22: region = [[[(x, y - 2 * 10**12 * g.dy) for x, y in ring] for ring in part] for part in region]; answer = 'too far'
            else:
                o['number'] = False; region = [[[(g.x, g.y), (g.x + 500 * g.dx, g.y), (g.x + 500 * g.dx, g.y - 500 * g.dy), (g.x, g.y - 500 * g.dy)]]]
                if faults > 200: continue
                ground, own_ground = Ground(rng, g.rows(region)), Ground(rng, own.rows(region)); ground.cells = [2 * 10**9] * len(ground.cells); answer = 'large'
            faults += 1; case(region, files, form, ground, own_ground, o, top, left, 'refused ' + answer, grids, mine)
    got = subprocess.run([str(run), 'cases', str(centres), '8'], input='\n'.join(lines) + '\n', capture_output=True, text=True)
    if got.returncode: print(got.stderr)
    got = got.stdout.split('\n')[:-1]; wrong = [i for i, (a, b) in enumerate(zip(got, want)) if a != b]
    print(f'{count} made-up watersheds, seed {seed}: {dict(seen)}')
    report('  all figures of the three labels', sum(i < count for i in wrong) + (len(got) != len(want)), count)
    report('  input that has to be refused, with its reason', sum(i >= count for i in wrong), faults)
    # Centres that are none: a share above 10,000, and a terrain label that is not in the table.
    text = centres.read_text(); worse = [text.replace('917 8430', '917 10001'), text.replace('with_plains 0 1 3', 'with_plains 0 1 4')]; answers = []
    for t in worse:
        with tempfile.NamedTemporaryFile('w', suffix='.txt') as f:
            f.write(t); f.flush(); answers.append(subprocess.run([str(run), 'cases', f.name, '8'], input=lines[0] + '\n', capture_output=True, text=True).stdout.strip())
    report('  centres that have to be refused', sum(a != 'refused centres' for a in answers) + (text in worse), len(worse))
    for i in wrong[:3]: print('   ', lines[i][:300], '\n    got ', got[i], '\n    want', want[i])

def real():
    out = where / 'source-terrain'; T = where / 'terrain-scout/published'; choices = '2023,2024,2025', centres, '8', 'lowest', 'both', 'count', '400'
    for weight in ('area', 'number'):
        jobs = [subprocess.Popen(list(map(str, a))) for a in (
            (run, 'labels', where / 'india', where / 'india/watersheds.json', where / 'india/layer.zip', T / 'landforms.tif', *choices, weight, out / f'joined-{weight}.csv'),
            (where / 'terrain-vox/run', 'maps', where / 'whole/data/pixels', where / 'terrain/landform.bin', where / 'terrain/coarse', *choices, weight, out / f'finished-{weight}.csv'))]
        if any([j.wait() for j in jobs]): raise SystemExit('a runner stopped')
        a, b = ({r['uid']: r for r in csv.DictReader(open(out / f'{n}-{weight}.csv'))} for n in ('joined', 'finished'))
        for r in b.values(): del r['size']
        report(f'figures of the 114 watersheds, weight {weight}, against native/terrain', sum(a.get(u, {}).get(k) != v for u, r in b.items() for k, v in r.items()) + abs(len(a) - 114), 114 * 25)
        if weight == 'number':
            for k, (file, key) in dict(terrain=('cluster.json', 'terrainClusters'), plains=('lulc_plain.json', 'LxP_cluster'), slopes=('lulc_slope.json', 'LxS_cluster')).items():
                p = {f['properties']['uid']: f['properties'] for f in json.loads((T / file).read_text())['features']}
                report(f'published {k} labels', sum(int(p.get(u, {}).get(key, -1)) != int(r[f'{k}_label']) for u, r in a.items()), len(a))

if what == 'made': made(*(int(v) for v in rest + ['3000', '1'][len(rest):]))
else: real()
print('no fault' if not bad else f'{bad} checks failed'); sys.exit(bad > 0)
