"""Compares the joined program for the change of land cover with a second one on made-up input, and with real maps.

usage: test.py made BUILD [COUNT] [SEED] | test.py real BUILD      BUILD is native/build. A third form, `test.py made RUN ...`, takes a runner.
Needs rasterio and geopandas, because reference/change/second.py does. Exit status 1 when anything differs that must not."""
import csv, json, pathlib, random, subprocess, sys, tempfile
sys.dont_write_bytecode = True
here = pathlib.Path(__file__).resolve().parent; root = here.parents[2]; sys.path[:0] = [str(here.parent), str(root / 'reference/change')]
from fractions import Fraction as F
import second
from shared_made_up import *
what, where, *rest = sys.argv[1:]; where = pathlib.Path(where).resolve(); run = where if where.is_file() else where / 'source-change/run'
bad = 0
def report(text, wrong, of): global bad; bad += bool(wrong) or not of; print(f'{text}: {wrong} of {of} differ', flush=True)
THEMES = list(second.THEMES)
GROUPS = {t: second.groups(t) for t in THEMES}; CODES = {t: second.code_table(t) for t in THEMES}

def figures(region, files, ground):
    """The areas by theme, one pixel after another."""
    g = files[0].g; pixels = [(ground[r], [f.at(r, c) for f in files]) for r, c in g.pixels(region)]; out = []
    for t in THEMES:
        n = GROUPS[t]; sums = [0] * 16
        for area, v in pixels:
            v = [k if k <= 13 else 0 for k in v]
            sums[int(CODES[t][second.choose([n[k] for k in v[:3]])[0], second.choose([n[k] for k in v[3:]])[0]])] += area; sums[15] += area
        out.append([*sums[1:11], sums[14], sums[15], sum(sums[k] for k in second.TOTAL[t])])
    return out

def made(count, seed):
    rng = random.Random(seed); lines, want, seen = [], [], dict.fromkeys('holes parts beyond missing nothing'.split(), 0)
    def case(region, files, ground, answer, grids=None):
        lines.append(' '.join([region_words(region), *(f.words(grids and grids[i]) for i, f in enumerate(files)), ground.words()])); want.append(answer)
    def one():
        g = grid(rng); first = rng.randint(1990, 2020); late = first + 3 + rng.randint(0, 3)
        few = rng.choice([list(range(14)) + [14, 15, 77, 254, 255], [6, 8, 10, 12, 1], [0, 255, 6, 9], [6, 6, 6, 12, 8]])
        files = [File(y, g, [rng.choice(few) for _ in range(g.across * g.down)]) for y in (first, first + 1, first + 2, late, late + 1, late + 2)]
        region = outline(rng, g) if rng.random() < .97 else []; return g, region, files, Ground(rng, g.rows(region))
    for _ in range(count):
        g, region, files, ground = one(); answer = figures(region, files, ground)
        files[rng.randrange(6)].twice = True
        seen['holes'] += any(len(p) > 1 for p in region); seen['parts'] += len(region) > 1; seen['nothing'] += answer[0][11] == 0
        seen['beyond'] += any(not (0 <= r < g.down and 0 <= c < g.across) for r, c in g.pixels(region)); seen['missing'] += answer[0][10] > 0
        case(region, files, ground, ' '.join(f'{t},' + ','.join(map(str, a)) for t, a in enumerate(answer)))
    # Input with one fault. The rest of it is good, so each answer comes from that fault alone.
    faults = 0
    for _ in range(max(1, count // 25)):
        for fault in range(27):
            g, region, files, ground = one(); k = rng.randrange(1, 6); grids = [g] * 6; answer = None
            if not len(g.rows(region)): continue
            def other(**v): h = Grid(g.x, g.y, g.dx, g.dy, g.across, g.down); [setattr(h, *i) for i in v.items()]; return h
            if fault == 0: files[k].year += rng.choice([-1, 1]); answer = 'years'
            elif fault == 1: files = files[3:] + files[:3]; answer = 'years'
            elif fault == 2: late = files[3].year - files[2].year; [setattr(f, 'year', f.year - late) for f in files[3:]]; answer = 'years'      # the periods share a year
            elif fault == 22: files[0].year -= 1; answer = 'years'      # each period has a gap
            elif fault == 23: files[5].year += 1; answer = 'years'
            elif fault == 24: move = rng.choice([-1 - files[0].year, 10_000 - files[5].year, 2**62 - 1 - files[0].year]); [setattr(f, 'year', (f.year + move + 2**62) % 2**63 - 2**62) for f in files]; answer = 'years'
            elif fault == 25: ground.cells[rng.choice(g.rows(region)) - ground.first] = 0; answer = 'ground'
            elif fault == 26: files[5].twice = True; h = other(dy=g.dy / 2); grids[5] = h; answer = 'grids'
            elif fault in (3, 4, 5, 6):
                grids[k] = other(**[dict(x=g.x + g.dx / 1024), dict(y=g.y - g.dy), dict(dx=g.dx * 2), dict(dy=g.dy / 2)][fault - 3]); answer = 'grids'
            elif fault == 7: h = other(across=g.across + 1); files[k] = File(files[k].year, h, [1] * h.across * h.down); answer = 'grids'
            elif fault == 8: h = other(down=g.down + 1); files[k] = File(files[k].year, h, [1] * h.across * h.down); answer = 'grids'
            elif fault in (9, 10): files[rng.randrange(6)].extra = [1, -1][fault - 9]; answer = 'bytes'
            elif fault in (11, 12, 13): grids = [other(**[dict(dx=F(0)), dict(dy=-g.dy), dict(x='1/-101')][fault - 11])] * 6; answer = 'numbers'
            elif fault == 14: region[0][0][0] = ('1/-101', region[0][0][0][1]); answer = 'numbers'
            elif fault == 15: ground.first += 1 + max(0, g.rows(region)[0] - ground.first); answer = 'ground'
            elif fault == 16: ground.cells = ground.cells[:g.rows(region)[-1] - ground.first]; answer = 'ground'
            elif fault == 17: region[0][0].append((g.x + 50_000 * g.dx, region[0][0][0][1])); answer = 'too wide'
            elif fault == 18: region[0][0].append((region[0][0][0][0], g.y - 50_000 * g.dy)); answer = 'too high'
            elif fault == 19: region = [[[(x + 2 * 10**12 * g.dx, y) for x, y in ring] for ring in part] for part in region]; answer = 'too far'
            elif fault == 20: region.append([[(x + 41_000 * g.dx, y) for x, y in region[0][0]]]); answer = 'too wide'
            else: files = [File(f.year, g, f.values) for f in files]; files[0].extra = 3; files[1].extra = 3; answer = 'bytes'
            faults += 1; case(region, files, ground, 'refused ' + answer, grids)
    got = subprocess.run([str(run), 'cases'], input='\n'.join(lines) + '\n', capture_output=True, text=True)
    if got.returncode: print(got.stderr)
    got = got.stdout.split('\n')[:-1]; wrong = [i for i, (a, b) in enumerate(zip(got, want)) if a != b]
    print(f'{count} made-up watersheds, seed {seed}: {seen}')
    report('  areas of all themes', sum(i < count for i in wrong) + (len(got) != len(want)), count)
    report('  input that has to be refused, with its reason', sum(i >= count for i in wrong), faults)
    for i in wrong[:3]: print('   ', lines[i][:300], '\n    got ', got[i], '\n    want', want[i])

def through_files(seed):
    """The runner on files, with two choices of the earth. A total may differ by a square centimetre for each pixel."""
    rng = random.Random(seed); g, _, regions = world(rng); years = 2017, 2018, 2019, 2022, 2023, 2024
    values = {y: [rng.choice([0, 1, 2, 6, 7, 8, 9, 10, 11, 12, 13]) if rng.random() < .4 else rng.choice([6, 8, 1]) for _ in range(g.across * g.down)] for y in years}
    files = [File(y, g, [v or 255 for v in values[y]]) for y in years]; far = n = 0
    with tempfile.TemporaryDirectory() as t:
        t = pathlib.Path(t); boundaries(t, regions); [tif(t / f'{y}.tif', g, v) for y, v in values.items()]
        def go(earth, ys): return subprocess.run([str(run), earth, *map(str, (t, t / 'watersheds.json', t / 'layer.zip')), ','.join(map(str, ys)), str(t / 'out.csv')], capture_output=True, text=True)
        for earth in ('ellipsoid', 'sphere'):
            got = go(earth, years); rows = list(csv.reader(open(t / 'out.csv')))[1:] if got.returncode == 0 else []; print(got.stderr[:300], end='')
            want = [(u, k, a, len(g.pixels(o))) for u, o in regions.items() for k, a in enumerate(figures(o, files, Real_ground(g, earth == 'sphere')))]; n += len(want); far += abs(len(rows) - len(want))
            far += sum(row[:2] != [u, str(k)] or any(abs(int(x) - y) > pixels for x, y in zip(row[2:], a, strict=True)) for row, (u, k, a, pixels) in zip(rows, want))
        report('  themes of 30 watersheds from files, on two earths', far, n)
        wrong = [years[3:] + years[:3], (2018, 2017, *years[2:]), (*years[:4], 2024, 2023)]; answers = [go('sphere', ys) for ys in wrong]
        report('  years in a wrong order, as the files are named', sum(a.returncode == 0 or 'three years in a row' not in a.stderr for a in answers), len(wrong))

def real():
    out = where / 'source-change'; I = [str(where / 'india'), str(where / 'india/watersheds.json'), str(where / 'india/layer.zip')]
    pairs = '2017,2018,2019,2022,2023,2024', '2017,2018,2019,2023,2024,2025'
    for earth, years in (('ellipsoid', pairs[0]), ('sphere', pairs[1])):
        jobs = [subprocess.Popen([str(p), earth, *I, years, str(out / f'{name}-{earth}.csv')]) for name, p in (('joined', run), ('finished', where / 'change/run'))]
        if any(j.wait() for j in jobs): raise SystemExit('a runner stopped')
        a, b = (list(csv.reader(open(out / f'{n}-{earth}.csv'))) for n in ('joined', 'finished'))
        report(f'areas of the 114 watersheds, {years}, {earth}, against native/change', sum(p != q for r, s in zip(a, b) for p, q in zip(r, s)) + abs(len(a) - 685) + abs(len(b) - 685), 684 * 13)
    rows = {(r['uid'], int(r['theme'])): r for r in csv.DictReader(open(out / 'joined-sphere.csv'))}
    names = {'Urbanization': 'bu_bu w_bu tr_bu b_bu', 'Degradation': 'f_f f_bu f_ba f_sc', 'Deforestation': 'fo_fo fo_bu fo_fa fo_ba fo_sc',
             'Afforestation': 'fo_fo bu_fo fa_fo ba_fo sc_fo', 'CropIntensity': 'do_si tr_si tr_do si_do si_tr do_tr si_si do_do tr_tr', 'ShrubChange': 'sh_sh sh_fa sh_tr sh_bu sh_wa sh_ba'}
    for t, theme in enumerate(THEMES):
        layer = json.loads((where / f'change-data/published/{theme}.json').read_text())['features']; far = n = 0; most = 0
        for p in (f['properties'] for f in layer):
            for k, name in enumerate(names[theme].split(), 1):
                d = abs(int(rows[p['uid'], t][f'code_{k}']) / 1e8 - p[name]); n += 1; far += d > 2e-5; most = max(most, d)
        text = f'published areas of {theme} ({len(layer)} watersheds), more than 0.2 m2 apart'
        if theme in ('Deforestation', 'ShrubChange'): print(f'{text}: {far} of {n}, up to {most:.1f} ha. This layer does not belong to its own published raster: reference/change/README.md')
        else: report(text, far, n)

if what == 'made': count, seed = (int(v) for v in rest + ['3000', '1'][len(rest):]); made(count, seed); through_files(seed)
else: real()
print('no fault' if not bad else f'{bad} checks failed'); sys.exit(bad > 0)
