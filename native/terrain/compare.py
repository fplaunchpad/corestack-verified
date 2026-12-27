"""Compares the proved program with reference/terrain/second.py and with the published labels. A test,
not a proof. The exit code is not 0 when anything differs.

usage: compare.py RUN CENTRES.txt [PIXELS LANDFORM COARSE PUBLISHED] [CASES] [SEED]
PIXELS and COARSE are without .json, PUBLISHED is a folder with cluster.json, lulc_plain.json and
lulc_slope.json. With them, the 114 watersheds of Chintamani are compared. Always: small random watersheds
with one pixel in a row, made-up files of maps with several, and files that have to be refused."""
import csv, itertools, json, pathlib, random, subprocess, sys, tempfile
import numpy as np
root = next(p for p in pathlib.Path(__file__).resolve().parents if (p/'reference/terrain').is_dir()); sys.path.insert(0, str(root/'reference/terrain'))
import inputs, second
run, text, *rest = sys.argv[1:]
real = rest[:4] if rest and not rest[0].isdigit() else []; rest = rest[len(real):]
count, seed = (int(x) for x in rest + ['4000', '1'][len(rest):])
TIES = {'lowest': 'smallest', 'latest': 'latest', 'nothing': 'none'}; HA = 10**8
SIDES = ('plains', 'slopes'); NAMES = ('terrain', *SIDES); USED = {'terrain': range(5), **second.USED}
FIELDS = ('label', 'gap', 'slack', 'safe', 'whole', 'total', 'parts', 'shares')
PUBLISHED = {'terrain': ('cluster.json', 'terrainClusters'), 'plains': ('lulc_plain.json', 'LxP_cluster'), 'slopes': ('lulc_slope.json', 'LxS_cluster')}
FIVE = ['slopy_area', 'plain_area', 'ridge_area', 'valley_area', 'hill_slopes_area']

def table(path):
    rows = [l.split() for l in open(path)]; f = lambda n: tuple(tuple(map(int, r[1:])) for r in rows if r[0] == n)
    return {n: f(n) for n in NAMES}, f('with_plains')[0], f('with_slopes')[0], rows[0][2]

tables, *lists, zone = table(text)
base = second.DRAFT._replace(terrain=tables['terrain'], zone={s: tables[s] for s in SIDES}, plains=lists[0], slopes=lists[1])

def lead(name, shares, k):
    """The gap, the slack to the second nearest centre, and whether every lead is more than its slack."""
    centres = tables[name]; x = [shares[i] for i in USED[name]]; d = second.distances(x, centres)
    slack = lambda j: sum(2*max(b - a, 0) + abs(a - y) + abs(b - y) + 2 for y, a, b in zip(x, centres[k], centres[j]))
    rest = [j for j in range(len(d)) if j != k]
    if not rest: return -1, -1, True
    s = min(rest, key=lambda j: (d[j], j))
    return d[s] - d[k], slack(s), all(d[j] - d[k] > slack(j) for j in rest)

def expect(forms, sides, size, area_forms, area, ch):
    """The columns of the runner. `forms` has the area of each landform, `sides` those of the codes of
    second.py. Labels and shares are those of second.py. `free` gives the shares also when there is no label."""
    label, five = second.terrain_of(forms, ch); parts = [0]*5; free = ch._replace(limit=-1, plains=(0,), slopes=(0,))
    for l, a in forms.items():
        if second.kind(l) is not None: parts[second.kind(l)] += a
    out = {}
    def put(name, label, shares, whole, total, parts, absent):
        g = lead(name, shares, label) if label >= 0 else (-1, -1, absent)
        out[name] = (label, *g, whole, total, parts, shares or [-1]*len(parts))
    put('terrain', label, five, sum(parts), area_forms, parts, True); sure = out['terrain'][3]
    for s in SIDES:
        whole = sum(sides[s][k] for k in (*range(1, 9), 11)) + (0 if ch.own else sides[s][9])
        mine = second.side_of(s, sides[s], size, label, ch)[0]
        put(s, mine, second.side_of(s, sides[s], 0, 0, free)[1], whole, area, [sides[s][k] for k in range(1, 8)], sure or size <= ch.limit)
        if mine >= 0: out[s] = (*out[s][:3], out[s][3] and sure, *out[s][4:])
    return out

def read(row):
    out = {}
    for name in NAMES:
        n = lambda c: [int(v) for v in row[f'{name}_{c}'].split(';')]
        g = lambda c: int(row[f'{name}_{c}'])
        out[name] = (g('label'), g('gap'), g('slack'), row[f'{name}_safe'] == 'true', g('whole'), g('total'), n('parts'), n('shares'))
    return out

def row_sums(l, inside, ground): return {k: sum(int(n)*g for n, g in zip(((l == k) & inside).sum(1), ground)) for k in range(1, 12)}
def ground_of(inside, ground): return sum(int(n)*int(g) for n, g in zip(inside.sum(1), ground))

def areas(l, maps, ground, inside, ch, leave):
    """The areas of the codes of both sides. Land without a class in any year is moved to a ridge when it is to be
    left out: so it is in no divisor."""
    if leave:
        no_class = ~np.logical_or.reduce([(m >= 1) & (m <= 13) for m in maps])
        l = np.where(no_class & ((l == 5) | (l == 6)), 7, l)
    a = second.tally(l, maps, ground, inside, ch)
    return {s: a[s + '_areas'] for s in SIDES}

def start(files, years, tie, divisor, empty, limit, weight, out, text=text, zone=zone):
    return subprocess.run([run, 'maps', *map(str, files), years, str(text), zone, tie, divisor, empty, str(limit), weight, str(out)], capture_output=True, text=True)

bad = 0
def differ(files, windows, big, years, tie, divisor, empty, limit, weight, out, memo):
    """The number of differences between the runner and second.py, for one set of choices, and what the runner wrote."""
    r = start(files, years, tie, divisor, empty, limit, weight, out)
    if r.returncode: return {'stopped': 1}, {}, r.stderr[-300:]
    got = {r['uid']: r for r in csv.DictReader(open(out))}; wrong = {'number of watersheds': len(got) != len(windows)}
    ch = base._replace(tie=TIES[tie], own=divisor == 'own', limit=limit*HA); note = {}; have = {}
    for u, l, maps, ground, inside in windows:
        if u not in got: continue
        unit = lambda g: [1]*len(g) if weight == 'number' else g
        bl, bg, bi = big[u] if big else (l, ground, inside); key = u, years, tie, empty, weight; form = u, bool(big), weight
        if key not in memo: memo[key] = areas(l, maps, unit(ground), inside, ch, empty == 'leave')
        if form not in memo: memo[form] = row_sums(bl, bi, unit(bg)), ground_of(bi, unit(bg)), ground_of(inside, unit(ground)), ground_of(inside, ground)
        forms, area_forms, area, size = memo[form]
        want = expect(forms, memo[key], size, area_forms, area, ch); have[u] = read(got[u])
        for n in want:
            note[n] = note.get(n, 0) + (want[n][0] >= 0); note['safe ' + n] = note.get('safe ' + n, 0) + want[n][3]
            for f, x, y in zip(FIELDS, have[u][n], want[n]): wrong[f] = wrong.get(f, 0) + (x != y)
        wrong['size'] = wrong.get('size', 0) + (int(got[u]['size']) != size); note['at the least area'] = note.get('at the least area', 0) + (size == limit*HA)
    return {k: v for k, v in wrong.items() if v}, have, note

def chintamani(pixels, landform, coarse, published, t):
    """Real watersheds: the choices, the least area just below and above some of them, and the published labels."""
    global bad
    big = {u: (l, g, i) for u, l, g, i in inputs.coarse(pathlib.Path(coarse).parent)}; memo = {}; windows = {}
    load = lambda y: windows.setdefault(y, list(inputs.windows(pixels + '.json', landform, list(map(int, y.split(','))))))
    now = '2023,2024,2025'; size = sorted(ground_of(i, g)//HA for _, _, _, g, i in load(now))
    choices = [(now, 'lowest', 'both', 'count', 400, 'area', 30), (now, 'lowest', 'both', 'count', 400, 'area', 10), (now, 'lowest', 'both', 'count', 400, 'number', 30),
               (now, 'latest', 'own', 'count', 400, 'area', 30), ('2017,2018,2019', 'nothing', 'both', 'count', 400, 'area', 10)]
    choices += [(now, 'lowest', 'both', e, h, 'area', 30) for h in (size[0], size[0] + 1, size[len(size)//2], size[len(size)//2] + 1) for e in ('count', 'leave')]
    for y, tie, divisor, empty, limit, weight, grid in choices:
        wrong, have, note = differ((pixels, landform, coarse if grid == 30 else '-'), load(y), big if grid == 30 else None, y, tie, divisor, empty, limit, weight, f'{t}/o.csv', memo)
        bad += bool(wrong)
        print(f'{len(have)} watersheds, {y}, tie {tie}, divisor {divisor}, {empty}, above {limit} ha, {weight}, terrain at {grid} m: differ {wrong or 0}; {note}', flush=True)
        if (y, tie, divisor, empty, limit, weight, grid) == (now, 'lowest', 'both', 'count', 400, 'number', 30):
            for n, (file, key) in PUBLISHED.items():
                p = {f['properties']['uid']: f['properties'] for f in json.loads((pathlib.Path(published)/file).read_text())['features']}
                # A watershed without a label is not in the layer, or has -1 there.
                other = [u for u in have if int(p.get(u, {}).get(key, -1)) != have[u][n][0]] + [u for u in p if u not in have]
                far = max((abs(p[u][k]*100 - x) for u in have for k, x in zip(FIVE, have[u][n][7])), default=9) if n == 'terrain' else 0
                bad += bool(other) or len(have) != 114 or far > 1.000001
                print(f'  published {n} labels: {len(have) - len(other)} of 114 the same, {sum(h[n][0] >= 0 for h in have.values())} with a label' + (f'; largest gap of a share {far/100:.4f} points' if n == 'terrain' else ''))

def made_up(t, rng, number=60):
    """Files of maps with 1 to 6 rows of 1 to 9 pixels, and other maps of the landforms."""
    years = [2019, 2020, 2021, 2022, 2023]; fine, coarse = [], []; cover, form, rough = b'', b'', b''; windows, big = [], {}
    for k in range(number):
        def grid():
            h, w = rng.randint(1, 6), rng.randint(1, 9); few = rng.choices([5, 5, 5, 6, 6, 6, 8, *range(1, 12), 255], k=4)
            inside = np.array([[rng.random() < .85 for _ in range(w)] for _ in range(h)])
            return h, w, inside, np.where(inside, [[rng.choice(few) for _ in range(w)] for _ in range(h)], 254), [rng.choice([1, 2, 4, 10, 20])*HA//2 for _ in range(h)]
        h, w, inside, l, ground = grid(); few = rng.choices([*range(14), 6, 8, 10, 255, 0], k=6)
        maps = [np.where(inside, [[rng.choice(few) for _ in range(w)] for _ in range(h)], 254) for _ in years]
        fine.append({'uid': f'w{k}', 'width': w, 'at': len(cover), 'ground': ground}); cover += b''.join(m.astype('u1').tobytes() for m in maps); form += l.astype('u1').tobytes()
        windows.append((f'w{k}', l, maps, ground, inside))
        h, w, inside, l, ground = grid()
        coarse.append({'uid': f'w{k}', 'width': w, 'at': len(rough), 'ground': ground}); rough += l.astype('u1').tobytes(); big[f'w{k}'] = l, ground, inside
    def write(name, index, *files):
        d = t/name; d.mkdir(exist_ok=True)
        (d/'pixels.json').write_text(json.dumps({'years': years, 'windows': index[0]})); (d/'coarse.json').write_text(json.dumps({'years': [0], 'windows': index[1]}))
        for n, b in zip(('pixels.bin', 'landform.bin', 'coarse.bin'), files): (d/n).write_bytes(b)
        return d/'pixels', d/'landform.bin', d/'coarse'
    return years, windows, big, (fine, coarse), (cover, form, rough), write

def made(t, rng):
    global bad
    years, windows, big, index, files, write = made_up(t, rng); good = write('good', index, *files); memo = {}; out = t/'o.csv'
    sizes = [ground_of(i, g)//HA for _, _, _, g, i in windows if ground_of(i, g) % HA == 0]; total = {}; wrong = {}; changed = 0
    for tie, divisor, weight, rough in itertools.product(TIES, ('own', 'both'), ('area', 'number'), (True, False)):
        y = ','.join(map(str, sorted(rng.sample(years, 3)))); limit = rng.choice([0, *sizes, *sizes]); pick = [years.index(int(v)) for v in y.split(',')]; two = []
        for empty in ('count', 'leave'):
            w, have, note = differ((*good[:2], good[2] if rough else '-'), [(u, l, [m[k] for k in pick], g, i) for u, l, m, g, i in windows], big if rough else None, y, tie, divisor, empty, limit, weight, out, memo)
            if 'stopped' in w: print('made-up maps stopped:', note); bad += 1; return
            two.append(have)
            for k, v in w.items(): wrong[k] = wrong.get(k, 0) + v
            for k, v in note.items(): total[k] = total.get(k, 0) + v
        changed += sum(a[n][0] != b[n][0] for a, b in [(two[0][u], two[1][u]) for u in two[0]] for n in SIDES)
    seen = changed and total['at the least area'] and all(total[n] for n in NAMES); bad += bool(wrong) or not seen
    print(f'{48*len(windows)} made-up watersheds with several pixels in a row: differ {wrong or 0}; {total}; count and leave give another label in {changed}')

    # Files and choices that have to be refused, without a table.
    (fine, coarse), (cover, form, rough) = index, files; y3 = '2019,2020,2021'; inner = next(i for i, b in enumerate(form) if b != 254)
    edge = form.index(254); set_ = lambda b, i, v: b[:i] + bytes([v]) + b[i + 1:]
    lines = open(text).read().splitlines(); first = lambda n: next(i for i, l in enumerate(lines) if l.split()[0] == n)
    def centres(name, change): l = list(lines); change(l); p = t/f'{name}.txt'; p.write_text('\n'.join(l) + '\n'); return p
    twice = [fine[0], {**fine[1], 'uid': 'w0'}, *fine[2:]], [coarse[0], {**coarse[1], 'uid': 'w0'}, *coarse[2:]]
    cases = {
        'nothing changed': ({}, {}, False),
        'landforms a byte short': ({'form': form[:-1]}, {}, True), 'landforms a byte long': ({'form': form + b'\5'}, {}, True),
        'landform 12': ({'form': set_(form, inner, 12)}, {}, True), 'landform 0': ({'form': set_(form, inner, 0)}, {}, True), 'landform 253': ({'form': set_(form, inner, 253)}, {}, True),
        'a pixel outside in the landforms only': ({'form': set_(form, inner, 254)}, {}, True), 'a pixel inside in the landforms only': ({'form': set_(form, edge, 5)}, {}, True),
        'a pixel outside in one year only': ({'cover': set_(cover, next(i for i, b in enumerate(cover) if b != 254), 254)}, {}, True),
        'pixels a byte short': ({'cover': cover[:-1]}, {}, True), 'pixels a byte long': ({'cover': cover + b'\5'}, {}, True),
        'landforms of 30 m a byte short': ({'rough': rough[:-1]}, {}, True), 'landform 12 at 30 m': ({'rough': set_(rough, next(i for i, b in enumerate(rough) if b != 254), 12)}, {}, True),
        'a watershed missing at 30 m': ({'coarse': coarse[1:], 'rough': rough[coarse[1]['at']:]}, {}, True),
        'a watershed twice': ({'fine': twice[0]}, {}, True), 'a watershed twice at 30 m': ({'coarse': twice[1]}, {}, True),
        'years in reverse': ({}, {'years': '2021,2020,2019'}, True), 'the last two years exchanged': ({}, {'years': '2019,2021,2020'}, True), 'a year twice': ({}, {'years': '2019,2019,2020'}, True),
        'a year twice at the end': ({}, {'years': '2019,2020,2020'}, True), 'two years': ({}, {'years': '2019,2020'}, True), 'four years': ({}, {'years': '2019,2020,2021,2022'}, True), 'a year without a map': ({}, {'years': '2019,2020,2030'}, True),
        'another zone': ({}, {'zone': zone + '1'}, True), 'no first line': ({}, {'text': centres('a', lambda l: l.pop(0))}, True), 'a centre of the plains missing': ({}, {'text': centres('b', lambda l: l.pop(first('plains')))}, True),
        'a centre of the terrain twice': ({}, {'text': centres('c', lambda l: l.insert(2, l[1]))}, True), 'another unit': ({}, {'text': centres('d', lambda l: l.__setitem__(0, l[0].replace('10000', '100')))}, True),
        'a list missing': ({}, {'text': centres('e', lambda l: l.pop(first('with_slopes')))}, True), 'a label that is not there': ({}, {'text': centres('f', lambda l: l.__setitem__(first('with_plains'), 'with_plains 7'))}, True),
        'a coordinate too many': ({}, {'text': centres('g', lambda l: l.__setitem__(1, l[1] + ' 5'))}, True), 'a number in hexadecimal': ({}, {'text': centres('h', lambda l: l.__setitem__(first('with_plains'), 'with_plains 0x1'))}, True),
        'hectares below 0': ({}, {'limit': '-5'}, True), 'part of a hectare': ({}, {'limit': '400.5'}, True), 'another tie': ({}, {'tie': 'highest'}, True)}
    faults = []
    for name, (f, o, refused) in cases.items():
        get = {'fine': fine, 'coarse': coarse, 'cover': cover, 'form': form, 'rough': rough, **f}; out.unlink(missing_ok=True)
        o = {'years': y3, 'tie': 'lowest', 'divisor': 'both', 'empty': 'count', 'limit': 0, 'weight': 'area', **o}
        r = start(write('bad', (get['fine'], get['coarse']), get['cover'], get['form'], get['rough']), out=out, **o)
        if (r.returncode != 0) != refused or out.exists() == refused: faults.append(name)
    bad += bool(faults); print(f'{len(cases) - 1} inputs that have to be refused: not as expected {faults or 0}')

def small():
    """Random watersheds of second.py, one pixel in a row, with other pixels in the map of the terrain."""
    global bad
    rng = random.Random(seed); lines, wants = [], []
    for i, (sort, px) in enumerate(second.cases(count, seed, base._replace())):
        tie = rng.randrange(3); own = rng.randrange(2); empty = rng.randrange(2)
        ch = base._replace(tie=list(TIES.values())[tie], own=bool(own))
        other = [p for p in px if rng.random() < .8] if i % 2 else px
        forms, sides = {}, {s: {k: 0 for k in second.CODES} for s in SIDES}
        for p in other:
            if p.inside: forms[p.landform] = forms.get(p.landform, 0) + p.area
        size = sum(p.area for p in px if p.inside)
        for p in px:
            for s in SIDES:
                k = second.code(s, p.inside, p.landform, p.years, ch)
                # Land without a class in any year is left out, when that is the choice.
                if not empty and k in (9, 11) and not any(1 <= y <= 13 for y in p.years): k = 10
                sides[s][k] += p.area
        size += rng.choice((0, 0, 0, 1, -1))
        lines.append(' '.join(map(str, [tie, own, empty, ch.limit, size, len(other), *itertools.chain(*((p.landform, p.area, int(p.inside)) for p in other)),
            len(px), *itertools.chain(*((p.landform, *p.years, p.area, int(p.inside)) for p in px))])))
        wants.append(expect(forms, sides, size, sum(forms.values()), sum(p.area for p in px if p.inside), ch))
    answer = subprocess.run([run, 'cases', text, zone], input='\n'.join(lines) + '\n', capture_output=True, text=True, check=True).stdout.splitlines()
    names = [f'{n}_{c}' for n in NAMES for c in FIELDS]
    wrong = sum(l.split(',')[0] != '0' or read(dict(zip(names, l.split(',')[1:]))) != w for l, w in zip(answer, wants)) + abs(len(answer) - len(wants))
    bad += bool(wrong)
    print(f'{len(wants)} random watersheds, seed {seed}, with all ties, divisors and both ways for land without a class: {wrong} differ; labels '
          + ', '.join(f'{n} {sum(w[n][0] >= 0 for w in wants)}, safe {sum(w[n][3] for w in wants)}' for n in NAMES))

with tempfile.TemporaryDirectory() as t:
    made(pathlib.Path(t), random.Random(seed)); small()
    if real: chintamani(*real, t)
print('nothing differs' if not bad else f'{bad} parts differ'); sys.exit(bad > 0)
