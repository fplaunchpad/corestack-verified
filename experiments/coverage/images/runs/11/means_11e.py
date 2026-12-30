"""The answers of cells_11c.py against formulas: which mean of 16 cells, which weights in the line between four. No request is made."""
import json, math, pathlib, sys
sys.dont_write_bytecode = True; sys.path.insert(0, str(pathlib.Path(__file__).parent))
from places_11b import modis
PLACES = {'Garhwal': (79.3, 30.4), 'Assam': (94.9, 27.4)}       # as in cells_11c.py
f = json.loads(pathlib.Path(__file__).with_name('found.json').read_text()); GONE = -9999
def flat(v): v = [x for x in v if x != GONE]; return sum(v) / len(v) if v else GONE
def twice(q, i, j): return flat([flat([q[4*i+2*a+c][4*j+2*b+d] for c in (0, 1) for d in (0, 1)]) for a in (0, 1) for b in (0, 1)])
for band in ('Tair_f_inst', 'RootMoist_inst'):
    n = {}; worst = {'all there, 16 alike': 0, 'some missing, those there alike': 0, 'some missing, mean of four means of four': 0}; apart = []
    for k, r in f.items():
        if not k.startswith('cells') or isinstance(r, list): continue
        q, g = r['quarter'][band], r['degree'][band][::-1]      # rows of the whole-degree grid go from south to north
        for i in range(len(g)):
            for j in range(len(g[0])):
                sixteen = [q[4*i+a][4*j+b] for a in range(4) for b in range(4)]; there = sum(x != GONE for x in sixteen); n[there] = n.get(there, 0) + 1
                if (g[i][j] == GONE) != (there == 0): print('  one missing only', k, i, j, there); continue
                if not there: continue
                a, b = abs(flat(sixteen) - g[i][j]), abs(twice(q, i, j) - g[i][j])
                if there == 16: worst['all there, 16 alike'] = max(worst['all there, 16 alike'], a)
                else: worst['some missing, those there alike'] = max(worst['some missing, those there alike'], a); worst['some missing, mean of four means of four'] = max(worst['some missing, mean of four means of four'], b)
        c = r['counts'][band]; apart += [x for row in c for x in row if x not in (8, GONE, 0)]
    print(band, 'cells by the number of the 16 with a value:', dict(sorted(n.items()))); [print(f'   {k}: largest difference {v:.6f}') for k, v in worst.items()]; print('   cells of GLDAS with a number in some of the 8 images only:', len(apart))
for k, r in f.items():
    if not k.startswith('line ') or 'error' in r: continue
    far = {'leave': 0, 'pet': 0}; count = {'four': 0, 'some': 0, 'none': 0}; m = 0
    for at, (a, b) in enumerate(zip(r, f['cells ' + k[5:]])):
        C, L = a['x'] - .5, a['y'] - .5; i, j = math.floor(C), math.floor(L); u, w = C - i, L - j; cells = [((1-u)*(1-w), i, j), (u*(1-w), i+1, j), ((1-u)*w, i, j+1), (u*w, i+1, j+1)]
        v = [(p, (x * 7919 + y * 104729) % 1000 + 1) for p, x, y in cells if (x + 3 * y) % 7]; t = sum(p * z for p, z in v) / sum(p for p, _ in v) if v else GONE; count['four' if len(v) == 4 else 'some' if v else 'none'] += 1; far['leave'] = max(far['leave'], abs(t - a['holes']))
        if at % 12 and 'first' in b and 'pet' in a:             # the first of each 12 points lies on the edge of two rows, so its nine cells are not told
            z = b['first']; o = PLACES[k[5:]]; X, Y = (math.floor(q) for q in modis(o[0] + .0031 * (at // 12), o[1] + .0027 * (at % 12))); v = [(p, z[y - Y + 1][x - X + 1]) if abs(y - Y) < 2 and abs(x - X) < 2 else (p, None) for p, x, y in cells]
            if any(q is None for _, q in v): continue
            v = [(p, q) for p, q in v if 0 <= q <= 32700]; t = sum(p * q for p, q in v) / sum(p for p, _ in v) / 8 if v else GONE; m += 1; far['pet'] = max(far['pet'], abs(t - a['pet']))
    print(k, 'cells there:', count, f"; made-up image with holes, line over those there: {far['leave']:.1e}; PET of one date at {m} pixels: {far['pet']:.1e}")
r = f['through']; print('through a scene, in pixels of the scene:', max(max(abs(a['seen_X'] - (math.floor(a['X']) + .5)), abs(a['seen_Y'] - (math.floor(a['Y']) + .5))) for a in r), 'from the centre of the pixel that holds the output pixel, for', len(r), 'pixels')
R = {0: 0, 1: 64, 2: 128, 3: 191, 4: 255}
def groups(q, i, j): return [[x for c in (0, 1) for e in (0, 1) for x in [q[4*i+2*a+c][4*j+2*b+e]] if x != GONE] for a in (0, 1) for b in (0, 1)]
def cell(q, i, j):
    """the number and the weight of a whole-degree cell: four groups of four, weighted with R, then the sum of the weights over 4"""
    g = groups(q, i, j); d = sum(R[len(v)] for v in g); return (sum(R[len(v)] * sum(v) / len(v) for v in g if v) / d, d) if d else (GONE, 0)
for band in ('Tair_f_inst', 'RootMoist_inst'):
    far = 0; n = 0
    for k, r in f.items():
        if k.startswith('cells') and isinstance(r, dict):
            q, g = r['quarter'][band], r['degree'][band][::-1]
            for i in range(len(g)):
                for j in range(len(g[0])):
                    v = cell(q, i, j)[0]; assert (v == GONE) == (g[i][j] == GONE); n += v != GONE; far = max(far, abs(v - g[i][j]))
    print(f'{band}: in two steps of four, a group with 1, 2, 3 or 4 numbers weighs 64, 128, 191 or 255: largest difference {far:.6f} at {n} cells')
if 'coast' in f and 'error' not in f['coast']:
    points, masks = f['coast']; q = f['cells south India']['quarter']
    for band in ('Tair_f_inst', 'RootMoist_inst'):
        far = {'each cell alike': 0, 'by the mask': 0}; n = 0; gone = 0; m = masks['mask_' + band][::-1]
        for a in points:
            x, y = a['longitude'] - 74 - .5, 15 - a['latitude'] - .5; j, i = math.floor(x), math.floor(y); u, w = x - j, y - i; c = [((1-u)*(1-w), i, j), (u*(1-w), i, j+1), ((1-u)*w, i+1, j), (u*w, i+1, j+1)]
            if not (0 <= i and i + 1 < 8 and 0 <= j and j + 1 < 9): continue
            v = [(p, cell(q[band], y, x)[0], m[y][x]) for p, y, x in c]; v = [t for t in v if t[1] != GONE]
            if not v: gone += ('line_' + band) not in a; continue
            if ('line_' + band) not in a: print('  no line at', a); continue
            n += len({t[2] for t in v}) > 1 or any(t[2] < 1 for t in v); s = a['line_' + band]
            far['each cell alike'] = max(far['each cell alike'], abs(sum(p * z for p, z, _ in v) / sum(p for p, *_ in v) - s)); far['by the mask'] = max(far['by the mask'], abs(sum(p * z * h for p, z, h in v) / sum(p * h for p, _, h in v) - s))
        print(f'{band}: line between whole-degree cells at the coast, {n} points beside a cell that is not full, {gone} without any:', far)
