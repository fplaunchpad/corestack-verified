#!/usr/bin/env python3
"""Compares the proved program with the program that another author wrote from the rule alone (reference/sites/rule_1.py).

    against_reference.py SEED COUNT [REFERENCE]

COUNT made-up cases for each of the seven kinds, from that folder's generator. REFERENCE is another folder with its files, such as a copy with a
mistake in it. Every number is compared, and the reason of each refusal. Left out, and counted: a T below 0, which the format cannot hold, and all but
two of the lists of more than 1,000,000 things of each kind, which have to be written out. A map with rows of different length is written with all rows
as long as the first wrong one, and a factor of -1, which means missing in the format, as -2. Three cases are added in which a length and the densities
are exactly at a half."""
import collections, fractions, pathlib, struct, subprocess, sys, tempfile
sys.dont_write_bytecode = True; root = pathlib.Path(__file__).resolve().parents[2]
seed, count = int(sys.argv[1]), int(sys.argv[2]); sys.path.insert(0, sys.argv[3] if len(sys.argv) > 3 else str(root / 'reference/sites')); import made_up, rule_1 as one
PROGRAM, M = root / 'native/build/recharge/recharge', -10**18; made_up.KINDS[:] = [k for k in made_up.KINDS if k[0].startswith('1.')]; assert len(made_up.KINDS) == 7
FIRST = {'1.2 streams': 21, '1.3 pixels': 31, '1.4 rock': 41, '1.5 potential': 51, '1.6 clart': 61, '1.6 squares': 81, '1.7 yields': 71}; REASONS = {k[0]: k[3].split(', ') for k in made_up.KINDS}
done = collections.Counter(); large = collections.Counter()

def claimed(v): return isinstance(v, made_up.Claimed)
def corners(ring): return [len(ring), *(v for c in ring for v in c)]
def parts(ps): return [len(ps), *(v for p in ps for v in corners(p))]
def outline(o): return [len(o), *(v for p in o for v in parts(p))]
def text(t): return [-1] if t is None else [len(t), *map(ord, t)]
def missing(v, mark=-1): return mark if v is None else v

def line(kind, c):
    """The numbers of the line that asks for the case, or None when it is left out."""
    if kind == '1.2 streams':
        total = one.size_of_outline(c['outline']) + len(c['lines']) + sum(len(ps) + sum(map(len, ps)) for _, ps in c['lines'])
        head = [2, c['kx'], c['ky'], c['area'], c['times'], total]
        return head if total > 10**8 else head + outline(c['outline']) + [len(c['lines']), *(v for order, ps in c['lines'] for v in [order, *parts(ps)])]
    if kind == '1.3 pixels':
        total = len(c['outlines']) + sum(one.size_of_outline(o) for o, _ in c['outlines'])
        head = [3, c['side'], ['cut', 'whole'].index(c['edge']), ['centre', 'touched'].index(c['take']), total]
        return head if total > 10**8 else head + [len(c['outlines']), *(v for o, value in c['outlines'] for v in [missing(value, M), *outline(o)])]
    lists = {'aquifers': (None, None, None, None), 'may': 1} if kind == '1.4 rock' else {'texts': None}; c = dict(c)
    for name, entry in lists.items():
        if claimed(c[name]):
            large[kind, name] += 1
            if large[kind, name] > 2: return None
            c[name] = [entry] * len(c[name])
    if kind == '1.4 rock':
        return [4, ['word', 'part'].index(c['how']), c['skip'], c['once'], *(v for t in c['rock'] for v in text(t)), len(c['aquifers']),
                *(v for *ts, factor in c['aquifers'] for v in [*(w for t in ts for w in text(t)), -2 if factor == -1 else missing(factor)]), len(c['may']), *c['may']]
    return [7, ['top', 'middle'].index(c['take']), len(c['texts']), *(v for t in c['texts'] for v in text(t))]

def expected(kind, a):
    if isinstance(a, dict) and 'refused' in a: return [FIRST[kind] + REASONS[kind].index(a['refused']), *([a['place']] if a['refused'] == 'Text' else [])]
    if kind == '1.2 streams': return [0, *a['lengths'], a['other'], *map(missing, [a['plain'], *a['orders'], a['weighted']])]
    if kind == '1.3 pixels': return [0, a['rows'], a['cols'], *(missing(v, M) for row in a['values'] for v in row)]
    if kind == '1.4 rock': return [0, a['number'], a['score'], missing(a['rock_class']), int(a['open'])]
    if kind == '1.6 squares': return [0, *(v for row in a for v in row)]
    return [0, *(missing(v, {'1.5 potential': 0, '1.6 clart': 255}.get(kind, -1)) for v in a)]

def file_of(kind, c, i):
    """The bytes that ask for the case, or None when it is left out. A T is written as a fraction that is not always in lowest terms."""
    if kind == '1.5 potential':
        own, (lo, hi) = c['limits'] == 'own', (0, 0) if c['limits'] == 'own' else c['limits']
        return struct.pack('<4q', 1 - own, lo, hi, len(c['pixels'])) + b''.join(struct.pack('<qBBB', missing(d, M), g, missing(l, 2), missing(r, 0)) for g, d, l, r in c['pixels'])
    if kind == '1.6 clart':
        if any(T is not None and T < 0 for *_, T in c['pixels']): return None
        out = struct.pack('<4q', ['leave', 'fill'].index(c['gap']), int(c['top'] != 'own'), 0 if c['top'] == 'own' else c['top'], len(c['pixels']))
        for g, p, T in c['pixels']:
            T = None if T is None else fractions.Fraction(T); by = i % 3 + 1
            out += bytes([g, missing(p, 0)]) + b''.join((v * by).to_bytes(16, 'little') for v in ((0, 0) if T is None else (T.numerator, T.denominator)))
        return out
    rows = c['heights']; wide = next((len(row) for row in rows if len(row) != c['W']), max(c['W'], 0)); cells = [missing(v, -10**6) for row in rows for v in (row + [0] * wide)[:wide]]
    return struct.pack(f"<6q{len(c['east']) + len(c['south'])}q{len(cells)}i", c['H'], c['W'], len(c['east']), len(c['south']), len(rows), wide, *c['east'], *c['south'], *cells)

def told(kind, data):
    (d / 'in').write_bytes(data); (d / 'out').unlink(missing_ok=True)
    p = subprocess.run([PROGRAM, {'1.5 potential': 'potential', '1.6 clart': 'clart', '1.6 squares': 'heights'}[kind], d / 'in', d / 'out'], capture_output=True, text=True)
    if p.returncode == 2: assert not (d / 'out').exists(); return [int(p.stdout.split()[0])]
    assert p.returncode == 0, (p.returncode, p.stdout, p.stderr); out = (d / 'out').read_bytes()
    if kind != '1.6 squares': return [0, *out]
    pairs = [(int.from_bytes(out[k:k + 16], 'little'), int.from_bytes(out[k + 16:k + 32], 'little')) for k in range(0, len(out), 32)]
    return [0, *(None if pair == (0, 0) else fractions.Fraction(*pair) for pair in pairs)]

def halves():
    """Lengths of 0.5 mm, of an order and of another one, and a plain density at a half; then one of 38.5 mm with the density of its order at a half."""
    D = one.DEGREE; box = [[[(0, 0), (D, 0), (D, D), (0, D)]]]
    for order, ky, area in ((1, 1, 10**10), (12, 1, 10**10), (1, 77, 12 * 10**10)):
        c = dict(outline=box, kx=1, ky=ky, area=area, lines=[(order, [[(D // 4, 0), (D // 4, D // 2)]])], times=1); a = one.streams(**c)
        assert one.length_of((0, 0), (0, D // 2), 1, ky) == 500 * ky; yield '1.2 streams', c, a

wrong, lines, total = 0, [], 0
def look(kind, case, got, want):
    global wrong
    done[f'{kind}, ' + (f'refused {want[0]}' if want[0] else 'answered')] += 1
    if got != want:
        wrong += 1
        if wrong < 6: print('DIFFERS', kind, str(case)[:400], 'program', str(got)[:250], 'reference', str(want)[:250])
with tempfile.TemporaryDirectory() as d:
    d = pathlib.Path(d)
    with open(d / 'lines', 'w') as f:
        for i, (kind, c, a) in enumerate([*made_up.cases(seed, count), *halves()]):
            total += 1; data = line(kind, c) if kind in ('1.2 streams', '1.3 pixels', '1.4 rock', '1.7 yields') else file_of(kind, c, i)
            if data is None: done['left out: ' + kind] += 1
            elif isinstance(data, bytes): look(kind, c, told(kind, data), expected(kind, a))
            else: f.write(' '.join(map(str, data)) + '\n'); lines.append((kind, str(c)[:400] if len(data) < 10**5 else 'a long list', expected(kind, a)))
    subprocess.run([PROGRAM, d / 'lines', d / 'out'], check=True, capture_output=True)
    with open(d / 'out') as f:
        for case in lines: look(case[0], case[1], [int(w) for w in next(f).split()], case[2])
        assert f.read() == ''
assert total == 7 * count + 3
for k, n in sorted(done.items()): print(f'{n:7}  {k}')
print(f"{wrong} of {total - sum(n for k, n in done.items() if k.startswith('left out'))} differ"); sys.exit(wrong > 0)
