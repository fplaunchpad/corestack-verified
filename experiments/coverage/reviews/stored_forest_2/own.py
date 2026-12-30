"""Section 3 of rule_8.md from its words, and made-up questions: own.py PROGRAM SEED COUNT. Trees are lists of nodes or bytes. Uses nothing of the repository."""
import math, pathlib, random, subprocess, sys, tempfile, collections
from fractions import Fraction as Q
from decimal import Decimal, getcontext
sys.set_int_max_str_digits(0); getcontext().prec = 90
NAMES = 'MSAVI NDMI NDVI NDWI SAVI NDBI NDIIB7 Albedo LST Rainf_tavg RootMoist_inst SoilMoi0_10cm_inst CanopInt_inst AvgSurfT_inst Qair_f_inst Wind_f_inst Psurf_f_inst SoilTMP0_10cm_inst Qsb_acc Swnet_tavg Lwnet_tavg Qg_tavg Qh_tavg Qle_tavg SWdown_f_tavg Tair_f_inst'.split()
B = 10**9; H12 = 12 * 3600 * 1000; D = set('0123456789')
def number(w, places):
    """A used number in units of its last allowed place."""
    s = -1 if w[:1] == '-' else 1; w = w[1:] if s < 0 else w; a, dot, b = w.partition('.')
    if not a or set(a) - D or set(b) - D or (dot and not b) or len(b) > places: return None
    return s * int(a + b.ljust(places, '0'))
def loose(w): return w.count('.') < 2 and set(w) <= D | {'.'} and bool(set(w) & D)
def node_of(line):
    """(k, blanks, question, V, star) of one line, by its words from both ends."""
    bare = line.lstrip(' '); blanks = len(line) - len(bare); w = bare.split(' '); star = w[-1] == '*'; w = w[:-1] if star else w
    k = w[0] if w else ''
    if k[-1:] != ')' or not k[:-1] or set(k[:-1]) - D or k[0] == '0': return None
    k = int(k[:-1])
    if len(w) > 1 and w[1] == 'root':
        if len(w) != 6 or w[5][:1] != '(' or w[5][-1:] != ')' or len(w[5]) < 3 or not loose(w[5][1:-1]): return None
        ask, n, e, v = None, *w[2:5]
    else:
        if len(w) != 7 or w[1] not in NAMES or w[2] not in ('<=', '>') or number(w[3], 9) is None: return None
        ask, n, e, v = tuple(w[1:4]), *w[4:7]
    if not loose(n) or not loose(e): return None
    if star: v = number(v, 6); return None if v is None else (k, blanks, ask, v, True)
    return (k, blanks, ask, None, False) if loose(v[1:] if v[:1] == '-' else v) else None
def nodes_of(text):
    t = text.decode('latin-1'); l = t.split('\n')
    if l[-1] != '': return None
    rows = [node_of(x) for x in l[:-1]]
    if None in rows or not rows: return None
    by = {}
    for i, r in enumerate(rows):
        if r[0] in by: return None
        by[r[0]] = i
    if 1 not in by: return None
    size = {}
    for k in sorted(by, reverse=True): size[k] = 1 + size.get(2 * k, 0) + size.get(2 * k + 1, 0)
    out = [None] * len(rows)
    for k, i in by.items():
        _, blanks, ask, v, star = rows[i]
        if blanks != 2 * (k.bit_length() - 1) or (ask is None) != (k == 1): return None
        if k > 1:
            up = by.get(k // 2)
            if up is None or rows[up][4] or ask[1] != ('<=' if k % 2 == 0 else '>'): return None
            # the first child stands behind its parent, the second behind all below the first
            if i != up + 1 + (size.get(k - 1, 0) if k % 2 else 0): return None
        a, b = by.get(2 * k), by.get(2 * k + 1)
        if star:
            if a is not None or b is not None: return None
            out[i] = (v,)
        else:
            if a is None or b is None or rows[a][2] is None or rows[b][2] is None or (rows[a][2][0], rows[a][2][2]) != (rows[b][2][0], rows[b][2][2]): return None
            out[i] = (NAMES.index(rows[a][2][0]), number(rows[a][2][2], 9), a, b)
    return out
def wrong_tree(t):
    n = len(t)
    if not 1 <= n <= 100000: return True
    parents = [0] * n
    for i, v in enumerate(t):
        if len(v) == 1:
            if abs(v[0]) > B: return True
        else:
            if not 0 <= v[0] < 26 or abs(v[1]) > 10**18: return True
            for c in v[2:]:
                if not i < c < n: return True
                parents[c] += 1
    return parents[0] != 0 or any(p != 1 for p in parents[1:])
def rat(u, v): return Q(u - v, u + v) if u + v else Q(0)
def answer(q):
    img, zones, pix = q['images'], q['zones'], q['pixels']; x1, x2, y1, y2 = q['place']
    forests = [(z, [nodes_of(t) if isinstance(t, bytes) else t for t in l]) for z, l in q['forests']]
    if len(img) > 100 or len(zones) > 20 or len(forests) > 20: return [11]
    if any(v is not None and not 0 <= v < 65536 for p in pix for v in p[2:]): return [12]
    ts = [t for t, _ in img]
    if any(abs(t) > 10**14 for t in ts + [q['time']]) or any(a >= b for a, b in zip(ts, ts[1:])): return [13]
    if any(v is not None and abs(v) > 10**18 for _, l in img for c in l for v in c): return [14]
    if any(abs(v) > 10**12 for v in q['place']) or x1 >= x2 or y1 >= y2 or any(not (x1 <= p[0] <= x2 and y1 <= p[1] <= y2) for p in pix): return [15]
    fz = [z for z, _ in forests]
    if any(not 1 <= z <= 100 for z in zones + fz) or len(set(zones)) < len(zones) or len(set(fz)) < len(fz): return [16]
    if any(not 1 <= len(l) <= 1000 or any(t is None or wrong_tree(t) for t in l) for _, l in forests): return [17]
    if not (1 <= q['a'] <= B and 1 <= q['b'] <= B): return [18]
    out = [0]
    for p in pix: out += one(q, forests, p)
    return out
def features(q, p):
    """The features 1 to 25 and the two parts of feature 0, or the reason why there are none."""
    b1, b2, b3, b4, b5, b6, b7, t = v = p[2:]
    if None in v: return 3
    day = [l for s, l in q['images'] if -H12 <= s - q['time'] < H12]
    if not day: return 4
    x1, x2, y1, y2 = q['place']; fx, fy = Q(p[0] - x1, x2 - x1), Q(p[1] - y1, y2 - y1)
    parts = [(1 - fx) * (1 - fy), fx * (1 - fy), (1 - fx) * fy, fx * fy]; weather = []
    for k in range(17):
        s = w = Q(0)
        for c in range(4):
            got = [l[k][c] for l in day if l[k][c] is not None]
            if parts[c]:
                if got: s += parts[c] * Q(sum(got), len(got)); w += parts[c]
                elif not q['leave']: return 5
        if not w: return 5
        weather.append(s / w / B)
    return [((2 * b5 + 1), (2 * b5 + 1)**2 - 8 * (b5 - b4)), rat(b5, b6), rat(b5, b4), rat(b3, b5), Q(3, 2) * (b5 - b4) / (b5 + b4 + Q(1, 2)), rat(b6, b5), rat(b5, b7), (Q(356 * b1 + 130 * b2 + 373 * b3 + 85 * b4 + 72 * b5, 1000) - Q(18, 1000)) / Q(1016, 1000), Q(341802, 10**8) * t + 149] + weather
def low(F, f, limit):
    if f: return F[f] <= Q(limit, B)
    m, under = F[0]; r = math.isqrt(under)
    if r * r == under: return Q(m - r, 2) <= Q(limit, B)
    return (m - Decimal(under).sqrt()) / 2 < Decimal(limit) / B
def one(q, forests, p):
    if not q['zones']: return [None, 1, None]
    z = q['zones'][0]; trees = next((l for y, l in forests if y == z), None)
    if trees is None: return [None, 2, z]
    F = features(q, p)
    if isinstance(F, int): return [None, F, z]
    total = 0
    for tr in trees:
        i = 0
        while len(tr[i]) > 1: f, limit, a, b = tr[i]; i = a if low(F, f, limit) else b
        total += tr[i][0]
    return [math.floor(Q(total * q['a'], len(trees) * q['b']) + Q(1, 2)), 0, z]
# ---- the line of a question, and questions
def words(q):
    l = [q['leave'], q['a'], q['b'], q['time'], *q['place'], len(q['zones']), *q['zones'], len(q['images'])]
    for t, w in q['images']: l += [t, *(v for c in w for v in c)]
    l.append(len(q['forests']))
    for z, ts in q['forests']:
        l += [z, len(ts)]
        for t in ts: l += [-1, len(t), *t] if isinstance(t, bytes) else [len(t), *(w for n in t for w in ((0, *n) if len(n) == 1 else (1, *n)))]
    return ' '.join('M' if v is None else str(v) for v in l + [len(q['pixels']), *(v for p in q['pixels'] for v in p)])
def shape(r, depth):
    """A drawn tree: ('leaf', V) or (name, limit, low, high), with the numbers as they are written."""
    if depth == 0 or r.random() < .25: return ('leaf', written(r, 6, r.choice((0, 1, -1, 25, 1000, -1000, r.randint(-1000, 1000)))))
    return (r.choice(NAMES), None, shape(r, depth - 1), shape(r, depth - 1))
def written(r, places, whole):
    n = r.choice((0, 0, 1, 3, places)); w = str(abs(whole)); w = '0' * r.choice((0, 0, 0, 1, 5)) + w; part = ''.join(r.choice('0123456789') if abs(whole) < 1000 else '0' for _ in range(n))
    return ('-' if whole < 0 or r.random() < .05 else '') + w + ('.' + part if n else '')
def extra(r): return r.choice(('9', '0', '3.', '.7', '12.5', '000', '99999999999999999999'))
def lines(r, t, k=1, ask='root'):
    front = '  ' * (k.bit_length() - 1) + f'{k}) {ask} {extra(r)} {extra(r)} '; tail = f' ({extra(r)})' if k == 1 else ''
    if t[0] == 'leaf': return [front + t[1] + tail + ' *']
    return [front + r.choice(('', '-')) + extra(r) + tail] + lines(r, t[2], 2 * k, f'{t[0]} <= {t[1]}') + lines(r, t[3], 2 * k + 1, f'{t[0]} > {t[1]}')
def listed(t):
    """The nodes in the order of the lines."""
    out = []
    def go(t):
        i = len(out); out.append(None)
        if t[0] == 'leaf': out[i] = (number(t[1], 6),); return i
        a = go(t[2]); b = go(t[3]); out[i] = (NAMES.index(t[0]), number(t[1], 9), a, b); return i
    go(t); return out
def fill(r, t, near):
    if t[0] == 'leaf': return t
    v = near(NAMES.index(t[0])); s = '-' if v < 0 else ''; w = f'{abs(v):010d}'; a, b = w[:-9], w[-9:]
    if r.random() < .5: b = b.rstrip('0')
    return (t[0], s + a + ('.' + b if b else ''), fill(r, t[2], near), fill(r, t[3], near))
def damage(r, s):
    """One change of a text, of 14 kinds. Some leave it a good one."""
    if s.count('\n') < 1: return s + '\n'
    l = s.split('\n')[:-1]; i = r.randrange(len(l)); j = r.randrange(len(l)); c = r.randrange(len(s)); kind = r.randrange(14); w = l[i].split(' ')
    if kind == 0: return s[:c] + s[c + 1:]
    if kind == 1: return s[:c] + r.choice(' .-0159*)(<>=\n\t\r#\x00\xa0\xff+eE_') + s[c:]
    if kind == 2: return s[:c] + r.choice(' .-0159*)(<>=\n\tNDVI') + s[c + 1:]
    if kind == 3: del l[i]
    if kind == 4: l.insert(i, l[j])
    if kind == 5: l[i], l[j] = l[j], l[i]
    if kind == 6: l[i] = '  ' + l[i]
    if kind == 7: return s[:-1]
    if kind == 8: return s + r.choice(('\n', ' ', s, '\r'))
    if kind == 9: x = r.randrange(len(w)); y = r.randrange(len(w)); w[x], w[y] = w[y], w[x]; l[i] = ' '.join(w)
    if kind == 10: l[i] = l[i][:-2] if l[i].endswith(' *') else l[i] + ' *'
    if kind == 11: l[i] = l[i].replace('NDVI', 'NDWI').replace('<=', '<').replace('LST', 'lst')
    if kind == 12: l = [x.replace(' <= ', ' <  ') for x in l] if r.random() < .5 else [x.replace('0 ', '00 ', 1) for x in l]
    if kind == 13 and ')' in l[i]: w = l[i].split(')', 1); l[i] = w[0] + r.choice(('0)', ' )', '))', '')) + w[1]
    return ''.join(x + '\n' for x in l)
def question(r):
    small = r.random() < .5; band = lambda: r.randint(0, 5) if small else r.choice((0, 65535, r.randint(5000, 40000))); n = r.choice((1, 1, 2, 4)); x1, y1 = r.randint(-9, 5), r.randint(-9, 5); x2, y2 = x1 + r.randint(1, 5), y1 + r.randint(1, 5)
    t = r.choice((0, 10**12, -5)); times = sorted({t + r.choice((-H12, H12, H12 - 1, -H12 - 1, 0, r.randint(-2 * H12, 2 * H12))) for _ in range(r.choice((1, 2, 3, 5)))}); hole = r.choice((0, 0, .02, .3))
    val = lambda: None if r.random() < hole else r.choice((r.randint(-3, 3), r.randint(-3, 3) * B, r.randint(0, 400 * B)))
    q = dict(leave=r.randint(0, 1), a=r.choice((1, 1, 7, B)), b=r.choice((1, 10**4, 3, B)), time=t, place=[x1, x2, y1, y2], zones=r.sample(range(1, 5), r.choice((0, 1, 1, 2))), images=[(s, [[val() for _ in range(4)] for _ in range(17)]) for s in times], forests=[],
             pixels=[[r.randint(x1, x2), r.randint(y1, y2), *(None if r.random() < .01 else band() for _ in range(8))] for _ in range(n)])
    known = [features(dict(q, leave=1), p) for p in q['pixels']]
    def near(f):
        """The smallest limit that a feature of some pixel does not pass, or one beside it."""
        F = r.choice(known)
        if r.random() < .3 or isinstance(F, int): return r.randint(-3 * B, 3 * B)
        m, under = F[0]; v = math.ceil(F[f] * B) if f else math.ceil((m - Decimal(under).sqrt()) / 2 * B)
        return v + r.choice((0, 0, -1, 1))
    done = 'good'; forests = []
    for z in r.sample(range(1, 5), r.choice((0, 2, 4, 4))):
        ts = []
        for _ in range(r.choice((1, 2, 3))):
            d = fill(r, shape(r, r.choice((0, 1, 2, 4))), near); s = ''.join(l + '\n' for l in lines(r, d)); x = r.random()
            if x < .3: ts.append(listed(d))
            elif x < .9: ts.append(s.encode('latin-1'))
            else:
                s = damage(r, s); done = 'damaged'
                if r.random() < .2: s = damage(r, s)
                ts.append(s.encode('latin-1'))
        forests.append((z, ts))
    q['forests'] = forests
    for _ in range(r.choice((0, 0, 0, 0, 1, 2))):     # another fault, or two
        done += '+'; k = r.randrange(9)
        if k == 0: q['zones'] = q['zones'] + r.choice(([0], [101], [3, 3]))
        if k == 1: q['a'] = r.choice((0, B + 1, -1))
        if k == 2: q['pixels'][0][r.randint(2, 9)] = r.choice((-1, 65536))
        if k == 3: q['images'] = q['images'] + [q['images'][-1]]
        if k == 4: q['images'][0][1][r.randrange(17)][r.randrange(4)] = r.choice((-1, 1)) * (10**18 + r.randint(0, 1))
        if k == 5: q['place'][r.randrange(4)] = r.choice((-10**12 - 1, 10**12 + 1, 0))
        if k == 6: q['zones'] = list(range(1, 22))
        if k == 7 and forests: forests.append((r.choice((forests[0][0], 101)), forests[0][1]))
        if k == 8 and forests: forests[r.randrange(len(forests))][1].append(r.choice(([], b'', [(1,), (2,)], [(2, 0, 1, 1), (1,), (2,)], [(B + 1,)], b'1) root 9 9 1000.000001 (9) *\n', b'1) root 9 9 1 (9) *\n  2) LST <= 1 9 9 1 *\n')))
    return done, q
if __name__ == '__main__':
    program, seed, count = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]); r = random.Random(seed); asked = [question(r) for _ in range(count)]; wrong = 0; seen = collections.Counter()
    with tempfile.TemporaryDirectory() as d:
        i, o = pathlib.Path(d) / 'i', pathlib.Path(d) / 'o'; i.write_text(''.join(words(q) + '\n' for _, q in asked)); subprocess.run([program, i, o], check=True, capture_output=True); got = o.read_text().splitlines()
    assert len(got) == count
    for (name, q), g in zip(asked, got):
        a = answer(q); g = [None if w == 'M' else int(w) for w in g.split()]; seen[name.replace('++', '+'), a[0]] += 1; texts = any(isinstance(t, bytes) for _, l in q['forests'] for t in l) and any(not isinstance(t, bytes) for _, l in q['forests'] for t in l)
        seen['texts and lists in one question'] += texts
        if a != g: wrong += 1; print('DIFFERS', name, 'own', a, 'proved', g, str(q)[:600]) if wrong < 4 else None
    print(count, 'questions,', wrong, 'differ;', dict(seen))
