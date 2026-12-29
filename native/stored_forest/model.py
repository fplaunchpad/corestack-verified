"""Section 3 of rule_8.md in Python, with fractions, for a line of numbers. By the author of the proof, so it finds slips and no wrong reading.
A question is a dictionary with the names of the arguments below; [line] makes its words, [values] answers words."""
import math, re
from fractions import Fraction as F

NODE = {0: 1, 1: 4}
def tree(nodes): return [w for n in nodes for w in ([0, n] if isinstance(n, int) else [1, *n])]
def line(q):
    l = [q['leave'], q['a'], q['b'], q['time'], *q['place'], len(q['zones']), *q['zones'], len(q['images'])]
    for t, cells in q['images']: assert len(cells) == 17 and all(len(c) == 4 for c in cells); l += [t, *(v for c in cells for v in c)]
    l.append(len(q['forests']))
    for zone, trees in q['forests']:
        l += [zone, len(trees)]
        for n in trees: l += [-1, len(n), *map(ord, n)] if isinstance(n, str) else [len(n), *tree(n)]
    return l + [len(q['pixels']), *(v for p in q['pixels'] for v in p)]
def text(l): return ' '.join('M' if v is None else str(v) for v in l)

class NoQuestion(Exception): pass
def read(words):
    """The question of a line: None is the mark, and anything but a number or the mark is '?'."""
    i = 0
    def value():
        nonlocal i
        if i >= len(words) or words[i] == '?': raise NoQuestion
        i += 1; return words[i - 1]
    def number():
        v = value()
        if v is None: raise NoQuestion
        return v
    def several(what):
        n = number()
        if n < 0 or n > len(words): raise NoQuestion
        return [what() for _ in range(n)]
    def node():
        k = number()
        if k not in NODE: raise NoQuestion
        n = [number() for _ in range(NODE[k])]; return n if k else n[0]
    def one_tree():
        n = number()
        if n != -1: back(); return several(node)
        w = several(number)
        if not all(0 <= c <= 255 for c in w): raise NoQuestion
        return ''.join(map(chr, w))
    def back():
        nonlocal i
        i -= 1
    leave = number()
    if leave not in (0, 1): raise NoQuestion
    q = dict(leave=leave, a=number(), b=number(), time=number(), place=[number() for _ in range(4)], zones=several(number))
    q['images'] = several(lambda: (number(), [[value() for _ in range(4)] for _ in range(17)])); q['forests'] = several(lambda: (number(), several(one_tree)))
    q['pixels'] = several(lambda: [number(), number(), *(value() for _ in range(8))])
    if i != len(words): raise NoQuestion
    return q

NAMES = """MSAVI NDMI NDVI NDWI SAVI NDBI NDIIB7 Albedo LST Rainf_tavg RootMoist_inst SoilMoi0_10cm_inst CanopInt_inst AvgSurfT_inst Qair_f_inst Wind_f_inst Psurf_f_inst SoilTMP0_10cm_inst Qsb_acc
Swnet_tavg Lwnet_tavg Qg_tavg Qh_tavg Qle_tavg SWdown_f_tavg Tair_f_inst""".split()
LOOSE = r'(?=\.?[0-9])[0-9]*\.?[0-9]*'; USED = r'-?[0-9]+(?:\.[0-9]+)?'
LINE = re.compile(fr'( *)([1-9][0-9]*)\) (?:(root)|([^ \n]+) (<=|>) ({USED})) {LOOSE} {LOOSE} (-?{LOOSE})(?: \({LOOSE}\))?( \*)?')
def exactly(w, places):
    """The number in units of its last allowed place, or None when it has more places or another form."""
    if not re.fullmatch(USED, w) or len(w.partition('.')[2]) > places: return None
    return int(F(w) * 10 ** places)
def said(w):
    """The nodes of the text of a tree, or None. From the first line on: each line has to be the one that is due, and a node without a star makes its two children due."""
    if not w.endswith('\n'): return None
    due = [(1, 0, None, None, None)]; nodes = []
    for l in w[:-1].split('\n'):
        m = LINE.fullmatch(l)
        if not m or not due or bool(m[3]) != l.endswith((')', ') *')): return None
        k, blanks, question, sign, parent = due.pop(); star = bool(m[8]); here = len(nodes)
        if (int(m[2]), len(m[1])) != (k, blanks) or bool(m[3]) != (k == 1) or k > 1 and m[5] != sign: return None
        if k > 1:
            if question == []: question += [m[4], m[6]]
            if question != [m[4], m[6]] or m[4] not in NAMES or exactly(m[6], 9) is None: return None
            if nodes[parent] == []: nodes[parent] = [NAMES.index(m[4]), exactly(m[6], 9), here]
            else: nodes[parent].append(here)
        if star:
            v = exactly(m[7], 6)
            if v is None: return None
            nodes.append(v)
        else: asks = []; nodes.append([]); due += [(2 * k + 1, blanks + 2, asks, '>', here), (2 * k, blanks + 2, asks, '<=', here)]
    return None if due else [n if isinstance(n, int) else tuple(n) for n in nodes]
def plain(q):
    """The question with a list of nodes for each text, and a list without nodes for one of another form."""
    return q | dict(forests=[(z, [(said(t) or []) if isinstance(t, str) else t for t in trees]) for z, trees in q['forests']])

def shown(v, places, r=None):
    """A number as it can stand in a text. With [r] it has zeros behind and in front."""
    w = f'{abs(v):0{places + 1}d}'; w, part = w[:-places], w[-places:].rstrip('0'); room = places - len(part)
    if r: part += '0' * r.choice((0, 0, 1, room)) if room else ''; w = '0' * r.choice((0, 0, 0, 2)) + w
    return '-' * (v < 0) + w + ('.' + part if part else '' if r and r.random() < .3 else '.0' if room else '')
def lines_of(nodes, r=None):
    """The lines of the text of a list of nodes that is a tree."""
    some = lambda: r.choice(('9', '0.1', '12.50', '.5', '3.', '007', '9999')) if r else '9'; l = []
    left = [(0, 1, 0, 'root')]
    while left:
        i, k, blanks, asks = left.pop(); n = nodes[i]; leaf = isinstance(n, int)
        l.append(f"{' ' * blanks}{k}) {asks} {some()} {some()} {shown(n, 6, r) if leaf else '-' * bool(r and r.random() < .2) + some()}" + f' ({some()})' * (k == 1) + ' *' * leaf)
        if not leaf: f, limit, first, second = n; b = shown(limit, 9, r); left += [(second, 2 * k + 1, blanks + 2, f'{NAMES[f]} > {b}'), (first, 2 * k, blanks + 2, f'{NAMES[f]} <= {b}')]
    return l
def text_of(nodes, r=None): return ''.join(l + '\n' for l in lines_of(nodes, r))

def faults(q):
    """The names of all that is wrong with a question, in their order."""
    q = plain(q)
    inside = lambda v, lo, hi: v is None or lo <= v <= hi
    if len(q['images']) > 100 or len(q['zones']) > 20 or len(q['forests']) > 20: yield 11
    if not all(inside(v, 0, 65535) for p in q['pixels'] for v in p[2:]): yield 12
    times = [t for t, _ in q['images']]
    if not all(inside(t, -10**14, 10**14) for t in [q['time'], *times]) or any(s >= t for s, t in zip(times, times[1:])): yield 13
    if not all(inside(v, -10**18, 10**18) for _, l in q['images'] for c in l for v in c): yield 14
    x1, x2, y1, y2 = q['place']; xs = [p[0] for p in q['pixels']]; ys = [p[1] for p in q['pixels']]
    if not all(inside(v, -10**12, 10**12) for v in q['place']) or x1 >= x2 or y1 >= y2 or not all(x1 <= x <= x2 for x in xs) or not all(y1 <= y <= y2 for y in ys): yield 15
    if any(not all(1 <= z <= 100 for z in l) or len(set(l)) != len(l) for l in (q['zones'], [z for z, _ in q['forests']])): yield 16
    if any(not 1 <= len(trees) <= 1000 or not all(map(is_tree, trees)) for _, trees in q['forests']): yield 17
    if not (1 <= q['a'] <= 10**9 and 1 <= q['b'] <= 10**9): yield 18
def is_tree(t):
    if not 1 <= len(t) <= 100_000: return False
    for i, n in enumerate(t):
        if isinstance(n, int): ok = abs(n) <= 10**9
        else: f, limit, first, second = n; ok = 0 <= f <= 25 and abs(limit) <= 10**18 and i < first < len(t) and i < second < len(t)
        if not ok: return False
    return sorted(k for n in t if not isinstance(n, int) for k in n[2:]) == list(range(1, len(t)))
def refusal(q): return next(faults(q), 0)

def share(u, v): return F(u - v, u + v) if u + v else F(0)
def quantity(q, x, y, day, k):
    x1, x2, y1, y2 = q['place']; top = low = F(0)
    for c, w in enumerate(((x2 - x) * (y2 - y), (x - x1) * (y2 - y), (x2 - x) * (y - y1), (x - x1) * (y - y1))):
        if not w: continue
        there = [l[k][c] for l in day if l[k][c] is not None]
        if there: top += w * F(sum(there), len(there)); low += w
        elif not q['leave']: return None
    return top / low / 10**9 if low else None
def at_most(q, v, weather, n, limit):
    """Whether feature n is at most the limit. Feature 0 without a root: it is so when the quadratic with this root as its smaller one is not above 0 at the limit, or the limit
    lies behind its lowest point."""
    b1, b2, b3, b4, b5, b6, b7, t = v; limit = F(limit, 10**9)
    if n == 0: return limit >= F(2 * b5 + 1, 2) or limit * limit - (2 * b5 + 1) * limit + 2 * (b5 - b4) <= 0
    return [None, lambda: share(b5, b6), lambda: share(b5, b4), lambda: share(b3, b5), lambda: F(3, 2) * (b5 - b4) / (b5 + b4 + F(1, 2)), lambda: share(b6, b5), lambda: share(b5, b7),
            lambda: (F('0.356') * b1 + F('0.130') * b2 + F('0.373') * b3 + F('0.085') * b4 + F('0.072') * b5 - F('0.018')) / F('1.016'), lambda: F('0.00341802') * t + 149][n]() <= limit if n < 9 else weather[n - 9] <= limit
def pixel(q, p):
    if not q['zones']: return [None, 1, None]
    zone = q['zones'][0]; trees = dict((z, t) for z, t in q['forests']).get(zone)
    if trees is None: return [None, 2, zone]
    if None in p[2:]: return [None, 3, zone]
    day = [l for t, l in q['images'] if q['time'] - 43_200_000 <= t < q['time'] + 43_200_000]
    if not day: return [None, 4, zone]
    weather = [quantity(q, p[0], p[1], day, k) for k in range(17)]
    if None in weather: return [None, 5, zone]
    leaves = []
    for t in trees:
        i = 0
        while not isinstance(t[i], int): f, limit, first, second = t[i]; i = first if at_most(q, p[2:], weather, f, limit) else second
        leaves.append(t[i])
    return [math.floor(F(sum(leaves), len(leaves)) * F(q['a'], q['b']) + F(1, 2)), 0, zone]
def values(words):
    try: q = read(words)
    except NoQuestion: return [2]
    q = plain(q); why = refusal(q); return [why] if why else [0, *(v for p in q['pixels'] for v in pixel(q, p))]
