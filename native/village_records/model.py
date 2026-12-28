"""The rule once more in Python, for made-up questions: model(LINE) is the answer, and made(RANDOM) a question. It is written from the words of the rule
and shares nothing with the proof. The order of the refusals, the cells and the lists with gaps are written in another way than there."""
import re
M = -10 ** 12; BIG = 10 ** 18; TOP = 10 ** 14
def R(a, b): return (2 * a + b) // (2 * b)
class Odd: pass
ODD = Odd()
def word(w): return int(w) if re.fullmatch('-?[0-9]+', w) else ODD
KINDS = {3: (1, 0, -1), 4: (1, 0, 10), 51: (4, 1, 0), 52: (0, -1, -1), 6: (3, 1, 4), 7: (3, 2, 1), 8: (1, 0, 0)}
class No(Exception): pass
class Refused(Exception): pass

def table(w, f):
    """A table, taken off the end of the turned list of words: None, or its lines, each a key and its fields."""
    def take():
        if not w: raise No
        return w.pop()
    there = take()
    if there not in (0, 1) or there is ODD: raise No
    if there == 0: return None
    n = take()
    if n is ODD or n < 0 or n > len(w): raise No
    lines = []
    for _ in range(n):
        key = take(); k = f
        if f < 0:
            k = take()
            if k is ODD or k < 0: raise No
        if k > len(w): raise No
        lines.append((key, [w.pop() for _ in range(k)]))
    return lines

def cell(layer, key, j):
    if layer is None: return M, 1
    if key < 1: return M, 7
    values = {l[j] for l in layer.get(key, [])}
    if not values: return M, 2
    if len(values) > 1: return M, 3
    v, = values
    return (M, 4) if v == M else (v, 0)
def state(layer, key): return 1 if layer is None else 7 if key < 1 else 0 if key in layer else 2
def gaps_of(skip, cells):
    """Why a figure over the cells is missing, 0 when it is not."""
    known = [c for c in cells if c[1] == 0]
    if not cells: return 5
    if len(known) == len(cells) or (skip and known): return 0
    return [c[1] for c in cells if c[1]][0]
def fig(why, v): return [M, why] if why else [v(), 0]
def clean(t): return ' '.join(clean_words(t))
def clean_words(t):
    """The words of a text, each as its numbers with a dot between."""
    words, now = [], []
    for c in t:
        if c in (32, 45, 95, 9, 10, 13):
            if now: words.append('.'.join(now))
            now = []
        else: now.append(str(c + 32 if 65 <= c <= 90 else c))
    if now: words.append('.'.join(now))
    return words
NO_DATA = clean([*map(ord, 'no data')])

def model(line):
    try: return ' '.join(map(str, answer([word(w) for w in re.split('[ \t\r]+', line) if w])))
    except No: return '2'
    except Refused as e: return str(e)
def answer(w):
    if not w or w[0] is ODD or w[0] not in KINDS or len(w) < 5: raise No
    kind, *args = w[:5]; n, f, g = KINDS[kind]; rest = w[5:][::-1]; one = table(rest, f); two = table(rest, g)
    if rest or any(v is ODD or v != 0 for v in args[n:]) or (one is None and kind in (3, 4, 6, 52)) or (two is not None and kind in (8, 51)): raise No
    if kind in (51, 52):
        for key, l in (one or []) + (two or []):
            if key is ODD or not (key == 1 or (key == 0 and all(v is not ODD and v == 0 for v in l) and (kind == 51 or not l)) or (kind == 51 and key == 2 and l == [0])): raise No
    refuse(kind, args[:n], one, two)
    a, b, c, d = args; layer = None
    if two is not None:
        layer = {}
        for key, l in two: layer.setdefault(key, []).append(l)
    return [0, *{3: rows, 4: animals, 51: numbers, 52: names, 6: groups, 7: sheds, 8: heights}[kind](a, b, c, d, one, layer, two)]

def refuse(kind, args, one, two):
    inside = lambda v, lo, hi: v is not ODD and lo <= v <= hi
    bad = any(v is ODD for v in args); a = args[0] if args else None; O, T = one or [], two or []
    if not bad:
        if kind == 3: bad = not 0 <= a <= 1000
        if kind == 4: bad = a not in (0, 1) or any(not inside(k, 1, 10 ** 9) for k, _ in O)
        if kind == 51:
            limits = [(args[0], args[1]), (args[2], args[3])]; bad = any(h not in (0, 1) or (not h and v) or not -BIG <= v <= BIG for h, v in limits) or (args[0] and args[2] and args[1] > args[3])
        if kind == 52: bad = not 1 <= len(O) <= 100 or any(v is ODD for _, l in O for v in l) or any(clean(l) in ('', NO_DATA) or not k for k, l in O) or len({clean(l) for _, l in O}) < len(O)
        if kind == 6: bad = not set(args) <= {0, 1}
        if kind == 7: bad = not (1 <= args[0] <= 100000 and 0 <= args[1] <= 3 and 0 <= args[2] <= TOP)
        if kind == 8: bad = a not in (0, 1)
    if bad: raise Refused(11)
    if len(T) > 10 ** 7 or (kind in (3, 51, 6, 7) and len(O) > 10 ** 7) or len(O) > 10 ** 9 or (kind == 3 and any(len(l) != a for _, l in T)) or (kind == 52 and any(len(l) > 1000 for _, l in O + T)): raise Refused(12)
    key1 = {3: (-10 ** 9, 10 ** 9, True), 6: (-10 ** 9, 10 ** 9, True), 7: (1, 10 ** 9, False), 8: (-100_000, 1_000_000, True)}.get(kind); key2 = None if kind == 52 else (1, 10 ** 9, False)
    f1 = {51: [(-BIG, BIG)], 6: [(1, 10 ** 9)], 7: [(0, TOP)] * 2}.get(kind, []); f2 = {3: [(-BIG, BIG)] * 1001, 4: [(0, 10 ** 7)] * 10, 6: [(0, 10 ** 8), (0, 10 ** 6), (0, 10 ** 8), (1, 3)], 7: [(0, 3)]}.get(kind, [])
    for lines, key, fields in ((O, key1, f1), (T, key2, f2)):
        for k, l in lines:
            if k is ODD or any(v is ODD for v in l): raise Refused(13)
            if key and not (key[0] <= k <= key[1] or (key[2] and k == M)): raise Refused(13)
            if fields and any(not (lo <= v <= hi or v == M) for v, (lo, hi) in zip(l, fields)): raise Refused(13)

def rows(F, b, c, d, one, layer, two):
    keys = [k for k, _ in one]; states = [state(layer, k) for k in keys]; different = {k for k in keys if k > 0}; have = [k for k in different if layer and k in layer]
    cover = lambda part, whole: [M, 1] if layer is None else [M, 5] if not whole else [R(10 ** 6 * part, whole), 0]
    out = [len(keys), sum(k < 1 for k in keys), states.count(0), *cover(states.count(0), len(keys)), len(different), len(have), *cover(len(have), len(different)), len(set(layer or {}) - different)]
    for k, s in zip(keys, states): out += [s, *(v for j in range(F) for v in cell(layer, k, j))]
    return out
def animals(quiet, b, c, d, one, layer, two):
    out = []
    for v, _ in one:
        cells = [cell(layer, v, j) for j in range(10)]; known = sum(not w for _, w in cells); cells = [(0, 0) if quiet and w == 4 else (n, w) for n, w in cells]
        for i, j in ((0, 2), (2, 4), (4, 6), (6, 8), (8, 10), (0, 4), (4, 10), (0, 10)): p = cells[i:j]; out += fig(next((w for _, w in p if w), 0), lambda: sum(n for n, _ in p))
        out.append(known)
    return out
def numbers(has_lo, lo, has_hi, hi, one, *_):
    if one is None: return [M, 1]
    kinds = ['M' if k == 0 else 'N' if k == 2 else '<' if has_lo and l[0] < lo else '>' if has_hi and l[0] > hi else '' for k, l in one]; first = next((i for i, x in enumerate(kinds, 1) if x in ('N', '<', '>')), 0)
    return [int(not first), 0, *(kinds.count(x) for x in 'MN<>'), first]
def names(a, b, c, d, one, layer, two):
    if two is None: return [M, 1]
    allowed = [clean(l) for _, l in one]; entries = [None if not k or clean(l) in ('', NO_DATA) else clean(l) for k, l in two]; other = [i for i, e in enumerate(entries, 1) if e is not None and e not in allowed]
    return [int(not other), 0, *(entries.count(n) for n in allowed), entries.count(None), len(other), (other or [0])[0]]
def groups(each, skip, weigh, d, one, layer, two):
    out = []; by_group = {}
    for v, l in one: by_group.setdefault(l[0], []).append(v)
    for g in sorted(by_group, key=lambda g: (g == M, g)):
        mine = by_group[g]; seen = set(); places = []
        for v in mine:
            if each or v < 1 or v not in seen: places.append(v)
            seen.add(v)
        A, X, P, C = ([cell(layer, v, j) for v in places] for j in range(4)); why = gaps_of(skip, A); ks = lambda l: [c for c in l if not c[1]]
        out += [g, len(mine), len(places), sum(state(layer, v) == 0 for v in places), *fig(why, lambda: sum(v for v, w in A if not w)), len(ks(A))]
        Y = [(M, x[1] or p[1]) if x[1] or p[1] else (x[0] * p[0], 0) for x, p in zip(X, P)] if weigh else X; why = gaps_of(skip, Y); by = sum(p[0] for x, p in zip(X, P) if not x[1] and not p[1]) if weigh else len(ks(X))
        out += [*fig(why or (0 if by else 5), lambda: R(sum(v for v, w in Y if not w), by)), len(ks(Y)), *(C.count((k, 0)) for k in (1, 2, 3)), sum(w > 0 for _, w in C)]
    return out
def sheds(W, from_, least, d, one, terrain, two):
    areas = None
    if one is not None:
        areas = {}
        for k, l in one: areas.setdefault(k, []).append(l)
    own = [cell(areas, w, 0) for w in range(1, W + 1)]; shape = [cell(areas, w, 1) for w in range(1, W + 1)]; some = any(not w for _, w in own); out = []
    for w, (o, s) in enumerate(zip(own, shape), 1):
        area = [o, s, s if o[1] else o, o if some else s][from_]; label = cell(terrain, w, 0); out += area
        for yes in ((0, 1, 3), (0, 3)): out += [M, area[1]] if area[1] else [0, 0] if area[0] <= least else [M, label[1]] if label[1] else [int(label[0] in yes), 0]
    return out
def heights(skip, b, c, d, one, *_):
    if one is None: return [M, 1] * 3 + [0, 0]
    l = [h for h, _ in one]; known = [h for h in l if h != M]; why = gaps_of(skip, [(h, 4 * (h == M)) for h in l])
    return [*fig(why, lambda: 10 * min(known)), *fig(why, lambda: 10 * max(known)), *fig(why, lambda: R(10 * sum(known), len(known))), len(known), len(l)]

# {1 Made-up questions}
def ask(kind, args, one, two=None):
    """The words of a question. A table is None or its lines, each a list that begins with the key."""
    _, f, g = KINDS[kind]; q = [kind, *args, *[0] * (4 - len(args))]
    for lines, shape in ((one, f), (two, g)): q += [0] if lines is None else [1, len(lines), *(v for l in lines for v in (l if shape >= 0 else [l[0], len(l) - 1, *l[1:]]))]
    return q
def made(r):
    kind = r.choice([3, 4, 51, 52, 6, 7, 8]); few = lambda n=6: range(r.choice([0, 1, 2, 3, n])); village = lambda: r.choice([1, 2, 3, 4, 5, 1, 2, 10 ** 9]); near = lambda *l: r.choice(l)
    lines = lambda *fields: None if r.random() < .08 else [[village(), *(f() for f in fields)] for _ in few(9)]
    if kind == 3:
        F = r.choice([0, 1, 1, 2, 3]); q = ask(3, [F], [[near(1, 2, 3, 4, 5, M, 0, -5, 10 ** 9)] for _ in few(9)], lines(*[lambda: near(5, 5, 5, 6, M, 0, -BIG, BIG)] * F))
    elif kind == 4: q = ask(4, [r.randrange(2)], [[village()] for _ in few(3)], lines(*[lambda: r.choices([1, 2, 0, M, 10 ** 7], [30, 1, 3, 2, 1])[0]] * 10))
    elif kind == 51:
        q = ask(51, [*near((0, 0), (1, -3), (1, 0), (1, M), (1, -BIG)), *near((0, 0), (1, 1), (1, 3), (1, BIG), (1, 0))], None if r.random() < .08 else [near([0, 0], [2, 0], [1, 0], [1, 1], [1, 2], [1, -3], [1, -4], [1, M], [1, 4], [1, BIG], [1, -BIG], [1, M - 1]) for _ in few(9)])
    elif kind == 52:
        T = ['high', 'HIGH', ' High_', 'low', 'LOW', 'l ow', 'l-ow', 'l - _ow', 'medium', 'very high', 'Very\tHigh ', 'no data', 'No-Data', 'no  data_', '', '-', 'nodata', 'no data x', 'high\xa0', 'n', 'no', 'data', 'no d', 'hi gh', '\u0130', 'High\r\n', 'K', '\u212a', 'k', '[', '{', '@', '`']
        text = lambda: [1, *map(ord, r.choice(T))]
        allowed = [text() for _ in range(r.choice([1, 2, 3, 3]))] if r.random() < .3 else [[1, *map(ord, t)] for t in r.sample(['high', ' Low', 'MEDIUM', 'very-high', 'l ow', 'k', '{'], r.choice([1, 2, 3, 5]))]
        q = ask(52, [], allowed, None if r.random() < .08 else [text() if r.random() < .9 else [0] for _ in few(12)])
    elif kind == 6: q = ask(6, [r.randrange(2) for _ in range(3)], [[near(1, 2, 3, 4, 5, 1, M, 0, -5), near(7, 7, 7, 9, 1, M, 10 ** 9)] for _ in few(12)], lines(lambda: near(10, 10, 20, M, 0), lambda: near(5, 5, 600_000, M, 0), lambda: near(0, 100, 100, 300, M), lambda: near(1, 1, 2, 3, M)))
    elif kind == 7: q = ask(7, [r.choice([1, 2, 5]), r.randrange(4), near(0, 400, 480, TOP)], lines(*[lambda: near(400, 400, 401, 500, 0, M, M, TOP)] * 2), lines(lambda: near(0, 1, 2, 3, M)))
    else: q = ask(8, [r.randrange(2)], None if r.random() < .08 else [[near(-100_000, 1_000_000, 0, 1, -1, M, M, 5, 70_025)] for _ in few(20)])
    if r.random() < .25:  # one or two words are changed, one left out, or one put in
        for _ in range(r.choice([1, 1, 2])):
            i = r.randrange(len(q)); how = r.random(); v = near(0, 1, 2, -1, M, M - 1, 3, 4, 10 ** 9, 10 ** 9 + 1, TOP + 1, BIG + 1, -BIG - 1, 'x', '1.5', 1001, 10 ** 7 + 1, 10 ** 8 + 1, 10 ** 6 + 1, -100_001)
            q = q[:i] + ([v] if how < .8 else [] if how < .9 else [v, q[i]]) + q[i + 1:]
            if not q: break
    return q
