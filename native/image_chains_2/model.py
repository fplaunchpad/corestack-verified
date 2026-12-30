"""Section 2 of rule_10.md in Python, with fractions, written from its words and not from the Vox files. It is a second program to test against and no proof.
month(q) takes the numbers of a line of `month`, None for M, and gives the numbers of the answer. The windows are those of native/image_chains/model.py, and what a
tree, a text and a feature are is taken from native/stored_forest/model.py."""
import importlib.util, math, pathlib
from fractions import Fraction as F
def load(folder):
    s = importlib.util.spec_from_file_location(f'{folder}_model', pathlib.Path(__file__).resolve().parents[1] / folder / 'model.py'); m = importlib.util.module_from_spec(s); s.loader.exec_module(m); return m
chains, forest = load('image_chains'), load('stored_forest'); Words, NoQuestion, off = chains.Words, chains.NoQuestion, chains.off
NOTHING, WINDOW, SIZE, SCENE, TIME, WEATHER, PLACE, TREE, SCALE = 2, 11, *range(13, 20)
G = 10 ** 9; DAY = 86_400_000; T13 = 10 ** 13; HALF = DAY // 2

def read(words):
    w = Words(words); q = dict(w=w.numbers(6), right=w.number(), up=w.number(), leave=w.flag(), a=w.number(), b=w.number(), side=w.number())
    q['scenes'] = w.many(lambda: (w.number(), [w.value() for _ in range(8)])); n = q['side'] ** 2
    def weather():
        t = w.number()
        if 68 * n > len(words): raise NoQuestion
        l = [w.value() for _ in range(68 * n)]; return t, [[[l[68 * j + 4 * k + c] for j in range(n)] for c in range(4)] for k in range(17)]
    def tree():
        n = w.number()
        if n == -1:
            t = w.many(w.number)
            if any(not 0 <= c <= 255 for c in t): raise NoQuestion
            return forest.said(''.join(map(chr, t))) or []
        w.i -= 1; return w.many(node)
    def node():
        k = w.number()
        if k not in (0, 1): raise NoQuestion
        return tuple(w.numbers(4)) if k else w.number()
    q['weather'] = w.many(weather); q['trees'] = w.many(tree); w.end(); return q
def faults(q):
    """The numbers of all that is wrong behind the windows, in their order."""
    times = [t for t, _ in q['weather']]
    if len(q['scenes']) > 100 or len(times) > 1000 or off(1, q['side'], 4): yield SIZE
    if any(off(0, v, 65535) for _, l in q['scenes'] for v in l): yield SCENE
    if any(off(0, t, T13) for t in [*times, *(t for t, _ in q['scenes'])]) or any(s >= t for s, t in zip(times, times[1:])): yield TIME
    if any(off(-10 ** 18, v, 10 ** 18) for _, l in q['weather'] for k in l for c in k for v in c): yield WEATHER
    if off(0, q['right'], G) or off(0, q['up'], G): yield PLACE
    if off(1, len(q['trees']), 1000) or not all(map(forest.is_tree, q['trees'])): yield TREE
    if off(1, q['a'], G) or off(1, q['b'], G): yield SCALE
def mean(l): return sum(l, F(0)) / len(l) if l else None
def value(q, t0, bands):
    """The mean of the trees for one scene, in millionths, or None."""
    day = [l for t, l in q['weather'] if t0 - HALF <= t < t0 + HALF]; u, w = F(q['right'], G), F(q['up'], G); features = []
    if None in bands or not day: return None
    for k in range(17):
        top = low = F(0)
        for c, part in enumerate(((1 - u) * (1 - w), u * (1 - w), (1 - u) * w, u * w)):
            if part == 0: continue
            members = [mean([l[k][c][j] for l in day if l[k][c][j] is not None]) for j in range(q['side'] ** 2)]; corner = mean([m for m in members if m is not None])
            if corner is not None: top += part * corner; low += part
            elif not q['leave']: return None
        if low == 0: return None
        features.append(top / low / G)
    leaves = []
    for t in q['trees']:
        n = t[0]
        while not isinstance(n, int): n = t[n[2] if forest.at_most(None, bands, features, n[0], n[1]) else n[3]]
        leaves.append(n)
    return mean(leaves)
def month(words):
    try: q = read(words); pairs = chains.windows(q['w'], 0)
    except NoQuestion: return [NOTHING]
    if isinstance(pairs, int): return [pairs]
    if why := next(faults(q), 0): return [why]
    l = [(t, value(q, t, v)) for t, v in q['scenes']]; out = [0]
    for f, t in pairs:
        here = [v for s, v in l if f * DAY <= s < t * DAY]; known = [v for v in here if v is not None]
        out += [math.floor(mean(known) * F(q['a'], q['b']) + F(1, 2)) if known else None, 0 if known else 2 if here else 1, len(here), len(known)]
    return out
