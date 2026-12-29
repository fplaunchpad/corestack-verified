"""Changes each word of some questions alone, to several other values, and lists those that never lead to another answer: effects.py PROGRAM
A proof cannot show that an input was forgotten in every statement; this can. A refusal is no other answer. The questions have one layout, and a word has an effect when it has one in
one of them. The words that say how the line is laid out have to change the line that is given out. All others have to have an effect, but for QUIET."""
import pathlib, random, subprocess, sys, tempfile
sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
import examples, model
G = 10 ** 9
def questions():
    """26 trees, one for each feature, each with a leaf for a feature below the limit, at it and above it. Which of the leaves is reached, which zone is the first, and which images are of
    the day change from question to question, and the layout does not."""
    r = random.Random(4); T = 10 ** 12; D = 43_200_000
    for part in range(6):
        times = [T - D, T, T + D] if part < 2 else [T - D - 5, T - D, T + 5] if part == 2 else [T - D - 1, T + 5, T + D - 1]
        q = dict(leave=part % 2, a=1000 + part, b=7, time=T, place=[-50, 70, 10, 90], zones=[7, 3] if part != 5 else [3, 7], images=[(t, [[r.randint(-10 ** 6, 10 ** 6) for _ in range(4)] for _ in range(17)]) for t in times],
                 forests=[], pixels=[[13, 41 + part, *(r.randint(2, 60_000) for _ in range(8))] for _ in range(2)])
        if part == 3:
            for _, l in q['images']: l[16][0] = None  # without this cell there is a number with [leave] only
        p = q['pixels'][part % 2]; day = [l for t, l in q['images'] if T - D <= t < T + D]; weather = [model.quantity(q | dict(leave=1), p[0], p[1], day, k) for k in range(17)]; trees = []
        for f in range(26):
            lo, hi = -10 ** 18, 10 ** 18
            while lo < hi:
                mid = (lo + hi) // 2
                if model.at_most(q, p[2:], weather, f, mid): hi = mid
                else: lo = mid + 1
            limit = lo + (part % 3 - 1); trees.append([(f, limit, 1, 2), (f, limit - 1, 3, 4), 1000 * f + 11, 1000 * f + 503, 1000 * f + 807])
        q['forests'] = [(7, trees), (3, [[5 + part]])]; yield model.line(q)
QUIET = {10}  # the zone behind the first one
# NAMES has the first of the two names of each split. A name changed alone gives a table that is no tree, so the two are exchanged, and the second counts with the first.
LAYOUT = {8, 11}; NAMES = set(); k = 12 + 3 * 69; LAYOUT |= {k, k + 2}; k += 3
for _ in range(26): LAYOUT |= {k, k + 1, k + 6, k + 11, k + 13, k + 15}; NAMES |= {k + 4, k + 9}; k += 17
LAYOUT |= {k + 1, k + 2, k + 3, k + 5}; SIZE = k + 6 + 20
def changed(base):
    for i in NAMES: yield i, base[:i] + [base[i + 1], base[i]] + base[i + 2:]
    for i, v in enumerate(base):
        n = v or 0
        for w in dict.fromkeys([None, n + 1, n - 1, n + 2, n - 2, 0, 1, 3, 5, 26, n + 10 ** 6, n - 10 ** 6, n + 10 ** 8, n * 2, -n]):
            if w != v: yield i, base[:i] + [w] + base[i + 1:]
def check(run):
    other, still = set(), set(); bad = asked = count = 0
    with tempfile.TemporaryDirectory(prefix='forest-') as t:
        a, b = pathlib.Path(t) / 'in', pathlib.Path(t) / 'out'
        for base in questions():
            if len(base) != SIZE: sys.exit(f'the layout has {len(base)} words and not {SIZE}')
            places = [None]
            with open(a, 'w') as f:
                f.write(model.text(base) + '\n')
                for i, l in changed(base): places.append(i); f.write(model.text(l) + '\n')
            subprocess.run([run, a, b], check=True, capture_output=True); got = b.read_text().split('\n')[:-1]; first = got[0]; count += 1; asked += len(got) - 1
            if not first.startswith('0 ') or len(got) != len(places): sys.exit(f'question {count}: {first}')
            differs = {i for i, g in zip(places[1:], got[1:]) if g != first}; still |= LAYOUT - differs; other |= {i for i, g in zip(places[1:], got[1:]) if g != first and g.startswith('0 ')}
    if still: bad += 1; print('the layout does not change the line:', sorted(still))
    if (quiet := set(range(SIZE)) - LAYOUT - {i + 1 for i in NAMES} - other) != QUIET: bad += 1; print('no effect on the answer:', sorted(quiet))
    print(f'effects: each of {SIZE} words changed alone in {count} questions, {asked} lines, {bad} faults'); return bad
if __name__ == '__main__': sys.exit(check(sys.argv[1]) > 0)
