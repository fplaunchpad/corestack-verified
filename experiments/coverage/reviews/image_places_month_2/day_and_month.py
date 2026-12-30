"""The same day and pixel asked as entry 34 (image_places_day) and, with one scene in the window, as entry 35 (image_places_month_et).   day_and_month.py BUILD SEED COUNT
BUILD is native/build with both programs. The figure has to be the same number, and a scene without a value has the reason 3, 4 or 5 in the one and 2 in the other. A question with a fault has to have
the same name in both. With `code` for the weights in the one the two may differ, and it is counted how often they do."""
import collections, pathlib, random, sys
sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent)); import second as s, compare
G = s.G; build = pathlib.Path(sys.argv[1]); seed, count = map(int, sys.argv[2:4]); r = random.Random(seed); D = 10 ** 15
SAME = {11: 13, 12: 14, 13: 15, 14: 16, 15: 17, 16: 18, 17: 19, 20: 20, 21: 21}      # the numbers of the refusals of the day, and those of the month
def day(q, code):
    (t, bands), = q['scenes']; ring = lambda a, b: [4, a, a, b, a, b, b, a, b]; l = [t, *bands, 0, q['x'], q['y'], G, *q['block'], int(q['degree']), code, int(q['leave']), q['a'], q['b'], len(q['weather'])]
    for at, lists in q['weather']: l += [at, *(v for c in lists for v in c)]
    l += [1, 1, *ring(0, D), 1, 8, 1, 1, *ring(-D, 2 * D), 1, 8, len(q['trees'])]
    for tr in q['trees']:
        l.append(len(tr))
        for n in tr: l += [0, *n] if len(n) == 1 else [1, *n]
    return ' '.join('M' if v is None else str(v) for v in l)
def spoil(q):
    """One or two faults, of names that both have."""
    for f in r.sample(range(8), r.choice((1, 2))):
        if f == 0: q['scenes'][0][1][r.randrange(8)] = r.choice((-1, 65536))
        if f == 1 and len(q['weather']) > 1: q['weather'][1] = (q['weather'][0][0], q['weather'][1][1])
        if f == 2: q['y'] = r.choice((60 * G + 1, -60 * G - 1))
        if f == 3: q['x'] = 180 * G + 1
        if f == 4 and q['weather'] and q['weather'][0][1][3]: q['weather'][0][1][3][0] = s.E18 + 1
        if f == 5: q['x'] += r.choice((-3, 3)) * G
        if f == 6: q['trees'][0] = [(1, 0, 1, 1), (0,)]
        if f == 7: q['a'] = r.choice((0, G + 1))
qs = []
while len(qs) < count:
    q = compare.question(r); q['scenes'] = q['scenes'][:1]
    if r.random() < .2: spoil(q)
    t = q['scenes'][0][0]; q['windows'] = (0, t // s.DAY, t // s.DAY + r.choice((1, 1, 30)), 0, 0, 0); qs.append(q)
month = compare.run(build / 'image_places_month_et/image_places_month_et', [s.line(q) for q in qs]); n = collections.Counter(); wrong = 0
for code in (0, 1):
    for q, m, d in zip(qs, month, compare.run(build / 'image_places_day/image_places_day', [day(q, code) for q in qs]), strict=True):
        m, d = m.split(), d.split()
        if len(d) == 1: fine = len(m) == 1 and SAME.get(int(d[0])) == int(m[0]); k = 'refused'
        else: fine = len(m) == 5 and m[1] == d[1] and m[3] == '1' and (m[2], m[4]) == (('0', '1') if d[2] == '0' else ('2', '0')) and d[3] == '8'; k = f'reason {d[2]} of the day'
        if code: n['with the weights of code another figure'] += not fine; continue
        n[k] += 1; n['with a gap in one image and not in another'] += any(len({im[1][k][i] is None for im in q['weather']}) > 1 for k in range(17) for i in range(q['block'][2] * q['block'][3])) if q['weather'] else 0
        if not fine:
            wrong += 1
            if wrong < 4: print('month', s.line(q)[:600], '\n', m, d)
for k, v in sorted(n.items()): print(f'{v:7} {k}')
print(wrong, 'of', count, 'differ'); sys.exit(wrong > 0)
