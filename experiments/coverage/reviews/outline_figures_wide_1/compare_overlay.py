#!/usr/bin/env python3
"""compare_overlay.py PROGRAM SEED COUNT [WORKERS]: COUNT made-up questions of section 4 of rule_3.md, answered by PROGRAM and by overlay.py beside this file.
The shapes stand on a coarse grid, so that sides, corners and borders of the margin meet exactly, and some are moved by a few units. Prints how often each case came."""
import collections, json, multiprocessing, pathlib, random, subprocess, sys, tempfile
from fractions import Fraction as F
import overlay

DEG = 10 ** 15
def many(l, f=lambda x: [x]): return [len(l), *(v for x in l for v in f(x))]
def outline(o): return many(o, lambda part: many(part, lambda ring: many(ring, list)))
def line_of(q):
    return ' '.join('M' if v is None else str(v) for v in [4, q['margin'], q['round'], {'area': 0, 'list': 1}.get(q['order'], 2), q['least'], q['top'], q['unit'], *outline(q['outline']),
        *many(q['polygons'], outline), *many(q['lines'], lambda l: many(l, lambda p: many(p, list))), *many(q['places'], lambda p: [None] if p is None else p)])
def text_of(a):
    if type(a) is tuple: return str({'Argument': 11, 'Size': 12, 'Range': 13}[a[1]])
    return ' '.join('M' if v is None else str(v) for v in [0, a['large'], a['cut'], len(a['chosen']), *(v for c in a['chosen'] for v in c), *a['areas'], *a['lines'],
        *(v for p in a['places'] for v in ([None, 4] if p is None else [p, 0]))])


def made(r):
    g = r.choice([1, 3, 10 ** 6, 10 ** 12, 10 ** 12, 10 ** 12, 5 * 10 ** 12, 5 * 10 ** 12, 10 ** 13, 2 * 10 ** 12 + 7]); bx = r.choice([78 * DEG, 0, -3 * DEG, 77 * DEG + r.randrange(10 ** 15)])
    by = r.choice([13 * DEG + DEG // 2, 0, -3 * g, -20 * DEG, 13 * DEG - 2 * g, 37 * DEG, 28 * DEG + r.randrange(10 ** 15)])
    m = r.choice([0, 0, 1, 2, 5, g // 2, g, g, 2 * g, 5 * 10 ** 12, 10 ** 13, r.randrange(10 ** 13 + 1), r.randrange(3 * g + 1)]); m = min(m, 10 ** 13); n = r.choice([1, 1, 2, 2, 3, 5, 16, 16, r.randint(1, 64)])
    slip = r.choice([0, 0, 0, 1, max(1, g // 3)])
    def at(x, y): return bx + x * g + r.randint(-slip, slip), by + y * g + r.randint(-slip, slip)
    def ring(low=0, high=8):
        k = r.random()
        if k < .4:
            w, s = r.randint(low, high - 1), r.randint(low, high - 1); e, t = r.randint(w + 1, high), r.randint(s + 1, high); c = [at(w, s), at(e, s), at(e, t), at(w, t)]
            if r.random() < .3: c.reverse()
            if r.random() < .2: c.append(c[0])
            return c
        if k < .5: return [at(r.randint(low, high), r.randint(low, high)) for _ in range(r.randint(1, 2))]
        if k < .53: return []
        return [at(r.randint(low, high), r.randint(low, high)) for _ in range(r.randint(3, 6))]
    def shape():
        if r.random() < .04: return []
        out = []
        for _ in range(r.choice([1, 1, 1, 2, 3])):
            if r.random() < .25:
                w, s = r.randint(0, 3), r.randint(0, 3); e, t = w + r.randint(3, 6), s + r.randint(3, 6); a, b = r.randint(w, e - 1), r.randint(s, t - 1); c, d = r.randint(a + 1, e), r.randint(b + 1, t)
                out.append([[at(w, s), at(e, s), at(e, t), at(w, t)], [at(a, b), at(c, b), at(c, d), at(a, d)]])
            else: out.append([ring() for _ in range(r.choice([1, 1, 1, 2, 0]))])
        return out
    o = shape(); disc = overlay.disc(m, n) if m else [(0, 0)]; corners = [c for p in o for x in p for c in x] or [(bx, by)]
    def border(): c, d = r.choice(corners), r.choice(disc); return c[0] + d[0], c[1] + d[1]
    polygons = []
    for _ in range(r.choice([0, 1, 2, 3, 5])):
        k = r.random()
        if k < .2 and polygons: polygons.append(r.choice(polygons))
        elif k < .4:
            x, y = border(); w, h = r.choice([-2, -1, 1, 2]) * g, r.choice([-2, -1, 1, 2]) * g; polygons.append([[[(x, y), (x + w, y), (x + w, y + h), (x, y + h)]]])
        elif k < .45: polygons.append(o)
        else: polygons.append(shape())
    lines = []
    for _ in range(r.choice([0, 1, 2, 4])):
        k = r.random()
        if k < .25 and m:
            i = r.randrange(len(disc)); c = r.choice(corners); a, b = disc[i], disc[(i + 1) % len(disc)]; a, b = (c[0] + a[0], c[1] + a[1]), (c[0] + b[0], c[1] + b[1])
            if r.random() < .5: a, b = b, (2 * b[0] - a[0], 2 * b[1] - a[1])
            lines.append([[a, b]])
        elif k < .5:
            x, y = border(); s = r.choice([-m, m, 0, g, -g, 1]); lines.append([[(x, y), r.choice([(x + s, y), (x, y + s), (x + s, y + s), (x - s, y + s)])]])
        elif k < .6: a = r.choice(corners); lines.append([[a, r.choice(corners)]])
        else: lines.append([[at(r.randint(-1, 9), r.randint(-1, 9)) for _ in range(r.randint(0, 4))] for _ in range(r.choice([0, 1, 1, 2]))])
    places = []
    for _ in range(r.choice([0, 3, 8])):
        x, y = border(); places.append(r.choice([None, (x, y), (x, y), (x + r.randint(-1, 1), y + r.randint(-1, 1)), at(r.randint(-1, 9), r.randint(-1, 9))]))
        if r.random() < .2:
            (ax, ay), (cx, cy) = r.choice(corners), r.choice(corners)
            if (ax + cx) % 2 == 0 == (ay + cy) % 2: d = r.choice(disc); places.append(((ax + cx) // 2 + d[0], (ay + cy) // 2 + d[1]))
    q = dict(margin=m, round=n, order=r.choice(['area', 'area', 'list']), least=r.choice([1, 10 ** 8, 10 ** 10, r.randrange(1, 10 ** 12)]), top=r.choice([0, 1, 1, 2, 5, 10 ** 6]), unit=r.choice([1, 10 ** 7, r.randint(1, 10 ** 9)]),
             outline=o, polygons=polygons, lines=lines, places=places)
    if r.random() < .08: spoil(q, r)
    return q


def spoil(q, r):
    for _ in range(r.choice([1, 1, 1, 2])):
        k = r.randrange(10); side = r.choice([-1, 1]); far = r.choice([(side * (180 * DEG + r.randint(0, 1)), 0), (0, side * (60 * DEG + r.randint(0, 1))), (side * (180 * DEG - q['margin'] + r.randint(0, 1)), DEG), (DEG, side * (60 * DEG - q['margin'] + r.randint(0, 1)))])
        if k == 0: q['margin'] = r.choice([-1, 10 ** 13 + 1])
        elif k == 1: q['round'] = r.choice([0, 65, -1])
        elif k == 2: q['order'] = 'none'
        elif k == 3: q['least'] = r.choice([0, 10 ** 17 + 1, 10 ** 17])
        elif k == 4: q['top'] = r.choice([-1, 10 ** 6 + 1])
        elif k == 5: q['unit'] = r.choice([0, 10 ** 9 + 1, 10 ** 9])
        elif k == 6: q['outline'] = q['outline'] + [[[far]]]
        elif k == 7: q['polygons'] = q['polygons'] + [[[[far, (0, 0)]]]]
        elif k == 8: q['lines'] = q['lines'] + [[[far]]]
        else: q['places'] = q['places'] + [far]


def one(seed):
    r = random.Random(seed); q = made(r); a = overlay.answer(q); seen = []
    if type(a) is dict:
        # `least` at an exact area or a unit beside it, and a unit that leaves a half.
        w = overlay.Shape(q['outline'], overlay.pieces(q['outline'], q['margin'], q['round'])); exact = [overlay.shared_area(overlay.Shape(p), w) for p in q['polygons']]
        pick = [v for v in exact if v >= 1]
        if pick and r.random() < .6:
            v = r.choice(pick); q['least'] = min(10 ** 17, max(1, v.numerator // v.denominator + r.choice([0, 0, 1])))
            two = 2 * v
            if two.denominator == 1:
                whole = int(two); odd = [k for k in (1, 3, 5, 7, 9, 11, 13, 15, 21, 25, 101) if whole % k == 0 and whole // k <= 10 ** 9]
                if odd: q['unit'] = whole // r.choice(odd)
            a = overlay.answer(q)
        if any(v == q['least'] for v in exact): seen.append('an area exactly `least`')
        if any(v % 1 == F(1, 2) for v in exact): seen.append('an area at a half')
        if any(exact[c[0] - 1] / q['unit'] % 1 == F(1, 2) for c in a['chosen']): seen.append('an area in `unit` at a half')
        if a['cut']: seen.append('cut')
        if len({c[1] for c in a['chosen']}) < len(a['chosen']): seen.append('equal areas chosen')
        if any(a['lines']): seen.append('a line inside')
        if 0 in a['lines']: seen.append('a line outside')
        if 1 in a['places']: seen.append('a place inside')
        if 0 in a['places']: seen.append('a place outside')
        flat = overlay.Shape(q['outline'])
        if q['margin']:
            if any(p and v and not flat.holds(*p, 1) for p, v in zip(q['places'], a['places'])): seen.append('a place in the margin alone')
            if any(0 < overlay.shared_area(overlay.Shape(p), flat) < v for p, v in zip(q['polygons'], exact)): seen.append('an area that the margin makes larger')
        if any(len(p) > 1 for p in q['outline']): seen.append('an outline with a hole')
        if len(q['outline']) > 1: seen.append('an outline with parts')
        seen.append(f"order {q['order']}, " + ('no margin' if q['margin'] == 0 else 'margin'))
    else: seen.append('refused, ' + a[1])
    return line_of(q), text_of(a), seen


def run(program, lines):
    with tempfile.TemporaryDirectory() as t:
        t = pathlib.Path(t); (t / 'in').write_text('\n'.join(lines) + '\n'); subprocess.run([program, t / 'in', t / 'out'], check=True, stdout=subprocess.DEVNULL); return (t / 'out').read_text().splitlines()


if __name__ == '__main__':
    program, seed, count = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]); many_ = int(sys.argv[4]) if len(sys.argv) > 4 else 1; tally = collections.Counter()
    seeds = [seed * 10 ** 7 + i for i in range(count)]
    if many_ > 1:
        with multiprocessing.Pool(many_) as p: rows = p.map(one, seeds, 20)
    else: rows = list(map(one, seeds))
    # Lists at their limits and one above.
    for key, more in (('polygons', []), ('lines', []), ('places', None)):
        for k in (10 ** 6, 10 ** 6 + 1):
            q = dict(margin=0, round=16, order='area', least=1, top=5, unit=1, outline=[], polygons=[], lines=[], places=[]); q[key] = [more] * k; rows.append((line_of(q), text_of(overlay.answer(q)), [f'{k} {key}']))
    # Two at once: the first reason in the order of the rule.
    bad = {'Argument': dict(margin=-1), 'Size': dict(places=[None] * (10 ** 6 + 1)), 'Range': dict(lines=[[[(0, 60 * DEG + 1)]]])}
    for a in bad:
        for b in bad:
            if a < b: q = dict(margin=0, round=16, order='area', least=1, top=5, unit=1, outline=[], polygons=[], lines=[], places=[]) | bad[a] | bad[b]; rows.append((line_of(q), text_of(overlay.answer(q)), [f'{a} and {b}']))
    got = run(program, [a for a, _, _ in rows]); wrong = 0; assert len(got) == len(rows)
    for (asked, want, seen), g in zip(rows, got):
        tally.update(seen)
        if want != g:
            wrong += 1
            if wrong < 6: print('asked ', asked[:1500], '\noverlay', want[:400], '\nprogram', g[:400])
    for k, v in sorted(tally.items()): print(f'{v:7}  {k}')
    print(wrong, 'of', len(rows), 'differ'); sys.exit(bool(wrong))
