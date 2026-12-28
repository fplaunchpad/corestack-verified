"""Made-up inputs for zones.py.

    python made_up.py SEED [COUNT] [FILE]

Makes COUNT cases (default 1000) of each kind: maps, bodies of a layer, watersheds,
areas, points in or out of a zone, windows, and six large maps. Prints how often each branch and status is
reached and how near a half the rounded numbers come, and writes the cases with their
answers to FILE, one JSON object in a line. Fractions are written as texts such as 1/3.
A name with count 0 was not reached.
"""
import json
import random
import re
import sys
from collections import Counter
from fractions import Fraction
from pathlib import Path

import zones

ROUNDS = ['none', 'second', 'whole']


def maps_case(r):
    n = r.choice([1, 1, 2, 3])
    rows, columns = r.randint(1, 7), r.randint(1, 7)
    if r.random() < 0.02:
        rows, columns = r.choice([(0, 0), (2, 0)])
    wet, unknown = r.choice([0.1, 0.4, 0.6, 0.9]), r.choice([0, 0.05, 0.3])

    def code():
        if r.random() < unknown:
            return r.choice([0, 14, 255, -1])
        return r.choice([2, 3, 4]) if r.random() < wet else r.choice([1, 5, 6, 7, 8, 13])

    dx, dy = [r.choice(['0.0001', '0.00026949458523585647', '0.000000001', '1/3', '0.0000000007',
                        '0.3' if r.random() < 0.3 else '0.0002']) for _ in range(2)]
    if r.random() < 0.05:
        dx = '0.5'
    x0, y0 = r.choice([('78', '13.5'), ('-180', '60'), ('-0.0000000005', '0.0000000005'),
                       (f'{r.randint(-170, 170)}.{r.randint(0, 9999)}',
                        f'{r.randint(-50, 50)}.{r.randint(0, 9999)}'),
                       (str(180 - columns * Fraction(dx)), str(rows * Fraction(dy) - 60))])
    in_area = r.choice([1, 1, 0.8, 0.5])
    c = {'maps': [[[code() for _ in range(columns)] for _ in range(rows)] for _ in range(n)],
         'grid': [x0, y0, dx, dy],
         'inside': [[r.random() < in_area for _ in range(columns)] for _ in range(rows)],
         'areas': [r.choice([r.randint(980_000, 1_000_000), 7_000_000, 1, 2 * 10**9])
                   for _ in range(rows)],
         'gap': r.choice(['ignore', 'strict']), 'years': r.choice(['all', 'but_last']),
         'join': r.choice([4, 8]), 'least': r.choice([1, 1, 2, r.randint(1, 9)]),
         'round': r.choice(ROUNDS)}
    if r.random() < 0.1:
        spoil_maps(r, c)
    return c


def spoil_maps(r, c):
    what = r.choice(['no map', 'maps', 'inside', 'areas', 'dx', 'west', 'south', 'area', 'least'])
    if what == 'no map':
        c['maps'] = []
    elif what == 'maps':
        c['maps'].append(c['maps'][0] + [[2]])
    elif what == 'inside':
        c['inside'] = c['inside'][:-1] if c['inside'] else [[True]]
    elif what == 'areas':
        c['areas'].append(5)
    elif what == 'dx':
        c['grid'][r.choice([2, 3])] = r.choice(['0', '-1/2'])
    elif what == 'west':
        c['grid'][0] = '-180.0000001'
    elif what == 'south':
        c['grid'][1] = '-60'
        c['maps'], c['inside'], c['areas'] = [[[2]]], [[True]], [1]
    elif what == 'area' and c['areas']:
        c['areas'][0] = r.choice([0, 2 * 10**9 + 1])
    elif what == 'least':
        c['least'] = 0


def ring(r, x, y, size):
    """A ring near (x, y): a box, a triangle, any corners, a line or a figure of eight."""
    def p(a, b):
        return [str(x + a * size), str(y + b * size)]
    kind = r.choice(['box', 'box', 'triangle', 'any', 'any', 'line', 'eight', 'uneven eight',
                     'short'])
    if kind == 'box':
        out = [p(0, 0), p(1, 0), p(1, 1), p(0, 1)]
    elif kind == 'triangle':
        out = [p(0, 0), p(1, 0), p(0, 1)]
    elif kind == 'any':
        out = [p(Fraction(r.randint(0, 99), 99), Fraction(r.randint(0, 99), 99))
               for _ in range(r.randint(3, 9))]
    elif kind == 'line':
        out = [p(0, 0), p(1, 1), p(2, 2)]
    elif kind == 'eight':
        out = [p(0, 0), p(1, 1), p(1, 0), p(0, 1)]
    elif kind == 'uneven eight':
        out = [p(0, 0), p(1, 1), p(1, 0), p(0, r.choice([Fraction(1, 2), Fraction(1000001, 1000000)]))]
    else:
        out = [p(0, 0), p(1, 0)] if r.random() < 0.3 else [p(0, 0), p(1, 0), p(0, 1)]
    if r.random() < 0.5:
        out.reverse()
    if r.random() < 0.3:
        out.append(out[0])
    return out


def parts_of(r):
    size = r.choice([Fraction(1, 1000), Fraction(1, 1000), Fraction(1, 100), Fraction(1, 10**9),
                     Fraction(1, 10**10), 1, 2, Fraction(1999, 1000)])
    x, y = r.choice([(78, 13), (Fraction(r.randint(-1700, 1700), 10), Fraction(r.randint(-570, 570), 10)),
                     (180 - size, 60 - size), (-180, -60), (0, 0)])
    parts = []
    for _ in range(r.choice([0] + [1] * 12 + [2, 3])):
        part = [ring(r, x, y, size)]
        for _ in range(r.choice([0, 0, 0, 1, 2])):
            q = Fraction(r.randint(0, 2), 4) * size
            part.append(ring(r, x + q, y + q, r.choice([size, size / 4, size / 4, size / 4])))
        parts.append(part)
        if r.random() < 0.8:
            x += size
    if parts and r.random() < 0.03:
        parts[0][0][0] = r.choice([['180.001', '10'], ['0', '-60.0001'], [str(x - 3), str(y)]])
    return parts


STORED = [None, 'N/A', '', '  ', 'nan', 'inf', '1,2', '0', '-1', '-0.000000005', '0.000000005',
          '0.0000000049999', '0.000000004', '1e-3', ' 0.5 ', '1E2', '10000000', '10000000.000000005',
          '10000000.0000000049', '0.123456785', 0.123456785, '.', '5.', '+.5', '1_0', '\t1',
          '1' + ' ' * 39, '1' + ' ' * 40, '1e' + '0' * 37 + '1', '1e' + '0' * 38 + '1', '1e99', '1e-99', '0.5222651771', 0, -1, 3, float('nan'),
          float('inf'), 0.000000005, 0.2, 1e300]


def body_case(r):
    stored = r.choice(STORED + [f'{r.uniform(0, 3):.10f}', r.uniform(0, 3), f'{r.random():.9f}'])
    return {'parts': parts_of(r), 'stored': stored, 'prefer': r.choice(['stored', 'stored', 'shape']),
            'round': r.choice(ROUNDS)}


def area_case(r):
    """Areas over the whole range, dense where `second` falls."""
    return r.choice([r.choice([0, 1, 2, 10**15, 10**15 + 1]), r.randint(1, 9999),
                     r.randint(14 * 10**6, 60 * 10**6), r.randint(14 * 10**6, 60 * 10**6),
                     r.randint(61_480_000_000, 61_500_000_000), int(10 ** r.uniform(0, 15))])


def point_case(r):
    """A centre, a point and a radius, often with the point on the circle or 1 mm off."""
    centre = [r.randint(-179 * 10**9, 179 * 10**9), r.randint(-59 * 10**9, 59 * 10**9)]
    x, y = (Fraction(v, 10**9) for v in centre)
    kx, ky = zones.scales(y)
    R = 5 * r.randint(1, 400_000)
    a, b = r.choice([(1, 0), (0, 1), (Fraction(3, 5), Fraction(4, 5)), (Fraction(-4, 5), Fraction(3, 5))])
    return {'centre': centre, 'point': [str(x + a * R / kx), str(y + b * R / ky)],
            'radius': R + r.choice([0, 0, 1, -1])}


def window_case(r):
    def day():
        y = r.choice([2017, 2018, 2019, 2020, 2020, 1900, 2000, 1, 9999, 0, 10_000])
        if r.random() < 0.8:
            y = r.randint(2016, 2020)
        m, d = r.choice([(7, 1), (7, 1), (6, 30), (6, 30), (7, 2), (6, 29), (2, 29), (2, 30), (13, 1),
                         (12, 31), (1, 1), (r.randint(1, 12), r.randint(1, 28))])
        return [y, m, d]
    c = {'first': day(), 'last': day(), 'y1': None, 'y2': None,
         'part': r.choice(['accept', 'whole', 'refuse'])}
    if r.random() < 0.7:
        c['last'][0] += r.randint(0, 3)
    for name, year in (('first', 'y1'), ('last', 'y2')):
        if r.random() < 0.25:
            c[year] = r.choice([2016, 2017, 2018, 2019, 1, 0, 9998, 9999])
            if r.random() < 0.7:
                c[name] = None
            else:
                c[year] = r.choice([c[year], -5, 10**9])
        elif r.random() < 0.04:
            c[name] = None
    return c


def area_answer(area):
    out = {}
    for round in ROUNDS:
        try:
            out[round] = zones.zone((78 * 10**9, 13 * 10**9), area, round)
        except zones.Refused as e:
            return {'refused': str(e)}
    return out


def fractions(x):
    """Texts of positions as fractions, in lists of lists."""
    return [fractions(v) for v in x] if isinstance(x, list) else Fraction(x)


def large_maps():
    """A body of 10^15 cm2 and one of 2 * 10^9 more, each before a small body, and maps
    with 50,000 and 50,001 rows and columns."""
    usual = dict(gap='ignore', years='all', join=4, least=1, round='none')
    for more in (6, 2):
        m = [[2] * 1000 for _ in range(500)] + [[more] + [6] * 999, [6] * 999 + [2]]
        yield dict(usual, maps=[m], grid=['78', '13.5', '0.001', '0.001'],
                   inside=[[True] * 1000 for _ in m], areas=[2 * 10**9] * 502)
    for n in (50_000, 50_001):
        line = [2 if i % 9999 == 0 else 6 for i in range(n)]
        grid = ['78', '13.5', '0.0001', '0.0001']
        yield dict(usual, maps=[[line]], grid=grid, inside=[[True] * n], areas=[10**6])
        yield dict(usual, maps=[[[v] for v in line]], grid=grid, inside=[[True]] * n,
                   areas=[10**6] * n)


def cases(seed, count):
    """Gives (kind, case, answer), the same ones for the same seed."""
    r = random.Random(seed)
    for _ in range(count):
        c = maps_case(r)
        yield 'maps', c, zones.from_maps(**{**c, 'grid': fractions(c['grid'])})
        c = body_case(r)
        yield 'body', c, zones.from_outline(**{**c, 'parts': fractions(c['parts'])})
        c = parts_of(r)
        yield 'watershed', c, zones.watershed(fractions(c))
        c = area_case(r)
        yield 'area', c, area_answer(c)
        c = point_case(r)
        yield 'point', c, zones.inside_zone(fractions(c['point']),
                                            [Fraction(v, 10**9) for v in c['centre']], c['radius'])
        c = window_case(r)
        yield 'window', c, zones.window(**c)
    for c in large_maps():
        yield 'maps', c, zones.from_maps(**{**c, 'grid': fractions(c['grid'])})


def main():
    seed = int(sys.argv[1])
    count = int(sys.argv[2]) if len(sys.argv) > 2 else 1000
    out = open(sys.argv[3], 'w') if len(sys.argv) > 3 else None
    status, nearest = Counter(), {}
    for kind, case, answer in cases(seed, count):
        if out:
            out.write(json.dumps({'kind': kind, 'case': case, 'answer': answer}) + '\n')
        found = [answer]
        if isinstance(answer, dict):
            if 'refused' in answer:
                status[f"{kind}, refused: {answer['refused']}"] += 1
            else:
                status[kind + ', answered'] += 1
            if kind == 'maps':
                found = answer.get('bodies', [])
                for b in found:
                    status['maps, one body' + (', refused: ' + b['refused'] if 'refused' in b else '')] += 1
            elif kind == 'area':
                found = list(answer.values())
        for z in found:
            if isinstance(z, dict) and 'margin' in z:
                nearest['radius'] = min(nearest.get('radius', 1), z['margin'])
                y = Fraction(z['centre'][1], 10**9)
                near = min(zones.margin(v) for v in zones.scales_exact(y))
                nearest['kx or ky'] = min(nearest.get('kx or ky', 1), float(near))
    print('Branches')
    for name in re.findall(r"note\('([^']+)'\)", Path(zones.__file__).read_text()):
        print(f'{zones.seen[name]:9}  {name}')
    print('Answers')
    for name in sorted(status):
        print(f'{status[name]:9}  {name}')
    for name, v in nearest.items():
        print(f'Nearest to a half, {name}: {v:.3g}')


if __name__ == '__main__':
    main()
