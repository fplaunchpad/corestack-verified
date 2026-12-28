"""Made-up inputs for wells.py.

    python made_up.py SEED [COUNT] [FILE]

Makes COUNT cases of the whole rule (default 60) and one of 40 years, 20 times as many of the archive test,
of ET over a period and of steps 5 to 7 alone, prints how often each branch and status is reached, and writes
the cases with their answers to FILE, one JSON object in a line. A name with count 0 was
not reached.
"""
import copy
import json
import random
import re
import sys
from collections import Counter
from datetime import date, timedelta
from pathlib import Path

import wells
from wells import M, ARGS, RANGES

F = 34_722_222


def some_args(r):
    a = {}
    for name, (low, high) in RANGES.items():
        a[name] = r.choice([ARGS[name], low, high, r.randint(low, high)])
    return a


def flux(r):
    return r.choice([F, 2 * F, r.randint(0, 2 * F), r.randint(0, 9), r.randint(-9, 0),
                     r.randint(-200_000_000, 200_000_000), 0, 200_000_000, -200_000_000])


def grid(r, cells, p):
    return [M if r.random() < p else flux(r) for _ in range(cells)]


def zone(r, cells):
    touched = r.sample(range(cells), 0 if r.random() < 0.1 else r.randint(1, cells))
    kind = r.random()
    if kind < 0.3:
        centre = []
    else:
        centre = r.sample(touched, r.randint(0, len(touched)))
    left, shares = 1_000_000, []
    for i in range(len(touched)):
        rest = len(touched) - i - 1
        s = r.choice([1, left - rest, r.randint(1, left - rest)])
        shares.append(s)
        left -= s
    return {'centre': centre, 'touched': [list(t) for t in zip(touched, shares)]}


def key(d):
    return [d.year, d.month, d.day]


def months(first, last):
    out, d = [], first.replace(day=1)
    while d < last:
        out.append(d)
        d = (d + timedelta(days=32)).replace(day=1)
    return out


def period_case(r):
    """ET of one watershed over a period of 1 to 70 days."""
    first = date(r.choice([2019, 2020]), r.randint(1, 12), r.randint(1, 28))
    last = first + timedelta(days=r.choice([1, 14, 14, 15, r.randint(1, 70)]))
    dc, mc = r.randint(1, 4), r.randint(1, 4)
    keep, p = r.choice([0, 0.5, 1, 1]), r.choice([0, 0, 0.3, 0.9])
    days = [first + timedelta(days=i) for i in range((last - first).days)]
    skip = r.random() < 0.1
    return {'first': key(first), 'last': key(last),
            'daily': [[key(d), grid(r, dc, p)] for d in days if r.random() < keep],
            'monthly': [[[d.year, d.month], grid(r, mc, p)] for d in months(first, last)
                        if not (skip and r.random() < 0.5)],
            'daily_zone': zone(r, dc), 'monthly_zone': zone(r, mc),
            'covered': r.random() < 0.7, 'all_covered': r.random() < 0.5,
            **{k: r.randint(0, 1) for k in ('low', 'gap', 'weight', 'each')}}


def run_period(c):
    c = dict(c)
    if not c['covered']:
        c['all_covered'] = False
    return wells.et(date(*c['first']), date(*c['last']),
                    {date(*k): g for k, g in c['daily']},
                    {tuple(k): g for k, g in c['monthly']},
                    c['daily_zone'], c['monthly_zone'], c['covered'], c['all_covered'],
                    c['low'], c['gap'], c['weight'], c['each'])


def steps_case(r):
    """Steps 5 to 7: P, Q, E of some years, then yield, known, part and n."""
    def depth_of_water(top):
        return M if r.random() < 0.1 else r.choice([0, r.randint(0, 9), r.randint(0, top)])
    top = r.choice([9, 2_000_000, 100_000_000])
    pqe = [[depth_of_water(top), depth_of_water(top), depth_of_water(1_500_000)]
           for _ in range(r.randint(1, 7))]
    if r.random() < 0.05:
        pqe[0][r.randint(0, 1)] = r.choice([100_000_000, 100_000_001])
    if r.random() < 0.1:                       # depths of 10 km and a little more
        pqe = [r.choice([[10_000, 0, 0], [10_001, 0, 0], [0, 10_000, 0], [0, 10_001, 0]])
               for _ in pqe]
        return {'pqe': pqe, 'part': 5000, 'n': r.choice([1, 2]), 'yield': 1000, 'known': 5000}
    part = r.choice([0, 5000, 10_000, r.randint(0, 10_000)])
    return {'pqe': pqe, 'part': part, 'n': r.choice([1, 2, 5, r.randint(1, 20)]),
            'yield': r.choice([M, 0, 1, 10**9, 400_000_000, 400_000_000, 20_000_000,
                               r.randint(1, 10**9)]),
            'known': r.choice([M, part, max(0, part - 1), 10_000, 10_000])}


def run_steps(c):
    try:
        change = [wells.balance(*v) for v in c['pqe']]
    except wells.Refused as e:
        return {'refused': str(e)}
    depth = [wells.well_depth(v, c['yield'], c['known'], c['part']) for v in change]
    return {'change': change, 'depth': depth, 'net': wells.net_change(depth, c['n'])}


def archive_case(r):
    nx, ny, dx, dy = r.randint(1, 3), r.randint(1, 3), r.randint(1, 9), r.randint(1, 9)
    west, north = r.randint(-20, 20), r.randint(-20, 20)
    if r.random() < 0.05:
        west, north = -2 * 10**9, 2 * 10**9
    n = r.randint(0, 4)
    want = list(range(100, 100 + n))
    have = list(want)
    if r.random() < 0.15 and n:
        have = r.choice([have[:-1], have[::-1], have + [100 + n], have[1:]])
    p = r.choice([0, 0, 0.2, 0.9])
    rain = [[M if r.random() < p else r.choice([0, 1, 10_000_000, r.randint(0, 99_999)])
             for _ in range(nx * ny)] for _ in have]
    shift = [r.choice([0, 0, 0, 0, 1, -1]) for _ in range(4)]
    area = [west + shift[0], north - ny * dy + shift[1], west + nx * dx + shift[2],
            north + shift[3]]
    g = [west, north, dx, dy, nx, ny]
    if r.random() < 0.1:
        i = r.randint(0, 6)
        if i in (0, 1):
            g[i] = r.choice([-1, 1]) * (2 * 10**9 + 1)
        elif i in (2, 3):
            g[i] = r.choice([0, 1, 10**9, 10**9 + 1])
        elif i in (4, 5):                      # no day, so no cell is needed
            g[i], want, have, rain = r.choice([0, 1, 10**6, 10**6 + 1]), [], [], []
        elif rain:
            rain[0][0] = r.choice([-1, 10_000_001])
    if r.random() < 0.05:
        i = r.randint(0, 1)                    # an area without width, or turned round
        area[i] = area[i + 2] + r.randint(0, 1)
    return {'have': have, 'rain': rain, 'marked': r.random() < 0.6, 'grid': g,
            'want': want, 'area': area, 'strict': r.randint(0, 1)}


def long_archive(n):
    """An archive of n days and one cell."""
    return {'have': list(range(n)), 'rain': [[1]] * n, 'marked': False,
            'grid': [0, 1, 1, 1, 1, 1], 'want': list(range(n)), 'area': [0, 0, 1, 1], 'strict': 1}


def run_archive(c):
    try:
        return wells.archive(**c)
    except wells.Refused as e:
        return {'refused': str(e)}


def whole_case(r, years=None):
    """Half of the cases are `good`: little is missing, so that there are figures."""
    good = years is not None or r.random() < 0.5
    long = years is not None
    years = years or r.choice([1, 1, 1, 1, 2, 3, 6])
    y0 = r.choice([2018, 2019, 1999, 2099, 1900, 2100])
    first, last = date(y0, 7, 1), date(y0 + years, 7, 1)
    D = (last - first).days
    C, W = r.randint(1, 3), r.randint(1, 3)
    if long:
        C, W = 1, 2
    elif years == 1 and r.random() < 0.3:
        C, W = r.randint(4, 8), r.randint(4, 12)
    args = some_args(r)
    if good or r.random() < 0.6:
        args['n'] = r.randint(1, min(years, 20))
    b = args['begin']
    # rain: whole, or with a few holes in one year, or with holes everywhere
    top = r.choice([0, 300, 1000, 9000, 400_000 if r.random() < 0.3 else 500])
    holes = 'none' if good else r.choice(['none', 'one year', 'everywhere'])
    if good:
        args['need'], top = r.choice([1, 20, 24]), r.choice([0, 300, 1000, 9000])
    p = {'none': 0, 'one year': 0, 'everywhere': r.choice([0.0005, 0.02])}[holes]
    hours = [[h, [M if r.random() < p else r.randint(0, top) for _ in range(C)]]
             for h in range(min(b, 0) - 2, 24 * D + max(b, 0) + 2)
             if r.random() >= p]
    if holes == 'one year':
        i = r.randrange(len(hours))
        hours[i][1][r.randrange(C)] = M
        del hours[r.randrange(len(hours))]
    r.shuffle(hours)
    pixels = [[r.randint(0, W), r.randint(0 if r.random() < 0.2 else 1, C)]
              for _ in range(r.choice([0, 3, 8, 12]))]
    if good:
        pixels += [[w, r.randint(1, C)] for w in range(1, W + 1)]
    q = 0 if good else r.choice([0, 0, 0.1])
    wet = r.choice([0, 500, 3000, 3000, 10_000_000 if not good and r.random() < 0.3 else 3000])
    runoff = [[M if r.random() < q else r.randint(0, wet) for _ in pixels]
              for _ in range(D)]
    dc, mc = r.randint(1, 3), r.randint(1, 3)
    keep, e = r.choice([0, 0.9, 1]), 0 if good else r.choice([0, 0, 0.1])
    days = [first + timedelta(days=i) for i in range(D)]
    lost = not good and r.random() < 0.2
    known = [r.choice([args['part'], max(0, args['part'] - 1), 10_000, r.randint(0, 10_000), M])
             for _ in range(W)]
    inp = {'day0': key(first), 'D': D, 'C': C, 'W': W, 'hours': hours, 'pixels': pixels,
           'runoff': runoff, 'daily_cells': dc, 'monthly_cells': mc,
           'daily': [[key(d), grid(r, dc, e)] for d in days if r.random() < keep],
           'monthly': [[[d.year, d.month], grid(r, mc, e)] for d in months(first, last)
                       if not (lost and r.random() < 0.1)],
           'daily_zones': [zone(r, dc) for _ in range(W)],
           'monthly_zones': [zone(r, mc) for _ in range(W)],
           'covered': [r.random() < 0.85 for _ in range(W)],
           'yield': [r.choice([0, M, 20_000_000, 666_666_667, 10**9, 1, r.randint(1, 10**9)])
                     for _ in range(W)],
           'known': known}
    if good:
        inp['yield'] = [r.choice([20_000_000, 10**9, r.randint(10**6, 10**9), 0 if r.random() < 0.2 else 7])
                        for _ in range(W)]
        inp['known'] = [r.choice([args['part'], 10_000]) for _ in range(W)]
        for z in inp['daily_zones'] + inp['monthly_zones']:
            if not z['touched']:
                z['touched'] = [[0, 1_000_000]]
        args['low'] = 1
    if r.random() < 0.3:                       # grids outside the years, which are not used
        inp['daily'] += [[key(first - timedelta(days=1)), grid(r, dc, e)], [key(last), grid(r, dc, e)]]
        inp['monthly'] += [[[y0, 6], grid(r, mc, e)], [[last.year, 7], grid(r, mc, e)]]
    if r.random() < 0.1:                       # a kind of grid that has no grid at all
        inp['daily'], inp['daily_cells'] = [], r.choice([dc, 1_000_000])
    if not long and r.random() < 0.05:         # a depth of -10 km, or a little beyond
        for h in inp['hours']:
            h[1] = [0] * C
        inp['daily'] = []
        inp['monthly'] = [[[d.year, d.month], [0] * mc] for d in months(first, last)]
        inp['pixels'] = [[w, 1] for w in range(1, W + 1)]
        inp['runoff'] = [[r.choice([10_000, 10_001]) if d == 9 else 0] * W for d in range(D)]
        inp['yield'], inp['known'] = [1000] * W, [10_000] * W
        inp['monthly_zones'] = [{'centre': [0], 'touched': [[0, 5]]}] * W
    return inp, args


def spoil(r, inp, args):
    """One thing that has to be refused."""
    inp, args = copy.deepcopy(inp), dict(args)
    what = r.choice(['arg', 'D', 'day0', 'hour twice', 'rate', 'rates', 'id', 'cell',
                     'runoff', 'grid twice', 'flux', 'centre', 'share', 'yield', 'known', 'W',
                     'year', 'year', 'grid cells', 'grid cells', 'C', 'touched twice',
                     'centre twice', 'shares', 'days of runoff', 'pixels of runoff',
                     'length of a grid', 'covered', 'no such day'])
    if what == 'arg':
        name = r.choice(list(RANGES))
        args[name] = r.choice([RANGES[name][0] - 1, RANGES[name][1] + 1])
    elif what == 'D':
        inp['D'] = r.choice([0, inp['D'] - 1, inp['D'] + 1])
    elif what == 'day0':
        inp['day0'] = [inp['day0'][0], 7, 2]
    elif what == 'hour twice':
        inp['hours'].append(copy.deepcopy(inp['hours'][0]))
    elif what == 'rate':
        inp['hours'][0][1][0] = r.choice([-1, 400_001, M - 1])
    elif what == 'rates':
        inp['hours'][0][1].append(0)
    elif what == 'id':
        inp['pixels'].append([inp['W'] + 1, 1])
        inp['runoff'] = [row + [0] for row in inp['runoff']]
    elif what == 'cell':
        inp['pixels'].append([1, inp['C'] + 1])
        inp['runoff'] = [row + [0] for row in inp['runoff']]
    elif what == 'runoff':
        inp['pixels'].append([0, 0])
        inp['runoff'] = [row + [10_000_001] for row in inp['runoff']]
    elif what == 'grid twice':
        inp['monthly'].append(inp['monthly'][0])
    elif what == 'flux':
        inp['monthly'][0][1][0] = 200_000_001
    elif what == 'centre':
        inp['monthly_zones'][0] = {'centre': [0], 'touched': []}
    elif what == 'share':
        inp['monthly_zones'][0] = {'centre': [], 'touched': [[0, r.choice([0, 1_000_001])]]}
    elif what in ('yield', 'known'):
        inp[what][0] = -1
    elif what == 'W':
        inp['W'] = 0
    elif what == 'year':
        inp['day0'][0] = r.choice([1899, 2101])
    elif what == 'grid cells':
        inp['daily'], inp['daily_cells'] = [], r.choice([0, 1_000_001])
    elif what == 'C':
        inp['C'] = 0
    elif what == 'touched twice':
        inp['monthly_zones'][0] = {'centre': [], 'touched': [[0, 1], [0, 1]]}
    elif what == 'centre twice':
        inp['monthly_zones'][0] = {'centre': [0, 0], 'touched': [[0, 1]]}
    elif what == 'shares':
        inp['monthly_cells'] = 2
        inp['monthly'] = [[k, (g + g)[:2]] for k, g in inp['monthly']]
        inp['monthly_zones'] = [{'centre': [], 'touched': [[0, 500_000], [1, 500_001]]}] * inp['W']
    elif what == 'days of runoff':
        inp['runoff'].pop()
    elif what == 'pixels of runoff':
        inp['runoff'][3].append(0)
    elif what == 'length of a grid':
        inp['monthly'][0][1].append(0)
    elif what == 'covered':
        inp['covered'].append(True)
    elif what == 'no such day':
        inp['daily'].append([[2019, 2, 29], [0] * inp['daily_cells']])
    return inp, args


def cases(seed, count):
    """Gives (kind, case, answer), the same ones for the same seed."""
    r = random.Random(seed)
    for _ in range(20 * count):
        c = archive_case(r)
        yield 'archive', c, run_archive(c)
        c = period_case(r)
        yield 'period', c, run_period(c)
        c = steps_case(r)
        yield 'steps 5 to 7', c, run_steps(c)
    for _ in range(count):
        inp, args = whole_case(r)
        if r.random() < 0.2:
            inp, args = spoil(r, inp, args)
        yield 'whole', {'input': inp, 'args': args}, wells.whole_rule(inp, **args)
    inp, args = whole_case(r, 40)
    yield 'whole', {'input': inp, 'args': args}, wells.whole_rule(inp, **args)
    for n in (20_000, 20_001):
        yield 'archive', long_archive(n), run_archive(long_archive(n))


def main():
    seed = int(sys.argv[1])
    count = int(sys.argv[2]) if len(sys.argv) > 2 else 60
    out = open(sys.argv[3], 'w') if len(sys.argv) > 3 else None
    status = Counter()
    for kind, case, answer in cases(seed, count):
        if out:
            out.write(json.dumps({'kind': kind, 'case': case, 'answer': answer}) + '\n')
        if isinstance(answer, dict) and 'refused' in answer:
            status[kind + ', refused: ' + answer['refused']] += 1
        elif kind == 'period':
            status['period, missing' if answer == M else 'period, figure'] += 1
        elif kind in ('whole', 'steps 5 to 7'):
            for name in ('change', 'depth', 'net'):
                for v in (v for w in answer[name] for v in (w if kind == 'whole' else [w])):
                    status[f'{kind}, {name}, ' + ('missing' if v == M else 'figure')] += 1
    print('Branches')
    for name in re.findall(r"note\('([^']+)'\)", Path(wells.__file__).read_text()):
        print(f'{wells.seen[name]:9}  {name}')
    print('Answers')
    for name in sorted(status):
        print(f'{status[name]:9}  {name}')


if __name__ == '__main__':
    main()
