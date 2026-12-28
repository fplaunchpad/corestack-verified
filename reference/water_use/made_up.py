"""Made-up inputs for water_use.py.

    python made_up.py SEED [COUNT] [FILE]

Makes COUNT pixels (default 1000) of 1 to 100 crop years, most with
at most 8, prints how often each branch and
status is reached and how near a half GPP comes, and writes the cases with their answers
to FILE, one JSON object in a line. G and margin are written with 30 decimals. A name with
count 0 was not reached.
"""
import json
import random
import re
import sys
from collections import Counter
from decimal import Decimal, localcontext
from pathlib import Path

import water_use
from water_use import M, ARGS, RANGES, LISTS, TABLE

USUAL = dict(ndvi=(100_000, 1_000_000), sun=(80_000, 300_000), warm=(280_000, 305_000),
             cold=(262_000, 290_000), damp=(300_000, 2_000_000), press=(80_000, 101_000),
             aet=(0, 6000), pet=(1000, 8000))
SPECIAL = dict(ndvi=[135_483, 135_484, 135_485, 941_935, 941_936], sun=[-1, 0, 1],
               warm=[273_150], cold=[265_150, 265_151, 267_150, 285_170, 285_171],
               damp=[0], press=[], aet=[0, 1, 2, 3, 6], pet=[0, 1, 2, 3, 6])


def values(r, name, p, wild):
    length, low, high = LISTS[name]
    out = []
    for _ in range(length):
        if r.random() < p:
            out.append(M)
        elif r.random() < wild:
            out.append(r.choice([low, high, r.randint(low, high)] + SPECIAL[name]))
        else:
            out.append(r.randint(*USUAL[name]))
    return out


def case(r):
    p, wild = r.choice([0, 0, 0.1, 0.3, 0.8]), r.choice([0, 0.05, 0.3])
    years = []
    count = r.randint(1, 8) if r.random() < 0.98 else r.choice([99, 100, 101])
    for _ in range(count):
        q = 1 if r.random() < 0.05 else p       # a year without any data
        y = {k: values(r, k, q, wild) for k in LISTS}
        y['kind'] = r.choice([M, 0, 11, 13, 17, 255, r.randint(0, 255)]
                             + list(TABLE) * 2)
        if r.random() < 0.3:                    # MAI at the limit and one beside it
            y['aet'][r.randint(0, 3)], y['pet'][r.randint(0, 3)] = 2500, 5000
            i = r.randint(0, 3)
            y['aet'][i], y['pet'][i] = r.choice([(2500, 5000), (2501, 5000), (50_001, 100_000)])
        if r.random() < 0.05:                   # G is 155641.5 at place 3
            y['kind'] = 6
            for k, v in dict(ndvi=1_000_000, sun=3125, warm=280_000, cold=290_000,
                             damp=2_000_000, press=100_000).items():
                y[k][2] = v
        years.append(y)
    a = {k: r.choice([ARGS[k], ARGS[k], low, high, r.randint(low, high)])
         for k, (low, high) in RANGES.items()}
    a['season'] = r.choice([[7, 8, 9, 10], [7, 8, 9, 10], list(range(1, 13)),
                            r.sample(range(1, 13), r.randint(1, 12))])
    a['limit'] = r.choice([500_000, 500_000, 0, 10**9, r.randint(0, 1_500_000)])
    a['dry'] = r.choice([1, 2, len(a['season']), r.randint(1, len(a['season']))])
    a['need'] = r.choice([1, 1, len(a['season']), r.randint(1, len(a['season']))])
    c = {'first': r.choice([1900, 1999, 2099, 2100, r.randint(1900, 2100)]), 'years': years,
         'args': a}
    if r.random() < 0.12:
        spoil(r, c)
    return c


def spoil(r, c):
    """One thing that has to be refused."""
    what = r.choice(['arg', 'season', 'dry', 'need', 'first', 'no year', 'length', 'range', 'kind'])
    y = r.choice(c['years'])
    if what == 'arg':
        k = r.choice(list(RANGES))
        c['args'][k] = r.choice([RANGES[k][0] - 1, RANGES[k][1] + 1])
    elif what == 'season':
        c['args']['season'] = r.choice([[], [7, 7], [0], [13]])
    elif what in ('dry', 'need'):
        c['args']['season'], c['args'][what] = [7, 8], 3
    elif what == 'first':
        c['first'] = r.choice([1899, 2101])
    elif what == 'no year':
        c['years'] = []
    elif what == 'length':
        y[r.choice(list(LISTS))].pop()
    elif what == 'range':
        k = r.choice(list(LISTS))
        y[k][0] = r.choice([LISTS[k][1] - 1, LISTS[k][2] + 1])
    elif what == 'kind':
        y['kind'] = r.choice([-1, 256])


def cases(seed, count):
    """Gives (case, answer), the same ones for the same seed."""
    r = random.Random(seed)
    for _ in range(count):
        c = case(r)
        yield c, water_use.whole_rule(c['first'], c['years'], **c['args'])


def as_text(x):
    """A fraction with 30 decimals."""
    with localcontext() as ctx:
        ctx.prec = 60
        return f'{Decimal(x.numerator) / Decimal(x.denominator):.30f}'


def main():
    seed = int(sys.argv[1])
    count = int(sys.argv[2]) if len(sys.argv) > 2 else 1000
    out = open(sys.argv[3], 'w') if len(sys.argv) > 3 else None
    status, nearest, halves = Counter(), None, 0
    for c, answer in cases(seed, count):
        if out:
            out.write(json.dumps({'case': c, 'answer': answer}, default=as_text) + '\n')
        if 'refused' in answer:
            status['refused: ' + answer['refused']] += 1
            continue
        for k in ('return period', 'intensity'):
            status[k + (', missing' if answer[k] == M else ', figure')] += 1
        for y in answer['years']:
            for k, v in [('total', y['aet']), ('total', y['pet'])] + [
                    ('mean ' + k, v) for k, v in y['means'].items()]:
                status[k + (', missing' if v == M else ', figure')] += 1
            for g, _, margin in y['detail']:
                if margin == 0:
                    halves += 1
                elif margin is not None and (nearest is None or margin < nearest):
                    nearest = margin
    print('Branches')
    for name in re.findall(r"note\('([^']+)'\)", Path(water_use.__file__).read_text()):
        print(f'{water_use.seen[name]:9}  {name}')
    print('Answers')
    for name in sorted(status):
        print(f'{status[name]:9}  {name}')
    print(f'G exactly a half: {halves}. Nearest to a half apart from these: '
          f'{float(nearest):.3g}')


if __name__ == '__main__':
    main()
