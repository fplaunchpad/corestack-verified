#!/usr/bin/env python3
"""Changes each number of an input alone and looks for an effect: effects.py PROGRAM

An effect is another answer. A number that only leads to a refusal is counted apart, and one without either ends the test. The numbers that can only
be refused have to be those that are named here, no more and no fewer."""
import sys
from files import *
from examples_base import cell, half
run = Program(sys.argv[1]); runs = 0


def kind(numbers, at, values):
    """2 when one of the values gives another answer, 1 when one is refused, else 0."""
    global runs
    before = run(numbers); best = 0; runs += 1
    need(not isinstance(before[0], tuple), 'an input that is refused', before)
    for v in values:
        now = run(numbers[:at] + [v] + numbers[at + 1:]); runs += 1
        if now != before: best = max(best, 1 if isinstance(now[0], tuple) else 2)
        if best == 2: break
    return best


def report(name, kinds, only_refused):
    need(0 not in kinds.values(), name, 'has numbers without an effect:', [i for i in kinds if kinds[i] == 0][:20])
    got = {i for i in kinds if kinds[i] == 1}
    need(got == only_refused, name, 'can only be refused for other numbers:', sorted(got ^ only_refused)[:20])
    print(f'{name}: {len(kinds)} numbers, {len(kinds) - len(got)} change the answer, {len(got)} can only be refused')


SHAPE = 'how many things there are'
# Section 2: areas over 2 x 3 cells, one with a hole through which another is seen, and a mainland.
areas = [(7, cell(0, 0, 2, 3)), (4, [cell(0, 0, 2, 3)[0] + half[0]]), (1, cell(0, 2)), (0, cell(1, 1)), (6, cell(1, 2))]
f = regions(740, 5140, 2, 3, [1] * 6, areas, [cell(0, 0, 2, 2)])
values = lambda i, v: [v + d for d in (-1, 1, 2, -2, 3, -3, 6, -6, 9, 60, -60, 400, -400)] + [0, 1, 7200, -7200, 10 ** 6]
k = {i: kind(f, i, values(i, f[i])) for i in range(1, len(f))}
# Another unit moves every corner, so for it one area has the whole earth.
earth = [[[(-7200, -3600), (7200, -3600), (7200, 3600), (-7200, 3600)]]]
k[6] = kind(regions(740, 5140, 2, 3, [1] * 6, [(4, earth), (1, cell(0, 2))], []), 6, [41])
counts = {3, 4, 5, 7, 8}; at = 15
for code, o in areas:
    counts.add(at + 1); at += 2
    for p in o:
        counts.add(at); at += 1
        for r in p:
            counts.add(at); at += 1
            # An area with the code 0 has no cells, so its corners only have to be on the earth.
            if code == 0: counts |= set(range(at, at + 2 * len(r)))
            at += 2 * len(r)
counts |= {at, at + 1, at + 2}
report('regions', k, counts)

# Section 3: three years, the season in the second, and one row of two cells of which the first is in India. For each number of the rain there is an input of its own.
wet, dry = [15000] * 6 + [0] * 6, [0] * 12
def stations(first): return [wet if first - 1 <= d else dry for d in range(117)]
def base(k0=20, k1=20, r0=30, r1=20, swap=0, table=[[500, 40, 0]] * 7, regions_=(1, 1), st=None, rain=None, row=799):
    marks = [0, 1] if swap else [1, 0]
    r = rain or [[[500, 500] if s - 1 <= d else [0, 0] for d in range(117)] for s in (r0, r1, 20)]
    return onset(1982, row, 5140, 1, 2, list(regions_), marks, st or [stations(k0), stations(k1), stations(20)], r, table=table)
k = {}
for i in range(1, 16): k[i] = kind(base(), i, [base()[i] + d for d in (-1, 1, -600, 2100)])
k[3] = kind(base(r0=20), 3, [800])
for g in range(7):
    b = base(regions_=(g + 1, g + 1), r1=30, table=[[500, 2, 1]] * 7)
    for n in range(3): k[16 + 3 * g + n] = kind(b if n != 1 else base(regions_=(g + 1, g + 1), r0=15, r1=15, row=700, table=[[500, 40, 0]] * 7), 16 + 3 * g + n, [[501, -1], [1, 40], [0, 9]][n])
for i in (37, 38, 39, 40): k[i] = kind(base(table=[[500, 40, 0], [-1, 40, 0]] + [[500, 40, 0]] * 5, rain=[[[500, 0]] * 117] * 3), i, [2, 0, 1])
start = 41; never = {5, 6, *range(7, 16)}
# Number 1 and the first column say nothing about the answer: more years are only another shape, and all columns have the same way north.
never |= {1, 4}
late = [[500, 500] if e >= 115 else [0, 0] for e in range(117)]; full = [[500, 500]] * 117
for y in range(3):
    for d in range(117):
        # Six stations are wet on this day and the next, all are from the second day after it on, and none before. Each of the 12 is once among the six.
        for i in range(12):
            six = [15000 if (s - i) % 12 < 6 else 0 for s in range(12)]
            day = min(d, 115)
            st = [stations(20), stations(20), stations(20)]; st[y] = [six if e in (day, day + 1) else wet if e >= day + 2 or day < 14 and e >= 14 else dry for e in range(117)]
            at = start + y * 1404 + 12 * d + i
            k[at] = kind(base(st=st, rain=[late if y == 0 else full, full, full], row=800), at, [0, 2000001])
            # The last pair is that of days 115 and 116. Without one of them there is no Kerala day at all, or an earlier one that stays.
            if y == 2 or d < 14 or d > 114: never.add(at)
start += 3 * 1404
for y in range(3):
    for d in range(117):
        for c in range(2):
            day = min(d, 115); r = [[[500, 500] if e in (day, day + 1) or e >= day + 2 else [0, 0] for e in range(117)] if z == y else full for z in range(3)]
            at = start + 234 * y + 2 * d + c
            # In row 800 there is no way to go, so the search begins with the Kerala day, 15, and looks at day 14 too.
            k[at] = kind(base(k0=15, k1=15, swap=c, rain=r, row=800), at, [0, 2000001])
            if y == 2 or d < 14: never.add(at)
report('onset', k, never)

# Section 4 and 5: two cells and two past years. A weight counts when the two cells differ.
cells = [(3, [100 + i for i in range(28)], [[200 + i for i in range(28)], [150] * 28]), (2, [50] * 28, [[300] * 28, [310] * 28])]
f = deviation(cells); k = {i: kind(f, i, [0, 1, f[i] + 1000]) for i in range(1, len(f))}
gap = deviation([(3, [-1] + [100] * 27, cells[0][2]), cells[1]]); k[2] = kind(gap, 2, [1])
k[3] = kind(deviation([(1, [405] + [0] * 27, [[1000] + [0] * 27])]), 3, [1])
report('deviation', k, {4, 5, 6, 7})

# Section 6: four years without rain, the last a leap year and the season. One day with rain is then the only thing that counts.
zero = [[0] * 365] * 3 + [[0] * 366]
f = older(zero, percent=99); other = older([[9 if d == 200 else 0 for d in range(1, 366)]] + zero[1:], percent=99); k = {}
steps = [(d - 1) // 7 if d <= 364 else 0 for d in range(1, 366)]
for i, b, v in [(1, older([steps], percent=50), [80]), (2, older([steps], percent=50), [1]), (3, older([[9 if d == 140 else 0 for d in range(1, 366)]] , percent=98), [1]), (4, older([[5 if d > 128 else 0 for d in range(1, 366)]], percent=0), [1]),
                (5, older([[0] * 365, [9 if d == 200 else 0 for d in range(1, 366)]], percent=99), [0]), (6, f, [3, 5]), (7, f, [3, 5])]: k[i] = kind(b, i, v)
never = {6, 7}; at = 8
for y in zero:
    never.add(at); k[at] = kind(f, at, [364, 366, 367]); at += 1
    for d in range(1, len(y) + 1):
        k[at] = kind(f, at, [10 ** 9, -1])
        # Without rain bin 18 is given out anyway. With rain on day 200 it is not.
        if k[at] == 1 and d <= 364: k[at] = kind(other, at, [10 ** 9])
        if d > 364: never.add(at)
        at += 1
report('older onset', k, never)

# Section 6, step 1: three boxes, and an outline of two parts, one with a hole. The second box shares the most, and the third as much as the first.
def piece(w, s, e, n): return [(w, s), (e, s), (e, n), (w, n)]
table = [[0, 0, 10, 10, 11], [10, 0, 20, 10, 22], [20, 0, 30, 10, 33]]
def made(largest=1, first=50, third=50, up=0): return zone([[piece(first, 0, 200 + third, 100), piece(110, 20, 190, 30)], [piece(110, 20, 190, 29 + up)]], largest, unit=10, table=table, table_unit=1)
f = made(0); near = lambda i, v: [v + d for d in (-1, 1, -5, 5, -10, 10, -100, 100, -400, 400, 1000)]; k = {}
even = made(first=0, third=0, up=1); close = made(first=1, third=0, up=1); last = made(first=101, third=100, up=1); less = made(first=0, third=0)
for i in range(1, len(f)): k[i] = max(kind(b, i, near(i, b[i])) for b in (f, made(), even, less, close, last) if i < len(b) and len(b) == len(f))
counts = {4, 5}; at = 6 + 15
for p in ([4, 4], [4]):
    counts.add(at); at += 1
    for corners in p: counts.add(at); at += 1 + 2 * corners
report('zone', k, counts)
print(f'{runs} runs')
