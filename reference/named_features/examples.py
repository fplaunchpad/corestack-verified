"""The worked examples of section 4 of rule_3.md, and those of section 8 that belong to it. Prints which agree."""
import sys
from fractions import Fraction

from named_features import answer, disc

M = None
good = bad = 0
K = 1_197_746_466


def check_that(name, got, expected):
    global good, bad
    ok = got == expected
    good, bad = good + ok, bad + (not ok)
    print(('agrees   ' if ok else 'DIFFERS  ') + name + ('' if ok else f': program {got}, rule {expected}'))


def u(v):
    return int(Fraction(str(v)) * 10**15)


def at(*corners):
    return [M if p is M else [u(p[0]), u(p[1])] for p in corners]


def box(west, south, east, north):
    return [[at((west, south), (east, south), (east, north), (west, north))]]


POLYGONS = [box('78.009', '13.5', '78.011', '13.51'), box('78.01', '13.51', '78.02', '13.52'), box('78.0042', '13.5', '78.0052', '13.51')]
FORM = {'question': 'named', 'margin': 0, 'round': 16, 'order': 'area', 'least': 10**8, 'top': 5, 'unit': 10**7, 'outline': box(78, '13.5', '78.01', '13.51'), 'polygons': [], 'lines': [], 'places': []}
WIDE = 5 * 10**12


def ask(**more):
    found = answer({**FORM, **more})
    return found.get('refused') or found['answer']


got = ask(polygons=POLYGONS)
check_that('4.1', [got[name] for name in ('chosen', 'large', 'areas', 'cut')], [[[1, K, 120], [3, K, 120]], 2, [K, 0, K], 0])
got = [ask(polygons=POLYGONS, top=1, order=order) for order in ('area', 'list')]
check_that('4.1 with `top` 1', [[its['chosen'], its['cut']] for its in got], [[[[1, K, 120]], 1], [[[1, K, 120]], 0]])
got = ask(polygons=POLYGONS, margin=WIDE)
check_that('4.2', [got['areas'], [i for i, _, _ in got['chosen']]], [[2 * K, 2_347_431_776, K], [1, 2, 3]])
check_that('4.2 with `round` 1', ask(polygons=POLYGONS, margin=WIDE, round=1)['areas'][1], 1_497_121_891)
TWO = FORM['outline'] + box('78.03', '13.5', '78.04', '13.51')
check_that('4.3', ask(outline=TWO, polygons=[box('78.004', '13.5', '78.036', '13.51')])['areas'], [12 * K])
thin = [[[[u(78), u('13.5')], [u(78) + w, u('13.5')], [u(78) + w, u('13.51')], [u(78), u('13.51')]]] for w in (83_490_123_192, 83_490_123_193)]
got = ask(polygons=[[its] for its in thin])
check_that('4.4', [got['areas'], [i for i, _, _ in got['chosen']]], [[10**8, 10**8], [2]])
PLACES = at((78, '13.505'), ('78.01', '13.505'), ('78.015', '13.505'), ('78.015000000000001', '13.505'), ('78.0135', '13.5135'), M)
check_that('4.5', [ask(places=PLACES, **more)['places'] for more in ({}, {'margin': WIDE}, {'margin': WIDE, 'round': 1})], [[1, 0, 0, 0, 0, M], [1, 1, 1, 0, 1, M], [1, 1, 1, 0, 0, M]])
RIDGES = [[at(('77.99', '13.505'), ('78.02', '13.505'))], [at(('78.01', '13.5'), ('78.01', '13.51'))], [at(('78.012', '13.5'), ('78.012', '13.51')), at((78, '13.505'))], [at(('78.015', '13.505'), ('78.02', '13.505'))]]
check_that('4.6', [ask(lines=RIDGES, margin=margin)['lines'] for margin in (0, WIDE)], [[1, 0, 0, 0], [1, 1, 1, 0]])
got = ask(polygons=[POLYGONS[1]] * 9_999 + POLYGONS[:1])
check_that('4.7', [got['chosen'][0][0], got['large']], [10_000, 1])
check_that('4.8', [ask(outline=[], polygons=its, margin=WIDE)[name] for its in (POLYGONS, []) for name in ('chosen', 'large')], [[], 0, [], 0])
check_that('4.9', disc(5 * 10**12, 2), [(x * 10**12, y * 10**12) for x, y in ((-5, 0), (-3, -4), (0, -5), (4, -3), (5, 0), (3, 4), (0, 5), (-4, 3))])
NORTH = box(78, '59.9', 79, 60)
check_that('7.5', ask(margin=10**13 + 1), 'Argument')
check_that('7.6', ask(least=0), 'Argument')
check_that('7.7', [ask(outline=NORTH, margin=1), ask(outline=NORTH)['large']], ['Range', 0])
print(f'{good} agree, {bad} differ')
sys.exit(bad > 0)
