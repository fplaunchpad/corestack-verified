"""Made-up inputs for areas.py.

    made_up.py SEED [COUNT] [FILE]

Makes COUNT small cases (default 10,000), each limit and each fault that is refused (one fault in
a case), and some large cases. Prints how often each branch, limit and refusal was reached.

FILE gets one case on each line as JSON: `kind`, the inputs with the names of areas.py, and
`answer`. The answer is "refused", or a list of [watershed, whole, [[area, open, under, share],
...]] for the watersheds that have pixels. All numbers of the others are missing. A kind such as
`table crops {...}` names the function of areas.py that built the table, and its arguments."""
import copy
import json
import random
import sys
from collections import Counter
import areas
from areas import HIGHEST, LOWEST, M

EXPECTED = """
1 filled|1 missing, no fill|1 the class of fill in the data|2 open|2 yes|2 no
3 all no|3 all yes|3 all open|3 any no|3 any yes|3 any open|3 all yes, no test|3 any no, no test
3 all no, beside an open test|3 any yes, beside an open test
4 no pixels|pixel in no watershed|4 several terms yes on a pixel|4 no below
4 open: only below|4 open: a term, below is None|4 open: a term, below is yes
4 open: a term, below is no|4 open: a term, below is open|4 open pixel that counts in area
4 under 0, area above 0|4 under 0, area 0|4 share, s = area|4 share, s less than area
4 share exact|4 share a half|4 share rounded down|4 share rounded up|4 share very near a half
limit: W = 1000000|limit: rows = 1000000|limit: columns = 1000000|limit: pixel of 1 cm2
limit: pixel of 10^11 cm2|limit: grid of 10^16 cm2|limit: id = W|limit: 20 maps|limit: 1 map
limit: class -32768|limit: class 32767|limit: fill -32768|limit: fill 32767
limit: 200 figures|limit: 1 figure|limit: 20 terms|limit: 20 tests|limit: 64 ranges|limit: weight 10
limit: range -32768 to 32767|limit: area 2 x 10^18|limit: share 200000000
shape: the same map twice in a selection|shape: the same test twice in a selection
shape: the same figure twice|shape: ranges that overlap|shape: class at lo|shape: class at hi
shape: class just below lo|shape: class just above hi
refused: W|refused: number of rows|refused: number of columns|refused: length of a
refused: area of a pixel|refused: area of the grid|refused: length of id|refused: id
refused: number of maps|refused: length of a map|refused: class|refused: length of fill
refused: fill|refused: number of figures|refused: number of terms|refused: weight|refused: word
refused: number of tests|refused: map that is not there|refused: number of ranges
refused: end of a range|refused: lo above hi|refused: number of pixels
""".replace('\n', '|').strip('|').split('|')


# ---- small cases --------------------------------------------------------------------------

def a_range(r, pool):
    c = r.choice(pool)
    how = r.random()
    if how < 0.5:
        return c, c
    if how < 0.6:
        return LOWEST, HIGHEST
    if how < 0.7:
        return r.choice([(LOWEST, c), (c, HIGHEST)])
    lo, hi = sorted((c, r.choice(pool)))
    return max(LOWEST, lo - r.choice([-1, 0, 1]) if lo < hi else lo), hi


def a_selection(r, K, pool):
    tests = [(r.randrange(K), [a_range(r, pool) for _ in range(r.choice([1, 1, 2, 3]))])
             for _ in range(r.choice([0, 1, 1, 2, 2, 3]))]
    if tests and r.random() < 0.1:
        tests.append(r.choice(tests))
    return r.choice(['all', 'any']), tests


def some_figures(r, K, pool):
    figures = []
    for _ in range(r.choice([1, 2, 3])):
        terms = [(r.choice([1, 1, 2, 3, r.randint(1, 10)]), a_selection(r, K, pool))
                 for _ in range(r.choice([1, 1, 2, 3]))]
        below = r.choice([None, areas.WHOLE, a_selection(r, K, pool), a_selection(r, K, pool)])
        figures.append((terms, below))
    if r.random() < 0.05:
        figures.append(figures[0])
    return figures


def a_grid(r, pools):
    """All inputs but the table. Each map has its own classes in `pools`."""
    rows, columns, W = r.randint(1, 5), r.randint(1, 5), r.choice([1, 1, 2, 3, 6])
    size = r.choice([lambda: 1_000_000, lambda: r.randint(1, 9), lambda: r.randint(1, 10**7),
                     lambda: r.randint(8_000_000, 9_000_000),
                     lambda: 10**11 - r.choice([0, 0, r.randint(0, 10**10)])])
    gaps = r.choice([0, 0.1, 0.4])

    def one(pool):
        return [[M if r.random() < gaps else r.choice(pool) for _ in range(columns)]
                for _ in range(rows)]
    return dict(W=W, rows=rows, columns=columns, a=[size() for _ in range(rows)],
                ids=[[r.choice([0, W, *range(1, W + 1)]) for _ in range(columns)]
                     for _ in range(rows)], maps=[one(p) for p in pools])


def free_case(r):
    K = r.choice([1, 1, 2, 3])
    pool = r.choice([[0, 1], [6, 8, 9, 10], list(range(14)), [LOWEST, LOWEST + 1, -1, 0, HIGHEST - 1,
                                                             HIGHEST]])
    return 'free', {**a_grid(r, [pool] * K),
                    'fill': [r.choice([M, M, r.choice(pool)]) for _ in range(K)],
                    'figures': some_figures(r, K, pool)}


COVER = list(range(14))


def table_case(r):
    name = r.choice(['streams', 'crops', 'gain_of_forest', 'edge_of_forest', 'trees_among_shrubs',
                     'tree_classes', 'soil_health', 'any_classes', 'any_classes_any_year'])
    args = {}
    if name == 'crops':
        last = r.choice([2017, 2018, 2019, 2024, r.randint(2017, 2036)])
        years = range(2017, last + 1)
        args = {'last': last, 'wanted': sorted(r.sample(years, r.randint(0, min(3, len(years)))))}
        pools = [r.choice([COVER, [6, 8, 9, 10, 11], [6, 7]]) for _ in years]
    elif name == 'tree_classes':
        args = {'which': r.choice(['density', 'height', 'change'])}
        pools = [{'density': [0, 1, 2], 'height': [0, 1, 2, 3],
                  'change': [-2, -1, 0, 1, 2, 3, 4, 5]}[args['which']] + [-9999]]
    elif name.startswith('any'):
        args = {'classes': r.sample(COVER, r.randint(1, 4)) + r.choice([[], [(8, 11)]])}
        if name == 'any_classes_any_year':
            args['years'] = r.randint(1, 5)
        pools = [COVER] * args.get('years', 1)
    else:
        pools = {'streams': [list(range(13))], 'soil_health': [COVER],
                 'gain_of_forest': [[0, 0, 0, 1], [0, 1, 1, 35, -1], [0, 1, 1]],
                 'edge_of_forest': [[0, 3, 6, 7], [-2, -1, -1, 0, 1], [0, 1, 1], [0, 1, 1]],
                 'trees_among_shrubs': [[0, 1, 1, 1, 2], [0, 0, 1, 2], COVER, COVER + [14]]}[name]
    t = getattr(areas, name)(**args)
    return f'table {name} {json.dumps(args)}', {**a_grid(r, pools), 'fill': t['fill'],
                                                'figures': t['figures']}


def half_case(r, under, k, more):
    """One class on two parts of a grid of one column. The share is as near below, or above,
    k + 1/2 as whole numbers allow, or on it."""
    part = (2 * k + 1) * under // 2_000_000 + more
    a = []
    for total in (part, under - part):
        n = -(-total // 10**11)
        a += [10**11] * (n - 1) + [total - (n - 1) * 10**11] if n else []
        if total == part:
            first = n
    rows = len(a)
    t = areas.any_classes([8])
    return 'share near a half', dict(W=1, rows=rows, columns=1, a=a, ids=[[1]] * rows,
                                     maps=[[[8]] * first + [[6]] * (rows - first)],
                                     fill=t['fill'], figures=t['figures'])


def small_case(r):
    how = r.random()
    if how < 0.55:
        return free_case(r)
    if how < 0.95:
        return table_case(r)
    under = r.choice([2_000_000 * r.randint(1, 500_000), r.randint(10**6, 10**12)])
    return half_case(r, under, r.randrange(999_999), r.choice([0, 0, 1]))


# ---- faults -------------------------------------------------------------------------------

def faults(r):
    """(expected reason, change of a valid case). Each makes one fault."""
    def put(name, v):
        return lambda c: c.__setitem__(name, v)

    def cell(name, v):
        def change(c):
            grid = c['ids'] if name == 'ids' else r.choice(c['maps'])
            r.choice(grid).__setitem__(r.randrange(c['columns']), v if v is not None else c['W'] + 1)
        return change

    def length(get, add):
        def change(c):
            x = get(c)
            x.append(copy.deepcopy(x[0])) if add else x.pop()
        return change

    def term(change_term):
        def change(c):
            terms, _ = r.choice(c['figures'])
            i = r.randrange(len(terms))
            terms[i] = change_term(*terms[i])
        return change

    def selection(new):
        """In a term or in `below`."""
        def change(c):
            i = r.randrange(len(c['figures']))
            terms, below = c['figures'][i]
            if r.random() < 0.5:
                c['figures'][i] = (terms, new(c))
            else:
                terms[r.randrange(len(terms))] = (1, new(c))
        return change

    def test(number, ranges):
        return selection(lambda c: ('all', [(len(c['maps']) if number is None else number, ranges)]))

    def no_grid(rows, columns):
        def change(c):
            c.update(rows=rows, columns=columns, a=[1] * rows, ids=[[1] * columns] * rows,
                     maps=[[[8] * columns] * rows for _ in c['maps']])
        return change

    def maps(n):
        def change(c):
            c.update(maps=[c['maps'][0]] * n, fill=[M] * n, figures=[([(1, areas.WHOLE)], None)])
        return change

    def of_figure(new):
        return lambda c: c['figures'].__setitem__(r.randrange(len(c['figures'])), new)

    one = (1, areas.WHOLE)
    ok = [(8, 8)]
    yield 'W', lambda c: c.update(W=0, ids=[[0] * c['columns']] * c['rows'])
    yield 'W', put('W', 1_000_001)
    yield 'number of rows', no_grid(0, 1)
    yield 'number of columns', no_grid(1, 0)
    for v in (0, -5, 10**11 + 1):
        yield 'area of a pixel', lambda c, v=v: c['a'].__setitem__(r.randrange(c['rows']), v)
    for v in (-1, M, None):
        yield 'id', cell('ids', v)
    for v in (LOWEST - 1, HIGHEST + 1, M - 1, M + 1):
        yield 'class', cell('maps', v)
        yield 'fill', lambda c, v=v: c['fill'].__setitem__(r.randrange(len(c['fill'])), v)
    for add in (False, True):
        yield 'length of a', length(lambda c: c['a'], add)
        yield 'length of id', length(lambda c: c['ids'], add)
        yield 'length of id', length(lambda c: r.choice(c['ids']), add)
        yield 'length of a map', length(lambda c: r.choice(c['maps']), add)
        yield 'length of a map', length(lambda c: r.choice(r.choice(c['maps'])), add)
        yield 'length of fill', length(lambda c: c['fill'], add)
    yield 'number of maps', maps(0)
    yield 'number of maps', maps(21)
    yield 'number of figures', put('figures', [])
    yield 'number of figures', put('figures', [([one], None)] * 201)
    yield 'number of terms', of_figure(([], None))
    yield 'number of terms', of_figure(([one] * 21, None))
    for v in (0, 11, -1):
        yield 'weight', term(lambda w, s, v=v: (v, s))
    yield 'number of tests', selection(lambda c: (r.choice(['all', 'any']), [(0, ok)] * 21))
    yield 'map that is not there', test(-1, ok)
    yield 'map that is not there', test(None, ok)
    yield 'number of ranges', test(0, [])
    yield 'number of ranges', test(0, ok * 65)
    for v in ((LOWEST - 1, 0), (0, HIGHEST + 1), (M, M), (M, 5)):
        yield 'end of a range', test(0, [v])
    yield 'lo above hi', test(0, [(9, 8)])
    yield 'lo above hi', test(0, ok + [(HIGHEST, LOWEST)])
    # These do not go to FILE: another language may have no way to write them.
    yield 'word', selection(lambda c: ('some', []))
    yield 'W', put('W', 1.0)
    yield 'W', put('W', True)
    yield 'class', cell('maps', 8.0)
    yield 'class', cell('maps', float(M))


# ---- limits and large cases ---------------------------------------------------------------

def limits(r):
    pool = [LOWEST, -1, 0, 8, HIGHEST]

    def ranges(n):
        return [a_range(r, pool) for _ in range(n)]
    grid = a_grid(r, [pool] * 20)
    fill = [r.choice([M, LOWEST, HIGHEST]) for _ in range(20)]

    def selection(n):
        return r.choice(['all', 'any']), [(j, ranges(64)) for j in r.sample(range(20), n)]
    yield 'limits: figures', {**grid, 'fill': fill, 'figures': [
        ([(r.randint(1, 10), a_selection(r, 20, pool))], a_selection(r, 20, pool))
        for _ in range(200)]}
    yield 'limits: terms, tests, ranges', {**grid, 'fill': fill, 'figures': [
        ([(10, selection(20)) for _ in range(20)], selection(20))]}
    for v in (LOWEST, HIGHEST):
        yield 'limits: fill', {**a_grid(r, [pool]), 'fill': [v], 'figures': [
            ([(1, ('all', [(0, [(v, v)])]))], areas.WHOLE)]}


def large(r):
    t = areas.any_classes([8])
    t = {'fill': t['fill'], 'figures': t['figures']}
    n = 1_000_000
    yield 'large: W', dict(W=n, rows=1, columns=3, a=[7], ids=[[1, n, 0]], maps=[[[8, 6, 8]]], **t)
    line = r.choices([8, 6, M], k=n + 1)
    for size in (n, n + 1):
        yield 'large: columns', dict(W=2, rows=1, columns=size, a=[r.randint(1, 10**9)],
                                     ids=[r.choices([0, 1, 2], k=size)], maps=[[line[:size]]], **t)
        yield 'large: rows', dict(W=1, rows=size, columns=1, a=r.choices([1, 999, 10**10], k=size),
                                  ids=[[1]] * size, maps=[[[c] for c in line[:size]]], **t)
    # Many more pixels than allowed. Lists of that size do not fit, so it has a second fault.
    yield 'large: pixels', dict(W=1, rows=n, columns=n, a=[1], ids=[[1]], maps=[[[8]]], **t)
    most = [([(10, areas.WHOLE)] * 20, areas.WHOLE), ([(10, areas.WHOLE)] * 20, areas.every({0: [8]}))]
    n = 100_000
    yield 'large: area', dict(W=1, rows=1, columns=n, a=[10**11], ids=[[1] * n],
                              maps=[[r.choices([8, 6], k=n)]], fill=[M], figures=most)
    # 1 cm2 more than allowed, in pixels of no watershed.
    yield 'large: area', dict(W=1, rows=n + 1, columns=1, a=[10**11] * (n - 1) + [1, 10**11],
                              ids=[[1]] + [[0]] * n, maps=[[[8]] * (n + 1)], **t)
    for more in (0, 1):
        yield half_case(r, 10**16 - r.randrange(1, 10**6), r.randrange(999_999), more)


# ---- counting -----------------------------------------------------------------------------

def shape(c, answer, reached):
    """The limits and shapes that a valid case has."""
    seen = set()

    def note(ok, name):
        if ok:
            seen.add(name)
    for name in ('W', 'rows', 'columns'):
        note(c[name] == 1_000_000, f'limit: {name} = 1000000')
    note(1 in c['a'], 'limit: pixel of 1 cm2')
    note(10**11 in c['a'], 'limit: pixel of 10^11 cm2')
    note(c['columns'] * sum(c['a']) == 10**16, 'limit: grid of 10^16 cm2')
    note(any(c['W'] in row for row in c['ids']), 'limit: id = W')
    note(len(c['maps']) == 20, 'limit: 20 maps')
    note(len(c['maps']) == 1, 'limit: 1 map')
    classes = [set().union(*one) for one in c['maps']]
    for v in (LOWEST, HIGHEST):
        note(any(v in s for s in classes), f'limit: class {v}')
        note(v in c['fill'], f'limit: fill {v}')
    figures = c['figures']
    note(len(figures) == 200, 'limit: 200 figures')
    note(len(figures) == 1, 'limit: 1 figure')
    note(any(f in figures[:i] for i, f in enumerate(figures)), 'shape: the same figure twice')
    for terms, below in figures:
        note(len(terms) == 20, 'limit: 20 terms')
        note(any(w == 10 for w, _ in terms), 'limit: weight 10')
        for _, tests in [s for _, s in terms] + ([below] if below else []):
            numbers = [j for j, _ in tests]
            note(len(tests) == 20, 'limit: 20 tests')
            note(len(set(numbers)) < len(numbers), 'shape: the same map twice in a selection')
            note(any(t in tests[:i] for i, t in enumerate(tests)),
                 'shape: the same test twice in a selection')
            for j, ranges in tests:
                note(len(ranges) == 64, 'limit: 64 ranges')
                note((LOWEST, HIGHEST) in ranges, 'limit: range -32768 to 32767')
                order = sorted(ranges)
                note(any(q[0] <= p[1] for p, q in zip(order, order[1:])),
                     'shape: ranges that overlap')
                for lo, hi in ranges:
                    for v, name in ((lo, 'at lo'), (hi, 'at hi'), (lo - 1, 'just below lo'),
                                    (hi + 1, 'just above hi')):
                        note(v in classes[j], 'shape: class ' + name)
    for _, _, results in answer:
        note(any(x[0] == 2 * 10**18 for x in results), 'limit: area 2 x 10^18')
        note(any(x[3] == 200_000_000 for x in results), 'limit: share 200000000')
    reached.update(seen)


def answer_of(c):
    try:
        results = areas.class_areas(**c)
    except areas.Refused as e:
        return 'refused', str(e)
    return [(w, whole, figures) for w, (whole, figures) in enumerate(results, 1)
            if whole != M], None


def main():
    seed = int(sys.argv[1])
    count = int(sys.argv[2]) if len(sys.argv) > 2 else 10_000
    out = open(sys.argv[3], 'w') if len(sys.argv) > 3 else None
    r = random.Random(seed)
    reached, kinds, wrong = Counter(), Counter(), []
    areas.mark = lambda branch: reached.update((branch,))

    def run(kind, c, expected=None):
        answer, why = answer_of(c)
        kinds[' '.join(kind.split()[:2])] += 1
        if why is None:
            shape(c, answer, reached)
        if expected and why != expected:
            wrong.append(f'{kind} gave {why}')
        in_file = expected != 'word' and not any(
            type(v) in (float, bool) for v in [c['W']] + [v for m in c['maps'] for row in m for v in row])
        if out and in_file:
            out.write(json.dumps({'kind': kind, **c, 'answer': answer}, separators=(',', ':')) + '\n')

    for _ in range(count):
        kind, c = small_case(r)
        run(kind, c)
    for _ in range(max(1, count // 1000)):
        for why, change in faults(r):
            c = copy.deepcopy(free_case(r)[1])
            change(c)
            run('refused: ' + why, c, why)
        for kind, c in limits(r):
            run(kind, c)
    for kind, c in large(r):
        run(kind, c)
    if out:
        out.close()

    for kind, n in sorted(kinds.items()):
        print(f'{n:9} cases, {kind}')
    print()
    for b in EXPECTED + sorted(set(reached) - set(EXPECTED)):
        print(f'{reached[b]:9} {b}' + ('' if b in EXPECTED else '   NOT EXPECTED'))
    missed = [b for b in EXPECTED if not reached[b]]
    print('not reached:', '; '.join(missed) if missed else 'nothing')
    print('refused for another reason than meant:', '; '.join(wrong) if wrong else 'none')


if __name__ == '__main__':
    main()
