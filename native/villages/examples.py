"""The 18 examples of the rule through the built runner, as text and by the names of the lines; what is
a number and what is an input; and tables of every small length, for a run that stops or does not end.
These are tests. usage: examples.py [RUNNER]. Needs `build.sh` first."""
import itertools, pathlib, subprocess, sys
runner = sys.argv[1] if len(sys.argv) > 1 else str(pathlib.Path(__file__).resolve().parent.parent/'build/villages/villages')
ARGS = dict(slack=0, parts=0, carry=0, first=2020, last=2022, unknown=0, shared=1, have=1, least=100, unit=1, noarea=0, keep=0)
TABLES = 'watersheds villages rows overlaps works work_villages bodies body_watersheds body_villages points near'.split()
bad = done = 0; seen = {}

def text(**k):
    args = {**ARGS, **{n: v for n, v in k.items() if n in ARGS}}; out = [' '.join(map(str, args.values()))]
    for t in TABLES:
        lines = k.get(t, [10] if t == 'watersheds' else [])
        out.append(str(len(lines))); out += [' '.join(map(str, l)) if isinstance(l, tuple) else str(l) for l in lines]
    return '\n'.join(out) + '\n'

def run(s):
    try: p = subprocess.run([runner], input=s, capture_output=True, text=True, timeout=5)
    except subprocess.TimeoutExpired: return 'no end', ''
    return p.returncode, p.stdout

def same(name, got, want):
    global bad, done
    done += 1
    if got != want: bad += 1; print(f'WRONG {name}: {got}, and not {want}')

def status(name, want, **k): same(name, run(text(**k)), (0, f'{want}\n'))

def check(name, k, **want):
    """Compares the lines that are named in [want]."""
    code, out = run(text(**k)); lines = out.split('\n')
    same(name + ', status and lines', (code, lines[0], len(lines), lines[-1]), (0, '0', 37, ''))
    got = {l.split(' ')[0]: l.split(' ')[1:] for l in lines[1:-1]}
    for n, v in want.items(): same(f'{name}, {n}', got.get(n), [str(x) for x in v])
    seen.setdefault(name, {}).update(want)

def village(name, rows, want0, want1=None):
    for parts, want in enumerate([want0, want1 or want0]):
        names = 'people literate sc st literate_share sc_share st_share both_share'.split()
        check(f'{name}, parts {parts}', dict(parts=parts, villages=[10], rows=[(1, *r) for r in rows]), **{'village_' + n: [v] for n, v in zip(names, want)})

def main():
    M = -1
    village('1 twice', [(1000, 600, 200, 100)]*2, [1000, 600, 200, 100, 6000, 2000, 1000, 3000], [2000, 1200, 400, 200, 6000, 2000, 1000, 3000])
    village('1 three', [(900, 700, 90, 0), (500, 390, 60, 0), (400, 310, 30, 0)], [900, 700, 90, 0, 7777, 1000, 0, 1000], [1800, 1400, 180, 0, 7777, 1000, 0, 1000])
    village('1 nobody', [(0, 0, 0, 0)], [0]*4 + [M]*4); village('1 no row', [], [M]*8); village('1 unknown', [(M, M, M, M)], [M]*8)
    village('1 no SC', [(400, 300, M, 20)], [400, 300, M, 20, 7500, M, 500, M])
    village('2 of three', [(3, 0, 1, 1)], [3, 0, 1, 1, 0, 3333, 3333, 6666]); village('2 of seven', [(7, 0, 1, 1)], [7, 0, 1, 1, 0, 1428, 1428, 2857])
    double = dict(watersheds=[1000, 500, 300], villages=[800, 600, 600, 200], overlaps=[(1, 1, 600), (1, 2, 250), (1, 3, 250), (2, 1, 200), (2, 2, 350), (2, 3, 350)],
                  rows=[(1, 1000, 600, 200, 100), (2, 300, 150, 100, 0), (3, 300, 90, 0, 0), (4, 50, 5, 5, 5)])
    check('3', double, overlap_share=[6000, 2500, 2500, 4000, 7000, 7000], main_village=[1, 2, 0], home=[1, 2, 2, 0], open=[0, 0, 300], double=[100, 400, 0])
    names = ['watershed_' + n for n in 'people literate sc st literate_share sc_share st_share'.split()]
    def people(name, carry, a, b, rest): check(name, {**double, 'carry': carry}, rest=rest, **{n: [x, y, M] for n, x, y in zip(names, a, b)})
    people('4', 0, [100_000, 55_000, 19_166, 7_500, 5500, 1916, 750], [60_000, 29_000, 10_833, 2_500, 4833, 1805, 416], [0, 0, 0, 5000])
    people('5', 1, *[[160_000, 84_000, 30_000, 10_000, 5250, 1875, 625]]*2, [M]*4)
    people('6', 2, [100_000, 60_000, 20_000, 10_000, 6000, 2000, 1000], [60_000, 24_000, 10_000, 0, 4000, 1666, 0], [0, 0, 0, 5000])
    check('7', dict(watersheds=[10]*3, villages=[3], rows=[(1, 1, 0, 0, 0)], overlaps=[(1, 1, 1), (2, 1, 1), (3, 1, 1)]), watershed_people=[33]*3, rest=[1])
    slack = dict(watersheds=[10]*2, villages=[9], rows=[(1, 10, 0, 0, 0)], overlaps=[(1, 1, 5), (2, 1, 5)])
    status('8 without', 5, **slack); check('8 with', {**slack, 'slack': 1}, watershed_people=[500, 500], rest=[0])
    gap = dict(villages=[5, 5], rows=[(1, 10, 5, 1, 0), (2, M, M, M, M)], overlaps=[(1, 1, 5), (1, 2, 5)])
    check('9', gap, watershed_people=[1000], watershed_literate=[500], watershed_sc=[100], watershed_st=[0], gaps=[1])
    check('9 second', {**gap, 'overlaps': [(1, 2, 5)]}, watershed_people=[M], watershed_literate=[M], watershed_sc=[M], watershed_st=[M], gaps=[1])
    works = dict(watersheds=[10]*2, villages=[10]*2, works=[(1, 2020, 2), (1, 2020, 0), (1, 2022, 1), (1, 2023, 1), (1, M, 1), (0, 2021, 3), (2, 2021, 0), (0, 2021, 4)],
                 work_villages=[(1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (7, 2), (8, 1), (8, 2)])
    one = [1, 0, 1, 0, 0, 0, 0, 0,  0, 0, 0, 0, 1, 0, 0, 0,  0, 1, 0, 0, 0, 0, 0, 0]; two = [0]*8 + [1, 0, 0, 0, 1, 0, 0, 0] + [0]*8
    check('10', works, village_numbers=[1, 1, 0, 1, 5], watershed_numbers=[1, 1, 0, 2, 4], village_works=one + two, village_total=[4, 2],
          village_category_shares=[2500, 2500, 2500, 0, 2500, 0, 0, 0] + [5000, 0, 0, 0, 5000, 0, 0, 0],
          watershed_works=[1, 0, 1, 0, 0, 0, 0, 0] + [0]*8 + [0, 1] + [0]*6 + [0]*8 + [1] + [0]*7 + [0]*8, watershed_total=[3, 1],
          watershed_category_shares=[3333, 3333, 3333, 0, 0, 0, 0, 0] + [10_000] + [0]*7)
    check('10 unknown 2', {**works, 'unknown': 2}, village_numbers=[1, 1, 2, 1, 3], village_total=[3, 1])
    check('10 shared 0', {**works, 'shared': 0}, village_numbers=[1, 1, 0, 1, 5], village_total=[4, 1])
    check('10 both', {**works, 'shared': 0, 'unknown': 2}, village_numbers=[1, 1, 2, 1, 3], village_total=[3, 0])
    for n, least, low in [(99, 100, 1), (100, 100, 0), (0, 100, 1), (0, 0, 0)]: check(f'11 {n} of {least}', dict(least=least, works=[(1, 2021, 3)]*n), low=[low], watershed_total=[n])
    check('12 no layer', dict(have=0, villages=[10]), watershed_works=[M]*24, village_works=[M]*24, watershed_total=[M], village_total=[M], low=[M],
          watershed_category_shares=[M]*8, village_category_shares=[M]*8, watershed_numbers=[M]*5, village_numbers=[M]*5)
    check('12 no work', dict(villages=[10]), watershed_works=[0]*24, watershed_total=[0], low=[1], watershed_category_shares=[M]*8, watershed_numbers=[0]*5)
    near = [(1, 1), (1, 2)]; water = dict(bodies=[2_000, 30_000], near=near)
    check('13 noarea 0', {**water, 'points': [(M, M, M)]}, point_body=[1]); check('13 noarea 1', {**water, 'points': [(M, M, M)], 'noarea': 1}, point_body=[0])
    check('14 unit 1', {**water, 'points': [(M, 60, 2_000)]}, point_body=[1]); check('14 unit 1,000', {**water, 'points': [(M, 60, 2_000)], 'unit': 1000}, point_body=[2])
    check('15', dict(bodies=[10_000]*2, near=near, points=[(20_000, M, M)]), point_body=[1], body_point=[1, 0])
    last = dict(noarea=1, bodies=[10_000, 14_000], points=[(8_000, M, M), (10_500, M, M), (M, M, M)], near=[(1, 1), (1, 2), (2, 1), (3, 1)])
    check('16 keep 0', last, point_body=[1, 1, 1], body_point=[2, 0]); check('16 keep 1', {**last, 'keep': 1}, point_body=[1, 1, 1], body_point=[1, 0])
    k = dict(watersheds=[1000]*2, villages=[1000])
    status('17 twice', 5, **k, overlaps=[(1, 1, 600), (1, 1, 20)]); status('17 order', 5, **k, overlaps=[(2, 1, 5), (1, 1, 5)])
    status('17 literate', 4, **k, rows=[(1, 100, 101, 0, 0)]); status('17 SC and ST', 4, **k, rows=[(1, 100, 0, 60, 50)])
    check('18', {}, main_village=[0], open=[10], double=[0], watershed_people=[M], gaps=[0], watershed_total=[0], village_people=[], body_point=[], point_body=[])
    check('a body in two and one', dict(villages=[10]*3, watersheds=[10]*3, bodies=[7], body_watersheds=[(1, 2), (1, 3)], body_villages=[(1, 1)]), body_watersheds=[2], body_villages=[1], body_point=[0])

    # each two names of lines with numbers for the same things are told apart by some example
    groups = [['main_village', 'open', 'double', 'gaps', 'low', 'watershed_total'] + names,
              ['home', 'rest', 'village_both_share', 'village_total'] + ['village_' + n[10:] for n in names],
              ['watershed_works', 'village_works'], ['watershed_category_shares', 'village_category_shares'], ['watershed_numbers', 'village_numbers'],
              ['body_watersheds', 'body_villages', 'body_point']]
    for a, b in (p for g in groups for p in itertools.combinations(g, 2)):
        # a swap of the two names shows when a check of one of them does not fit the other
        def shows(x, y): return any(x in w and run_line(e, y) != [str(v) for v in w[x]] for e, w in seen.items())
        same(f'{a} and {b} are told apart', shows(a, b) or shows(b, a), True)

    # numbers and inputs
    good = text(villages=[10]); same('spaces', run('\t ' + good.replace('\n', '  \r\n')), run(good)); same('zeros before', run('000' + good), run(good))
    for w in '0x10 0b1 0o7 1_000 1.0 1e3 +5 - -- 5- ٣ 4611686018427387904 -4611686018427387905 99999999999999999999 0u5'.split():
        same(f'{w} is no number', run(good.replace('\n10\n', f'\n{w}\n', 1)), (2, ''))
    same('the largest number', run(good.replace('\n10\n', '\n4611686018427387903\n', 1)), (0, '2\n')); same('the smallest number', run(good.replace('\n10\n', '\n-4611686018427387904\n', 1)), (0, '2\n'))
    same('nothing', run(''), (2, '')); same('one number too many', run(good + '0'), (2, '')); same('one too few', run(good.rstrip()[:-1]), (2, ''))
    same('a length below 0', run(good.rstrip()[:-1] + '-1'), (2, '')); same('a length too large', run(good.rstrip()[:-1] + '4611686018427387903'), (2, ''))
    same('a table too long for the file', run(good.rstrip()[:-1] + '3 1 1 1 2'), (2, '')); same('lengths that wrap', run(good.rstrip()[:-1] + '2305843009213693952'), (2, ''))

    # every small length of every table
    for n in range(41):
        k = dict(watersheds=[10]*max(n, 1), villages=[10]*n, rows=[(min(1, n), 1, 1, 1, 0)]*n, overlaps=[(i + 1, i + 1, 5) for i in range(n)], works=[(1, 2020, 1)]*n,
                 work_villages=[(i + 1, i + 1) for i in range(n)], bodies=[10]*n, body_watersheds=[(i + 1, 1) for i in range(n)], body_villages=[(i + 1, 1) for i in range(n)],
                 points=[(5, M, M)]*n, near=[(i + 1, i + 1) for i in range(n)])
        check(f'all tables with {n} lines', k, body_point=[i + 1 for i in range(n)])
        for t in ('watersheds', 'villages', 'works', 'bodies', 'points'): check(f'{t} with {n} lines', {t: k[t]}, low=[1]*(n if t == 'watersheds' and n else 1))
        check(f'{n} rows', dict(villages=[10], rows=[(1, 1, 1, 1, 0)]*n), home=[0]); check(f'{n} overlaps', dict(watersheds=k['watersheds'], villages=k['villages'], overlaps=k['overlaps']), home=[i + 1 for i in range(n)])
        status(f'refused with {n} watersheds', 1, slack=M, watersheds=k['watersheds'])
    print(f'{done - bad} of {done} right'); sys.exit(bad > 0)

INPUT, lines_of = {}, {}
def run_line(example, name):
    if example not in lines_of: lines_of[example] = {l.split(' ')[0]: l.split(' ')[1:] for l in run(text(**INPUT[example]))[1].split('\n')[1:-1]}
    return lines_of[example].get(name)

plain_check = check
def check(name, k, **want): INPUT[name] = k; plain_check(name, k, **want)

if __name__ == '__main__': main()
