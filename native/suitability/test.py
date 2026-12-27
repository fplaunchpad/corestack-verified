"""Random small cases, compared with the rule in plain Python (rule.py).

python3 suitability/test.py [CASES] [SEED]"""
import copy, pathlib, random, subprocess, sys, tempfile
from rule import *
here = pathlib.Path(__file__).parent.resolve()
RUN = here.parent / 'build/suitability/run'


def near_limit(r, limits):
    return r.choice(limits) + r.choice([-1, 0, 0, 1]) if limits and r.random() < .7 else r.randint(-20_000, 60_000_000)


def random_table(r, far):
    n = r.randint(0, 5)
    limits = sorted(r.sample(range(0, 200), n))
    unit = 10_000 if far else r.choice([1, 500, 10_000])
    tests = [(v * unit, r.random() < .5, r.choice([1, 2, 3, 4, 5, NONE])) for v in limits]
    return tests, r.choice([1, 2, 3, 4, 5])


def random_ranges(r, far):
    unit = 10_000 if far else r.choice([1, 500, 10_000])
    out = []
    for _ in range(r.randint(1, 3)):
        a, b = sorted(r.sample(range(0, 200), 2))
        out.append(r.choice([('in', a * unit, b * unit), ('below', b * unit), ('above', a * unit)]))
    return out


def make(r):
    w, h = r.choice([(r.randint(1, 7), r.randint(1, 6)), (r.randint(1, 20), 1), (1, r.randint(1, 12)), (0, 0)])
    if w == 0: h = 0
    grid = lambda f, k=1: [[f() for _ in range(k * w)] for _ in range(k * h)]
    kind = r.choice(['default', 'default', 'tables', 'own', 'own'])
    case = {}
    if kind == 'own':
        case['ranges'] = [random_ranges(r, k >= 16) for k in range(19)]
        case['wanted'] = [r.sample(list(l), r.randint(1, len(l))) for l in LISTS]
        limits = [[v for x in rs for v in x[1:]] for rs in case['ranges']]
    else:
        case['tables'] = TABLES if kind == 'default' else [random_table(r, k >= 16) for k in range(19)]
        case['lines'] = LINES if kind == 'default' else [
            [(c, r.randint(1, 5)) for c in r.sample(range(0, 15), r.randint(1, 14))] for _ in range(5)]
        limits = [[t[0] for t in ts] for ts, _ in case['tables']]
    gap = r.choice([0, 0, 0, .02, .3])
    case['measured'] = [grid(lambda: NO_VALUE if r.random() < gap else near_limit(r, limits[k])) for k in range(16)]
    case['codes'] = [grid(lambda: NO_CODE if r.random() < gap else r.randint(0, 15)) for _ in range(4)]
    share = r.choice([0, .03, .3, 1])
    yes = lambda: int(r.random() < share)
    case['roads'], case['streams'] = grid(yes), grid(yes)
    few = r.choice([[1, 5, 7, 8], [6, 7, 8, 12], list(range(0, 15)), [NO_CODE, 0, 14, 8, 1]])
    base = grid(lambda: r.choice(few), 3)
    case['years'] = [[[v if r.random() < .7 else r.choice(few) for v in row] for row in base] for _ in range(3)]
    case['inside'] = grid(lambda: int(r.random() < .85))
    case['areas'] = [r.choice([9_000_000, 8_700_000, 1, 100_000_000, r.randint(1, 20_000_000)]) for _ in range(h)]
    case['small_areas'] = [r.choice([1_000_000, 966_000, 1, 100_000_000, r.randint(1, 3_000_000)]) for _ in range(3 * h)]
    whole = r.random() < .5
    case['weights'] = WEIGHTS if whole else {g: [r.randint(0, 100) for _ in range(n)] for g, n in GROUPS.items()}
    if whole and r.random() < .5:
        cuts = sorted(r.randint(0, 100) for _ in range(4))
        case['weights'] = {**WEIGHTS, 'final': [b - a for a, b in zip([0] + cuts, cuts + [100])]}
    c = {k: r.choice(v) for k, v in CHOICES.items()}
    c['scale'] = 'own' if kind == 'own' else r.choice(['five', 'site', 'site'])
    if not whole: c['total'] = 'accept'
    case['choices'] = c
    mean = lambda top: r.choice([NO_VALUE, 0, -1, top, top + 1, r.randint(0, top), r.choice([3_000_000, 20_000_000, 65_000_000, 225_000, 3_375_000]) - r.randint(0, 1)])
    case['sites'] = [(grid(lambda: int(r.random() < .6)), mean(100_000_000), mean(3_600_000)) for _ in range(r.randint(0, 3))]
    return case


def spoil(r, case):
    """One change that the rule may refuse. rule.py says whether it does."""
    case = copy.deepcopy(case)
    def cell(g): return r.choice([row for row in g if len(row)])
    def put(g, *values):
        row = cell(g); row[r.randrange(len(row))] = r.choice(values)
    own = 'ranges' in case
    far = r.randint(16, 18)
    k = r.randint(0, 18)
    changes = [
        lambda: put(case['inside'], 2, -1), lambda: put(case['roads'], 2, -1), lambda: put(case['streams'], 255),
        lambda: put(case['measured'][r.randrange(16)], 10 ** 9, 10 ** 9 + 1, -10 ** 9 - 1, -2_000_000_001),
        lambda: put(case['codes'][r.randrange(4)], 256, -2, 255), lambda: put(case['years'][r.randrange(3)], 256, -2, 255),
        lambda: case['areas'].__setitem__(0, r.choice([0, 10 ** 8 + 1, 10 ** 8])), lambda: case['small_areas'].__setitem__(0, r.choice([0, 10 ** 8 + 1])),
        lambda: case['areas'].pop(), lambda: case['small_areas'].append(1), lambda: cell(case['measured'][3]).pop(),
        lambda: case['years'][1].pop(), lambda: cell(case['roads']).append(0), lambda: case['codes'].pop(), lambda: case['measured'].append(case['measured'][0]),
        lambda: case['weights'][r.choice(list(GROUPS))].__setitem__(0, r.choice([-1, 101, 100, 0])),
        lambda: case['weights'][r.choice(list(GROUPS))].pop(), lambda: case['choices'].update(total='refuse'),
        lambda: case['choices'].update(scale=r.choice(['five', 'site', 'own'])),
        lambda: case['sites'].append(([[2] * len(case['inside'][0]) for _ in case['inside']], 0, 0)),
        lambda: case['sites'].append((case['inside'], 10 ** 9 + 1, 0)), lambda: case['sites'].append((case['inside'][1:], 0, 0))]
    if own:
        changes += [lambda: case['ranges'].__setitem__(k, []), lambda: case['ranges'][k].append(('in', 50_000, 50_000)),
                    lambda: case['ranges'][k].append(('in', 60_000, 50_000)), lambda: case['ranges'][far].append(('below', r.choice([15_000, 100_010_000, 100_000_000, -10_000]))),
                    lambda: case['ranges'][k].append(('above', r.choice([10 ** 9 + 1, 10 ** 8]))), lambda: case['ranges'].pop(),
                    lambda: case['wanted'][r.randrange(5)].append(r.choice([0, 1, 4, 13, 14])), lambda: case['wanted'].__setitem__(0, [])]
    else:
        def tests(k, new): case['tables'][k] = (new, case['tables'][k][1])
        changes += [lambda: tests(k, [(50_000, True, 1), (50_000, False, 2)]), lambda: tests(k, [(60_000, True, 1), (50_000, False, 2)]),
                    lambda: tests(k, [(50_000, True, r.choice([0, 6, -2, 5]))]), lambda: tests(far, [(r.choice([15_000, -10_000, 100_010_000, 100_000_000]), True, 1)]),
                    lambda: case['tables'].__setitem__(k, ([(50_000, True, NONE)], NONE)), lambda: case['tables'].__setitem__(k, ([], NONE)),
                    lambda: case['tables'].pop(), lambda: case['lines'].pop(), lambda: case['lines'].__setitem__(2, []),
                    lambda: case['lines'][r.randrange(5)].append((r.choice([0, 3, 255, 256, -1]), 1)), lambda: case['lines'][r.randrange(5)].append((200, r.choice([0, 6])))]
    r.choice(changes)()
    return case


def main():
    count = int(sys.argv[1]) if len(sys.argv) > 1 else 1500
    r = random.Random(int(sys.argv[2]) if len(sys.argv) > 2 else 20261227)
    seen, refused, wrong = {}, 0, 0
    with tempfile.TemporaryDirectory() as t:
        source, target = f'{t}/in', f'{t}/out'
        for n in range(count):
            case = make(r)
            if case['inside'] and r.random() < .35: case = spoil(r, case)
            want = solve(case)
            open(source, 'wb').write(flat(case).tobytes())
            subprocess.run([str(RUN), source, target], check=True, capture_output=True)
            h = len(case['inside']); w = len(case['inside'][0]) if h else 0
            got = read(target, w, h, len(case['sites']))
            if got != (None if want is None else ([list(map(tuple, row)) for row in want[0]], want[1])):
                wrong += 1
                if wrong < 4: print('case', n, 'differs:', got if got is None or want is None else [(a, b) for p, q in zip(got[0], want[0]) for a, b in zip(p, q) if a != b][:3] or (got[1], want[1]))
            if want is None: refused += 1; continue
            for row in want[0]:
                for f in row: key = (case['choices']['scale'], f[0], f[1]); seen[key] = seen.get(key, 0) + 1
    print(f'{count - wrong} of {count} cases agree, {refused} of them refused')
    print('pixels by scale, state and class:', dict(sorted(seen.items())))
    sys.exit(wrong > 0)


if __name__ == '__main__': main()
