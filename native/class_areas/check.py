#!/usr/bin/env python3
"""Random tables, entries and grids against the rule written again in plain Python. A test, not a proof.

    check.py [CASES] [SEED]     needs build.sh to have run
"""
import pathlib, random, struct, subprocess, sys, tempfile
from concurrent.futures import ThreadPoolExecutor
from fractions import Fraction
from math import floor

RUN = str(pathlib.Path(__file__).resolve().parents[1] / 'build/class_areas_proof/run')
M = -1_000_000

def status(sel, px):
    word, tests = sel
    out = [None if px[m] == M else any(a <= px[m] <= b for a, b in ranges) for m, ranges in tests]
    if word == 1: return False if False in out else None if None in out else True
    return True if True in out else None if None in out else False

def rule(fill, figures, sheds, grounds, ids, maps):
    lines = []
    for k in range(1, sheds + 1):
        px = [(a, [f if m[r][c] == M else m[r][c] for m, f in zip(maps, fill)])
              for r, a in enumerate(grounds) for c in range(len(ids[r])) if ids[r][c] == k]
        line = [k, sum(a for a, _ in px) if px else M]
        for terms, below in figures:
            if not px: line += [M] * 4; continue
            area = opened = under = part = 0
            for a, p in px:
                got = [status(s, p) for _, s in terms]; b = status(below, p) if below else False
                add = sum(w * a for (w, _), g in zip(terms, got) if g)
                area += add; opened += a if None in got or b is None else 0
                if b: under += a; part += add
            line += [area, opened, under if below else M, floor(Fraction(1_000_000 * part, under) + Fraction(1, 2)) if below and under else M]
        lines.append(line)
    return lines

def all_(*t): return (1, list(t))
def one(*v): return [(x, x) for x in v]
def entry(rnd):
    """The numbers of an entry, its fills and its figures."""
    kind = rnd.choice([31, 117, 118, 201, 208, 211, 214, 241, 337, 338]); every = (1, [])
    fig = lambda s, b=None: ([(1, s)], b)
    if kind == 31: return [31], [0], [fig(all_((0, one(k))), every) for k in range(1, 12)]
    if kind in (117, 118):
        n = rnd.randint(1, 5); ever = (2, [(j, [(8, 11)]) for j in range(n)]); figs = [fig(ever)]
        if kind == 117: return [117, 2016 + n], [M] * n, figs
        ys = [rnd.randrange(n) for _ in range(rnd.randint(0, 3))]
        for y in ys: figs += [fig(all_((y, one(*c)))) for c in ([8], [9], [10], [11], [8, 9])]
        figs += [([(1, all_((y, one(8, 9)))), (2, all_((y, one(10)))), (3, all_((y, one(11))))], ever) for y in ys]
        return [118, 2016 + n, len(ys)] + [2017 + y for y in ys], [M] * n, figs
    if kind == 201:
        e = [(0, one(0)), (1, [(1, 32767)]), (2, [(-32768, 32767)])]
        return [201], [M, 0, M], [fig((1, e)), fig((1, e + [(2, one(1))]), (1, e))]
    if kind == 208:
        f, t, l, d = (3, one(1)), (2, one(1)), (0, one(6, 7)), (1, one(-1))
        return [208], [M, M, 0, 0], [fig(all_(f), every), fig(all_(l, t)), fig(all_(d, t)), fig(all_(l, t, f), all_(f)), fig(all_(d, t, f), all_(f))]
    if kind == 211:
        tree, gone = (0, one(1)), (1, one(0)); loss = all_(tree, gone)
        parts = [one(7), one(1), one(2), one(3), one(4), [(5, 5), (8, 11)], one(12), one(6), one(0, 13)]
        return [211], [0] * 4, [fig(all_((2, one(12)))), fig(all_((2, one(12)), (0, one(0)))), fig(all_((0, one(1, 2)))), fig(all_(tree)), fig(loss, all_(tree))] + [fig(all_(tree, gone, (3, p)), loss) for p in parts]
    if kind == 214:
        i = rnd.randint(1, 3); codes = [[[0], [1], [2]], [[0], [1], [2], [3]], [[-2], [-1], [0], [1], [2], [3, 4], [5]]][i - 1]
        return [214, i], [-9999], [fig(all_((0, one(*c)))) for c in codes]
    if kind == 241: return [241], [M], [fig(all_((0, [(8, 11)]))), fig(all_((0, one(6, 12, 13))))]
    rs = [tuple(sorted((rnd.randint(-2, 13), rnd.randint(-2, 13)))) for _ in range(rnd.randint(1, 4))]; flat = [len(rs)] + [v for r in rs for v in r]
    if kind == 337: return [337] + flat, [M], [fig(all_((0, rs)), every)]
    n = rnd.randint(1, 5); return [338, n] + flat, [M] * n, [fig((2, [(j, rs) for j in range(n)]))]

def table(rnd):
    k = rnd.randint(1, 4)
    def sel():
        return (rnd.randint(1, 2), [(rnd.randrange(k), [tuple(sorted((rnd.randint(-3, 13), rnd.randint(-3, 13)))) for _ in range(rnd.randint(1, 3))]) for _ in range(rnd.randint(0, 3))])
    fill = [rnd.choice([M, M, 0, 8]) for _ in range(k)]
    figs = [([(rnd.randint(1, 10), sel()) for _ in range(rnd.randint(1, 4))], rnd.choice([None, sel(), sel()])) for _ in range(rnd.randint(1, 5))]
    def spell(s): return [s[0], len(s[1])] + [v for m, rs in s[1] for v in [m, len(rs)] + [x for r in rs for x in r]]
    words = [0, k] + fill + [len(figs)]
    for terms, below in figs: words += [len(terms)] + [v for w, s in terms for v in [w] + spell(s)] + ([1] + spell(below) if below else [0])
    return words, fill, figs

def case(seed):
    rnd = random.Random(seed); words, fill, figs = (entry if seed % 2 else table)(rnd)
    k, h, d, sheds = len(fill), rnd.randint(1, 5), rnd.randint(1, 7), rnd.randint(1, 4)
    big = rnd.random() < .3
    grounds = [rnd.randint(1, 10**11) if big else rnd.randint(1, 9) for _ in range(h)]
    pool = [M] + list(range(-2, 14)) + [0, 1, 1, 0, 6, 7, -1, 12, 8, M]
    ids = [[rnd.randint(0, sheds) for _ in range(d)] for _ in range(h)]
    maps = [[[rnd.choice(pool) for _ in range(d)] for _ in range(h)] for _ in range(k)]
    wanted = rule(fill, figs, sheds, grounds, ids, maps)
    numbers = [v for g in [ids] + maps for r in g for v in r]; head = words + [sheds, h, d, k] + grounds
    fault = rnd.random() < .15
    if fault:
        i = rnd.randrange(4); wanted = 'refused'
        if i == 0: numbers[rnd.randrange(h * d)] = rnd.choice([-1, sheds + 1])
        elif i == 1: numbers[rnd.randrange(h * d, len(numbers))] = rnd.choice([32768, -32769, -999_999])
        elif i == 2: numbers = numbers[:-1]
        else: head[-1] = rnd.choice([0, 10**11 + 1])
    with tempfile.TemporaryDirectory() as t:
        t = pathlib.Path(t); (t / 'h').write_text(' '.join(map(str, head))); binary = seed % 3 == 0
        if binary: (t / 'p').write_bytes(struct.pack(f'<{len(numbers)}i', *numbers))
        else: (t / 'p').write_text(' '.join(map(str, numbers)))
        out = subprocess.run([RUN] + ['-b'] * binary + [str(t / 'h'), str(t / 'p')], capture_output=True, text=True, check=True).stdout
    got = 'refused' if out == 'refused\n' else [[int(v) for v in l.split(' ')] for l in out.splitlines()]
    return None if got == wanted else (seed, head, numbers, wanted, got)

if __name__ == '__main__':
    n = int(sys.argv[1]) if len(sys.argv) > 1 else 4000; first = int(sys.argv[2]) if len(sys.argv) > 2 else 1
    with ThreadPoolExecutor(2) as pool: wrong = [r for r in pool.map(case, range(first, first + n)) if r]
    print(f'{n - len(wrong)} of {n} cases agree')
    if wrong: print(wrong[0]); sys.exit(1)
