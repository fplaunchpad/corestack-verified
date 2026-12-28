"""Changes each number of some questions alone, to many other values, and lists those that never lead to another answer: effects.py PROGRAM
A proof cannot show that an input was forgotten in every statement; this can. A refusal is no other answer. A number that is there is
not changed to a missing one, as that shows also when its size is forgotten. For the numbers in FIXED no other
value makes an accepted question, so these have only to change the line. Each question lists the other numbers that do not show, and why the rule wants that.
The list has to be this one exactly."""
import pathlib, struct, subprocess, sys, tempfile
M = -10 ** 18; T = 10 ** 10; X = M
RAW = 'the choice raw takes AET alone'; ONLY = 'the choice only takes W alone'; W_THERE = 'mixed takes W where it is there'; BAND = 'the year is made of AET'; YEAR = 'the year is made of the corrected year'; DEAD = 'without a PET or a water there is no index'
def months(water, *m): return [v for i in range(12) for v in m[i % len(m)]]
at = lambda i, j: 8 + 3 * i + j  # number j of month i, both from 0
every = lambda j, why, which=range(12): {at(i, j): why for i in which}
usual = [(20000, 40000, 25000 * T), (9000, 40000, 11000 * T), (20001, 40000, 20001 * T)]
BASES = {
 'corrected, skip': ([3, 0, 2019, 10000, *[10000] * 12], {}),
 'corrected, scale': ([3, 2, 2019, 10000, *[10000] * 6, *[M] * 6], {}),
 'corrected, no intensity': ([3, 0, 2019, M, *[10000] * 12], {1: 'no month is there', 2: 'no month is there', **{i: 'no month is there without an intensity' for i in range(4, 16)}}),
 'raw, band': ([4, 0, 0, 0, 5000, 9000, 6 * 10 ** 13, 1, *months(0, *usual)], {6: BAND, 7: BAND, **every(2, RAW)}),
 'only, corrected': ([4, 1, 0, 1, 5000, 9000, 6 * 10 ** 13, 1, *months(1, *usual)], {4: YEAR, **every(0, ONLY)}),
 'mixed, W there': ([4, 2, 0, 1, 5000, 9000, 6 * 10 ** 13, 7, *months(2, *usual)], {4: YEAR, **every(0, W_THERE)}),
 'mixed, no W': ([4, 2, 1, 0, 5000, 9000, 6 * 10 ** 13, 1, *months(2, *[(a, p, M) for a, p, _ in usual])], {6: BAND, 7: BAND}),
 'no PET': ([4, 0, 0, 0, 5000, M, M, 1, *months(0, (20000, M, 5))], {1: DEAD, 2: DEAD, 3: DEAD, 4: DEAD, 6: BAND, 7: BAND, **every(0, DEAD), **every(2, RAW)}),
 'droughts': ([5, 3, 1, 3, 3000, 1, 4000, 1, 8000, 0, 9000, 0, 2000, 2, 7000, 0, 7000, 0, M, M, 7000, 0, 7000, 0, 7000, 0, 7000, 0], {**{i: 'a year without a dry month is not in the intensity' for i in (20, 22, 24, 26)}, 5: 'the other dry month is enough', 7: 'the other dry month is enough', **{i: 'the year has a dry month already' for i in (9, 11, 15, 17)}, 18: 'missing together with its class', 19: 'missing together with its index'}),
 'types, mode': ([6, 3, 0, 2, 3000, 1, 4000, 1, 8000, 0, 9000, 0, 2000, 2, 7000, 2, 7000, 0, 100, 0], {1: 'every year has four months', 2: 'the most frequent class is the worst here', **{i: 'one month more in another class leaves the type' for i in (9, 11, 17, 19)}}),
 'types, worst': ([6, 1, 1, 2, 3000, 1, 4000, 0, 8000, 0, 9000, 0, 2000, 2, 7000, 0, 7000, 0, 100, 0], {1: 'every year has four months', **{i: 'the year has a severe month already' for i in (15, 17, 19)}}),
}
FIXED = {3: (0,), 4: (0,), 5: (0, 3), 6: (0, 3)}
OTHERS = [0, 1, 2, 3, 4, -1, 5, 1900, 2018, 2020, 100, 2500, 5000, 9999, 10000, 20000, 30000, 50000, 10 ** 6, 10 ** 14, 30000 * T, 50000 * T, 10 ** 17]
def changed(base):
    for i, v in enumerate(base):
        for w in dict.fromkeys([v + 1, v - 1, *OTHERS]):
            if w != v: yield i, base[:i] + [w] + base[i + 1:]
def check(run):
    with tempfile.TemporaryDirectory(prefix='farm-water-') as t:
        a, b = pathlib.Path(t) / 'in', pathlib.Path(t) / 'out'; bad = numbers = 0
        for name, (base, quiet) in BASES.items():
            every = [(-1, base), *changed(base)]; a.write_text(''.join(' '.join(map(str, l)) + '\n' for _, l in every)); subprocess.run([run, a, b], check=True, capture_output=True)
            first, *rest = b.read_text().split('\n')[:-1]; numbers += len(base)
            if first.split()[0] != '0' or len(rest) != len(every) - 1: sys.exit(f'{name}: {first}')
            moved = {i for (i, _), r in zip(every[1:], rest) if r != first}; other = {i for (i, _), r in zip(every[1:], rest) if r != first and r.split()[0] == '0'}
            got = {i for i in range(len(base)) if i not in (moved if i in FIXED[base[0]] else other)}
            if got != set(quiet): bad += 1; print(f'{name}: no effect on the answer, and not listed: {sorted(got - set(quiet))}; listed, and with an effect: {sorted(set(quiet) - got)}')
        # Maps: 3 maps of 2 bands and 3 pixels. A value behind the map that settles its pixel has no effect, and one that is there in front of it has.
        head = [1, 0, 3, 2, 3, 2, 3, 2, 3, 2, 3]
        values = [5, -1, M, 6, 7, M] + [8, 9, M, M, M, M] + [1, 2, 3, 4, M, M]
        for by, still in ((0, {6: 'hidden', 9: 'hidden', 10: 'hidden', 12: 'hidden', 13: 'hidden', 15: 'hidden', 16: 'hidden'}), (1, {6: 'hidden', 7: 'hidden', 9: 'hidden', 10: 'hidden', 12: 'hidden', 13: 'hidden', 15: 'hidden', 16: 'hidden'})):
            def answer(l): a.write_bytes(struct.pack(f'<{len(l)}q', *l)); r = subprocess.run([run, 'maps', a, b], capture_output=True); return r.returncode, r.stdout if r.returncode else b.read_bytes()
            base = [1, by, *head[2:], *values]; first = answer(base); numbers += len(base)
            got = {j for j in range(18) if all(answer(base[:11 + j] + [w] + base[12 + j:]) == first for w in (0, 1, 77, M, -5) if w != values[j])}
            moved = {j for j in range(11) if any(answer(base[:j] + [w] + base[j + 1:]) != first for w in ((1 - base[j],) if j < 2 else (0, 1, 2, 3, 4)) if w != base[j])}
            if got != set(still) or moved != {*range(11)}: bad += 1; print(f'maps, by {by}: no effect {sorted(got)}, listed {sorted(still)}; the first numbers that do not show: {sorted({*range(11)} - moved)}')
    print(f'effects: {numbers} numbers of {len(BASES) + 2} questions changed alone, {bad} questions not as listed'); return bad
if __name__ == '__main__': sys.exit(check(sys.argv[1]) > 0)
