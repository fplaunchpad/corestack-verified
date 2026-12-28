"""Made-up inputs for all parts of years.py.

    made_up.py SEED [COUNT] [FILE]

Prints how often each branch and each refusal was reached. FILE gets one case on each line as
JSON: the part, its inputs and arguments, and `answer`, which is "refused" if there is none.
`may` is the list of pairs [A, B] for which B may be corrected to A."""
import json
import random
import sys
from collections import Counter
import years

EXPECTED = """
C 1 pairs: 0, same=0|C 1 pairs: 1, same=0|C 1 pairs: 0, same=1|C 1 pairs: 1, same=1
C 1 pairs: 2, same=1|C 2 run of 3|C 2 run of 4
C 3 separate single years: 1|C 3 separate single years: 2
C 4 the earlier kind wins|C 4 the later kind wins|C 4 tie, later=0|C 4 tie, later=1
C 5 single year before the run|C 5 single year after the run
C again: rounds that change something: 0|C again: rounds that change something: 1
C again: rounds that change something: 2
C later year corrected|C later year not allowed|C later year kept, single only in the raw kinds
C crop class taken|C crop class unknown|C water in year 1
C water, first years, year before is water|C water, first years, year before is not water
C water, later years, year before is water
A no data in built|A nothing above 0|A first above 0 is 1|A first above 0 is 2
A first above 0 is 3|A first above 0 is 4|A first above 0 is 5|A first above 0 is 6
A first above 0 is 7|A crop class taken|A shrubs|A crop class missing
A old, most frequent: 1 of 3|A old, most frequent: 2 of 3|A old, most frequent: 3 of 3
A old, 5, crop class taken|A old, 5, crop class missing
B gap in year 2|B gap inside|B gap in year 1|B gap in the last year|B gaps stay
B no odd year|B one odd year|B several odd years|B too many odd years
B third year left, pass 1|B third year left, pass 2|B third year left, pass 3
B odd year in pass 1|B odd year in pass 2|B odd year in pass 3
B year becomes 6|B year becomes 7|B year becomes 12|B year becomes a crop
B odd year in water, wet=0|B odd year in water, wet=2
B crop year in a town, town=0|B crop year in a town, town=1
B tree year in a town becomes 1|B tree year in a town stays
B crop class taken|B crop class missing
B first year becomes 6|B first year, crop class taken|B first year, crop class missing
refused: lengths differ|refused: too few years|refused: too many years
refused: class out of range|refused: crop class out of range
refused: pair of kinds out of range|refused: argument out of range
refused: built out of range|refused: water out of range|refused: bare out of range
refused: plant out of range|refused: crop out of range|refused: usual out of range
refused: not three classes
""".replace('\n', '|').strip('|').split('|')

ODD_NUMBERS = [5, 14, 255, 264, -1, -2, 3.26, 8.5, 100]


def history(r, n, classes):
    """n years of few kinds: at random, in blocks, or in turns, some with gaps."""
    some = [c for c in classes if c]
    few = r.sample(some, min(len(some), r.choice([1, 2, 2, 2, 3, 3, 4])))
    how = r.choice(['random', 'blocks', 'turns'])
    y = [r.choice(few)]
    while len(y) < n:
        if how == 'random':
            y.append(r.choice(few))
        elif how == 'blocks':
            y.append(y[-1] if r.random() < 0.75 else r.choice(few))
        else:
            y.append(few[len(y) % min(2, len(few))] if r.random() < 0.85 else r.choice(few))
    for t in range(n):                                  # another class of the same kind
        same = [c for c in classes if years.kind(c) == years.kind(y[t])]
        if r.random() < 0.3:
            y[t] = r.choice(same)
    if r.random() < 0.25:
        for _ in range(r.choice([1, 1, 2, 3])):
            y[r.randrange(n)] = 0
    return y


def crops(r, n):
    share = r.choice([0, 0, 0.3, 1])
    return [0 if r.random() < share else r.choice(years.CROPS) for _ in range(n)]


def spoil_years(r, y, crop, fewest):
    what = r.choice(['class', 'class', 'crop', 'length', 'short', 'long'])
    if what == 'class':
        y[r.randrange(len(y))] = r.choice(ODD_NUMBERS)
    elif what == 'crop':
        crop[r.randrange(len(crop))] = r.choice([1, 5, 7, 12, -1, 8.5])
    elif what == 'length':
        r.choice([y, crop]).pop()
    else:
        n = r.randrange(fewest) if what == 'short' else 41
        y[:], crop[:] = history(r, max(n, 1), (1, 6, 8))[:n], crops(r, n)


def allowed(r):
    pairs = [(a, b) for a in years.KINDS for b in years.KINDS if a != b]
    how = r.random()
    if how < 0.7:
        return sorted(years.MAY)
    if how < 0.8:
        return pairs
    return [p for p in pairs if r.random() < r.choice([0.5, 0.8])]


def case_C(r):
    n = r.choice([6, 6, 6, 7, 7, 8, 9, 10, r.randint(6, 40), 40])
    c = dict(y=history(r, n, years.CLASSES_4), crop=crops(r, n), may=allowed(r),
             later=r.randint(0, 1), same=r.randint(0, 1), again=r.randint(0, 1))
    if r.random() < 0.04:
        spoil_years(r, c['y'], c['crop'], 6)
    if r.random() < 0.01:
        c[r.choice(['later', 'same', 'again'])] = r.choice([-1, 2])
    if r.random() < 0.01:
        c['may'] = c['may'] + [r.choice([(0, 6), (6, 0), (6, 6), (3, 6), (6, 9), (5, 1)])]
    return c


def case_B(r):
    n = r.choice([3, 4, 5, 6, 6, 7, 7, 8, 9, 10, r.randint(3, 40), 40])
    c = dict(y=history(r, n, years.CLASSES_3), crop=crops(r, n), third=r.randint(0, 1),
             wet=r.randint(0, 2), town=r.randint(0, 1))
    if r.random() < 0.04:
        spoil_years(r, c['y'], c['crop'], 3)
    if c['y'] and r.random() < 0.01:
        c['y'][r.randrange(len(c['y']))] = 13
    if r.random() < 0.01:
        c[r.choice(['third', 'wet', 'town'])] = r.choice([-1, 3])
    return c


def case_A(r):
    c = dict(built=r.choice([0, 0, 0, 0, 1, -1]), water=r.choice([0, 0, 0, 0, 2, 3, 4, -1]),
             bare=r.choice([0, 0, 0, 7, -1]), plant=r.choice([0, 5, 5, 5, 6, -1]),
             crop=r.choice([8, 8, 9, 10, 11, -1]), usual=r.choice([5, 5, *range(-1, 9)]))
    if r.random() < 0.06:
        c[r.choice(list(c))] = r.choice([9, 12, -2, 0.5])
    return c


def case_old(r):
    few = r.sample(years.CLASSES_3 + (5, 5, 5), 3)
    c = dict(three=[r.choice(few) for _ in range(3)], crop=r.choice([-1, *years.CROPS]))
    if r.random() < 0.06:
        what = r.choice(['class', 'crop', 'length'])
        if what == 'class':
            c['three'][r.randrange(3)] = r.choice([13, 14, -1, 8.5])
        elif what == 'crop':
            c['crop'] = r.choice([0, 5, 12])
        else:
            c['three'].pop()
    return c


PARTS = {'C': (case_C, years.version_4), 'B': (case_B, years.version_3),
         'A': (case_A, years.merge), 'A before 2017': (case_A, years.merge_before_2017),
         'A old': (case_old, years.merge_before_2017_old)}


def answer(part, c):
    if part == 'C':
        c = {**c, 'may': frozenset(map(tuple, c['may']))}
    try:
        return PARTS[part][1](**c)
    except years.Refused:
        return 'refused'


def main():
    seed = int(sys.argv[1])
    count = int(sys.argv[2]) if len(sys.argv) > 2 else 200_000
    out = open(sys.argv[3], 'w') if len(sys.argv) > 3 else None
    r = random.Random(seed)
    reached, parts, refused = Counter(), Counter(), Counter()

    def mark(branch):
        reached[branch] += 1

    years.mark = mark
    for _ in range(count):
        part = r.choices(list(PARTS), [10, 10, 2, 1, 1])[0]
        c = PARTS[part][0](r)
        a = answer(part, c)
        parts[part] += 1
        refused[part] += a == 'refused'
        if out:
            out.write(json.dumps({'part': part, **c, 'answer': a}) + '\n')
    if out:
        out.close()
    for part in PARTS:
        print(f'{parts[part]:8} part {part}, {refused[part]} refused')
    for b in EXPECTED + sorted(set(reached) - set(EXPECTED)):
        print(f'{reached[b]:8} {b}' + ('' if b in EXPECTED else '   NOT EXPECTED'))
    missed = [b for b in EXPECTED if not reached[b]]
    print('not reached:', '; '.join(missed) if missed else 'nothing')


if __name__ == '__main__':
    main()
