"""Land cover of the years, step by step in the words of
experiments/coverage/land_cover_years/rule.md. Whole numbers only.

merge, merge_before_2017, merge_before_2017_old: part A
version_3: part B
version_4: part C

Inside a function a list of years starts with an unused place, so that y[1] is year 1 as in
the rule. Lists that go in and come out are ordinary lists. `mark` is called with the name of
each branch that is taken; it does nothing unless a caller replaces it."""
from collections import Counter


class Refused(ValueError):
    """The whole input has no result."""


def mark(branch):
    pass


# ---- section 1: classes -------------------------------------------------------------------

WATER, CROPS = (2, 3, 4), (8, 9, 10, 11)
KINDS = (1, 2, 6, 7, 8, 12, 13)
CLASSES_3 = (0, 1) + WATER + (6, 7) + CROPS + (12,)
CLASSES_4 = CLASSES_3 + (13,)


def kind(c):
    return 2 if c in WATER else 8 if c in CROPS else c


# ---- section 2: refusals ------------------------------------------------------------------

def need(ok, why):
    if not ok:
        mark('refused: ' + why)
        raise Refused(why)


def one_of(v, allowed):
    return type(v) is int and v in allowed


def check_years(y, crop, classes, fewest):
    need(len(y) == len(crop), 'lengths differ')
    need(len(y) >= fewest, 'too few years')
    need(len(y) <= 40, 'too many years')
    need(all(one_of(c, classes) for c in y), 'class out of range')
    need(all(one_of(c, (0,) + CROPS) for c in crop), 'crop class out of range')


# ---- section 3: part C, version 4 ---------------------------------------------------------

TABLE = {1: (7, 8, 12, 13), 2: (6,), 6: (1, 2, 7, 8, 12, 13), 7: (1, 6, 8, 12, 13),
         8: (1, 6, 7, 12, 13), 12: (6, 7, 8, 13), 13: (1, 6, 7, 8, 12)}
MAY = frozenset((a, b) for a in TABLE for b in TABLE[a])      # (A, B): B may become A


def runs_of_single_years(k, may):
    """The single years among 2 to 5, neighbours together in one run."""
    runs = []
    for t in (2, 3, 4, 5):
        if k[t - 1] == k[t + 1] and k[t] != k[t - 1] and (k[t - 1], k[t]) in may:
            if runs and runs[-1][-1] == t - 1:
                runs[-1].append(t)
            else:
                runs.append([t])
    return runs


def is_pair(k, t, may, same):
    a, b, c = k[t - 1], k[t], k[t + 1]
    return (k[t + 2] == a and b != a and c != a and (a, b) in may and (a, c) in may
            and (b != c or same == 1)
            and (t - 2 >= 1 and k[t - 2] == a or t + 3 <= 6 and k[t + 3] == a))


def more_frequent_wins(k, run, later):
    """Point 4. The years from the one before the run are A B A B."""
    a, b = k[run[0] - 1], k[run[0]]
    count_a, count_b = k[1:].count(a), k[1:].count(b)
    if count_a == count_b:
        mark(f'C 4 tie, later={later}')
        winner = b if later else a
    else:
        mark('C 4 the earlier kind wins' if count_a > count_b else 'C 4 the later kind wins')
        winner = a if count_a > count_b else b
    return [winner if x in (a, b) else x for x in k]


def one_round(k, may, later, same):
    """Step 2 once, for the six kinds k[1] to k[6]."""
    k = list(k)
    runs = runs_of_single_years(k, may)
    lengths = sorted(len(r) for r in runs)
    if not runs:
        pairs = [t for t in (2, 3, 4) if is_pair(k, t, may, same)]
        mark(f'C 1 pairs: {len(pairs)}, same={same}')
        if pairs:
            t = pairs[0]
            k[t] = k[t + 1] = k[t - 1]
    elif lengths[-1] >= 3:
        mark(f'C 2 run of {lengths[-1]}')
        run = runs[0]
        for t in run + [run[-1] + 1]:
            k[t] = k[run[0] - 1]
    elif lengths[-1] == 1:
        mark(f'C 3 separate single years: {len(runs)}')
        for (t,) in runs:
            k[t] = k[t - 1]
    elif lengths == [2]:
        k = more_frequent_wins(k, runs[0], later)
    else:
        (t,) = min(runs, key=len)
        mark('C 5 single year ' + ('before' if t == 2 else 'after') + ' the run')
        k[t] = k[t - 1]
        runs = runs_of_single_years(k, may)
        if [len(r) for r in runs] == [2]:
            k = more_frequent_wins(k, runs[0], later)
        else:
            mark('C 5 no run of two is left')
    return k


def first_six(k, may, later, same, again):
    result = one_round(k, may, later, same)
    rounds = 1
    while again and result != k:
        k, result = result, one_round(result, may, later, same)
        rounds += 1
    if again:
        mark(f'C again: rounds that change something: {rounds - 1}')
    return result


def version_4(y, crop, may=MAY, later=0, same=0, again=0):
    """The class and the status, 1 final and 0 provisional, of each year."""
    check_years(y, crop, CLASSES_4, 6)
    need(all(one_of(a, KINDS) and one_of(b, KINDS) and a != b for a, b in may),
         'pair of kinds out of range')
    need(all(one_of(v, (0, 1)) for v in (later, same, again)), 'argument out of range')
    n = len(y)
    y, crop = [None] + list(y), [None] + list(crop)
    raw = [None] + [kind(c) for c in y[1:]]                                     # step 1
    k = first_six(raw[:7], may, later, same, again) + raw[7:]                   # step 2
    if n > 6:                                                                   # step 3
        k[6] = raw[6]
        for t in range(6, n):
            a = k[t - 1]
            if raw[t + 1] == a and raw[t] != a:
                mark('C later year ' + ('corrected' if (a, raw[t]) in may else 'not allowed'))
                if (a, raw[t]) in may:
                    k[t] = a
            elif a != raw[t - 1] == raw[t + 1] != raw[t]:
                mark('C later year kept, single only in the raw kinds')
    step_2_ends = 6 if n == 6 else 5
    result = [None]                                                             # step 4
    for t in range(1, n + 1):
        c = y[t]
        if k[t] == 8 and c not in CROPS:
            mark('C crop class ' + ('taken' if crop[t] else 'unknown'))
            c = crop[t] if crop[t] else 8
        elif k[t] == 2 and c not in WATER:
            before = None if t == 1 else y[t - 1] if t <= step_2_ends else result[t - 1]
            mark('C water in year 1' if t == 1 else
                 f"C water, {'first' if t <= step_2_ends else 'later'} years, year before "
                 + ('is water' if before in WATER else 'is not water'))
            c = before if before in WATER else 2
        elif k[t] not in (2, 8):
            c = k[t]
        result.append(c)
    return [(result[t], 1 if t < n else 0) for t in range(1, n + 1)]            # step 5


# ---- section 4: part A, merge -------------------------------------------------------------

def merge(built, water, bare, plant, crop, usual):
    need(one_of(built, (-1, 0, 1)), 'built out of range')
    need(one_of(water, (-1, 0, 2, 3, 4)), 'water out of range')
    need(one_of(bare, (-1, 0, 7)), 'bare out of range')
    need(one_of(plant, (-1, 0, 5, 6)), 'plant out of range')
    need(one_of(crop, (-1,) + CROPS), 'crop out of range')
    need(one_of(usual, range(-1, 9)), 'usual out of range')
    if built == -1:
        mark('A no data in built')
        return 0
    above = [v for v in (built, water, bare, plant) if v > 0]
    if not above:
        mark('A nothing above 0')
        return 0
    c = above[0]
    mark(f'A first above 0 is {c}')
    if c == 5 and crop != -1:
        c = crop
        mark('A crop class taken')
    if c == 8 and usual == 5:
        mark('A shrubs')
        c = 12
    if c == 5:
        mark('A crop class missing')
        c = 0
    return c


def merge_before_2017(built, water, bare, plant, usual, crop):
    """The first five are those of 2017, `crop` is the one of the year itself."""
    return merge(built, water, bare, plant, crop, usual)


def merge_before_2017_old(three, crop):
    """`three` are the corrected classes of 2017, 2018 and 2019. Each may be 5."""
    need(len(three) == 3, 'not three classes')
    need(all(one_of(c, CLASSES_3 + (5,)) for c in three), 'class out of range')
    need(one_of(crop, (-1,) + CROPS), 'crop out of range')
    times = Counter(three)
    most = max(times.values())
    mark(f'A old, most frequent: {most} of 3')
    c = min(c for c in times if times[c] == most)
    if c == 5:
        mark('A old, 5, crop class ' + ('missing' if crop == -1 else 'taken'))
        c = 0 if crop == -1 else crop
    return c


# ---- section 5: part B, version 3 ---------------------------------------------------------

def fill_gaps(y, n):
    for t in range(2, n):
        if y[t] == 0 and y[t - 1] != 0 and y[t + 1] != 0:
            mark('B gap in year 2' if t == 2 else 'B gap inside')
            y[t] = y[3] if t == 2 else y[t - 1]
    if y[1] == 0:
        mark('B gap in year 1')
        y[1] = y[2]
    if y[n] == 0:
        mark('B gap in the last year')
        y[n] = y[n - 1]
    if 0 in y[1:]:
        mark('B gaps stay')


def odd_years_table(wet):
    pairs = {(12, 6), (12, 8), (6, 1), (6, 8), (6, 12), (7, 6), (7, 8), (8, 6), (8, 7),
             (8, 12), (1, 8), (1, 6)}
    return pairs if wet == 1 else pairs | {(2, 6), (2, 8)}


def odd(y, t, table):
    """The pair (A, B) if year t is odd, else None."""
    a, b = kind(y[t - 1]), kind(y[t])
    return (a, b) if kind(y[t + 1]) == a and (a, b) in table else None


def change(y, t, n, pair, crop, wet, town):
    """The third column of the table."""
    def to_crop(s):
        mark('B crop class ' + ('taken' if crop[s] else 'missing'))
        if crop[s]:
            y[s] = crop[s]

    a, b = pair
    if a in (12, 6, 7):
        mark(f'B year becomes {a}')
        y[t] = a
    elif a == 8:
        mark('B year becomes a crop')
        to_crop(t)
    elif a == 2:
        mark(f'B odd year in water, wet={wet}')
        y[t] = 7 if wet == 0 else y[t - 1]
    elif b == 8:
        mark(f'B crop year in a town, town={town}')
        if town:
            y[t] = 1
        else:
            for s in (t - 1, t, t + 1):
                to_crop(s)
    elif t - 2 >= 1 and t + 2 <= n and y[t - 2] == 1 and y[t + 2] == 1:
        mark('B tree year in a town becomes 1')
        y[t] = 1
    else:
        mark('B tree year in a town stays')


def version_3(y, crop, third=0, wet=0, town=0):
    check_years(y, crop, CLASSES_3, 3)
    need(one_of(third, (0, 1)) and one_of(wet, (0, 1, 2)) and one_of(town, (0, 1)),
         'argument out of range')
    n = len(y)
    y, crop = [None] + list(y), [None] + list(crop)
    fill_gaps(y, n)                                                             # step 1
    table = odd_years_table(wet)                                                # step 2
    q = sum(odd(y, t, table) is not None for t in range(2, n))                  # step 3
    if q == 1:
        passes = [(1, n - 1)]
    elif 2 <= q <= n - 4:
        passes = [(2, n - 2), (3, n - 1)]
    else:
        passes = []
    mark('B no odd year' if q == 0 else 'B one odd year' if q == 1 else
         'B several odd years' if passes else 'B too many odd years')
    for number, last in passes:
        for t in range(2, last + 1):
            pair = odd(y, t, table)
            if pair is None:
                continue
            if t == 3 and pair != (1, 6) and (third == 0 or number == 2):
                mark(f'B third year left, pass {number}')
                continue
            mark(f'B odd year in pass {number}')
            change(y, t, n, pair, crop, wet, town)
    if y[1] == 1:                                                               # step 4
        if y[2] == 6 and y[3] == 6:
            mark('B first year becomes 6')
            y[1] = 6
        elif kind(y[2]) == 8 and kind(y[3]) == 8:
            mark('B first year, crop class ' + ('taken' if crop[1] else 'missing'))
            if crop[1]:
                y[1] = crop[1]
    return y[1:]
