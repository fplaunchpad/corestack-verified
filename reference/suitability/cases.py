"""Small made-up maps for the rule: second.py against arrays.py, and every kind of refusal.

usage: cases.py [NUMBER [SEED [FILE]]]      default 1500 7, and no file

1. NUMBER random maps with random arguments and profiles; the two programs have to agree on every number.
2. Scores exactly at each class limit, and the nearest scores that labels can give on both sides.
3. Every limit of every default table: the limit, one below and one above, and every code from 0 to 255, against the
   tables of the rule read again here.
4. Every refusal of section 9, with its reason. All results have to be -1.
5. The largest numbers, distances by trying every pixel, answers for sites by fractions, rounding by decimal numbers.
At the end it checks that every branch was reached. Exits with 1 when something is wrong.

With FILE the maps of 1, 2 and 4 are written with the results of second.py, for another program to read. All is
numbers and words with blanks between. A case is:
  case NUMBER
  arguments MISSING UNLISTED TIE TOTAL SCALE
  profile default|own
  then for `default`  tests NAME COUNT OTHERWISE, then LIMIT EQUAL LABEL for each test, EQUAL 1 for "at most" and 0 for
                      "less than"; label 0 is unlisted
                      codes NAME COUNT, then CODE LABEL for each
                      weights GROUP COUNT, then the weights
       for `own`      ranges NAME COUNT, then A B for each, -2000000000 for an open end
                      wanted NAME COUNT, then the codes
                      percent COUNT, then THEME VALUE for each
  map NAME ROWS COLUMNS, then the numbers row by row. cover1 to cover3 are the years, area and fine_area have one column
  accepted 1|0, then result NAME ROWS COLUMNS and the numbers, for state, class, final, cover and the five themes
  end
"""
import copy
import random
import sys
from collections import Counter
from decimal import ROUND_HALF_UP, Decimal
from fractions import Fraction

import numpy as np

import arrays
import second as s

RESULTS = ("state", "class", "final", "cover") + s.THEMES
seen, bad = Counter(), []


def check(ok, text):
    if not ok:
        bad.append(text)
        if len(bad) < 10:
            print("WRONG:", text)


# ---------------------------------------------------------------- making inputs
def value_near(rng, limits, typical):
    k = rng.random()
    if k < 0.08:
        return s.MISSING
    if k < 0.12:
        return rng.choice((-s.LARGEST, s.LARGEST, 0, -1))
    if k < 0.6 and limits:
        return max(-s.LARGEST, min(s.LARGEST, rng.choice(limits) + rng.choice((-1, 0, 0, 1))))
    return rng.randint(-typical // 10, typical)


def random_map(rng, profile):
    rows, columns = rng.randint(1, 5), rng.randint(1, 6)
    grid = lambda f, r=rows, c=columns: [[f() for _ in range(c)] for _ in range(r)]
    data = {}
    for name in s.MEASURED:
        limits = arrays.limits_of(profile, name)
        data[name] = grid(lambda: value_near(rng, limits, max(map(abs, limits), default=10_000) * 5 // 4 + 10))
    for name in s.SOIL_CODES:
        data[name] = grid(lambda: rng.choice((-1, 14, 200, 255)) if rng.random() < 0.15 else rng.randint(0, 13 if name == "sub_texture" else 8))
    data["inside"] = grid(lambda: int(rng.random() < 0.85))
    share = rng.choice((0, 0.05, 0.3))
    data["road"], data["stream"] = grid(lambda: int(rng.random() < share)), grid(lambda: int(rng.random() < share))
    few = rng.sample(range(-1, 15), 4) + [255]
    data["cover"] = [grid(lambda: rng.choice(few), 3 * rows, 3 * columns) for _ in range(3)]
    if rng.random() < 0.3:
        data["cover"] = [[[5 if v == 1 else v for v in line] for line in y] for y in data["cover"]]
    size = rng.choice((9_000_000, 8_700_000, 1, s.LARGEST_AREA, rng.randint(1, s.LARGEST_AREA)))
    data["area"] = [max(1, size - rng.choice((0, 0, r))) for r in range(rows)]
    data["fine_area"] = [max(1, size // 9 - rng.choice((0, 0, r))) for r in range(3 * rows)]
    return data


def random_table(rng, name):
    metres = name in s.DISTANCES
    n = rng.randint(1, 6)
    limits = sorted(rng.sample(range(0, 300, 10), n)) if metres else sorted(rng.sample(range(-20, 40), n))
    if metres and rng.random() < 0.1:
        limits[-1] = 10_000
    scale = s.UNIT if metres else rng.choice((1, 1_000, 10_000))
    outcomes = [rng.choice((1, 2, 3, 4, 5, None)) for _ in range(n + 1)]
    outcomes[rng.randint(0, n)] = rng.randint(1, 5)
    return [(x * scale, rng.choice(("le", "lt")), o) for x, o in zip(limits, outcomes)], outcomes[n]


def random_profile(rng, kind):
    if kind == "own":
        wanted = {}
        for name in s.CODED:
            line = list(s.CHOICES[name])
            wanted[name] = rng.sample(line, rng.randint(1, len(line)))
        for name in s.MEASURED + s.DISTANCES:
            if name == "aspect":
                wanted[name] = [pair for d in rng.sample(list(s.DIRECTIONS), rng.randint(1, 8)) for pair in s.DIRECTIONS[d]]
                continue
            unit = s.UNIT * 10 if name in s.DISTANCES else rng.choice((1, 5_000, s.UNIT))
            line = []
            for _ in range(rng.randint(1, 3)):
                a = rng.randint(0, 28)
                b = a + rng.randint(1, 9)
                line.append(rng.choice(((a * unit, b * unit), (a * unit, b * unit), (None, b * unit), (a * unit, None))))
            wanted[name] = line
        parts = rng.choice(((35, 20, 25, 10, 10), (20,) * 5, (100, 0, 0, 0, 0), tuple(rng.randint(0, 100) for _ in range(5))))
        return s.own_profile(wanted, dict(zip(s.THEMES, parts)))
    if rng.random() < 0.5:
        return s.default_profile()
    tables = {name: random_table(rng, name) for name in s.MEASURED + s.DISTANCES}
    tables.update({name: [(c, rng.randint(1, 5)) for c in rng.sample(range(0, 14), rng.randint(1, 14))] for name in s.CODED})
    weights = {}
    for group, line in s.WEIGHTS.items():
        weights[group] = tuple(rng.sample(line, len(line))) if rng.random() < 0.6 else tuple(rng.choice((0, 1, 100, rng.randint(0, 100))) for _ in line)
    return s.default_profile(tables, weights)


# ---------------------------------------------------------------- comparing
def same(name, data, profile, arguments):
    one = s.run(data, profile, **arguments)
    try:
        two = arrays.run(arrays.from_lists(data), profile, **arguments)
    except s.Refused:
        two = None
    check(one["accepted"] == (two is not None), f"{name}: accepted by one program only")
    seen["accepted" if one["accepted"] else "refused"] += 1
    if two is None:
        return one
    for part in RESULTS:
        check(two[part].tolist() == one[part], f"{name}: {part} differs")
    for part in ("state", "class", "cover"):
        seen.update(f"{part} {arguments['scale'] + ' ' if part == 'class' else ''}{v}" for line in one[part] for v in line)
    for state in (2, 3, 4):
        for a in ("missing", "unlisted", "tie", "total"):
            seen[f"{a} {arguments[a]} {profile['kind']} state {state}"] += sum(line.count(state) for line in one["state"])
    return one


def numbers(grid):
    return " ".join(str(v) for line in grid for v in line)


def write(file, number, data, profile, arguments, result):
    put = lambda *words: print(*words, file=file)
    put("case", number)
    put("arguments", *(arguments[a] for a in ("missing", "unlisted", "tie", "total", "scale")))
    put("profile", profile["kind"])
    end = lambda x: s.MISSING if x is None else x
    if profile["kind"] == "default":
        for name, table in profile["tables"].items():
            if name in s.CODED:
                put("codes", name, len(table), *(x for pair in table for x in pair))
            else:
                put("tests", name, len(table[0]), table[1] or 0, *(x for l, side, o in table[0] for x in (l, int(side == "le"), o or 0)))
        for group, line in profile["weights"].items():
            put("weights", group, len(line), *line)
    else:
        for name, line in profile["wanted"].items():
            if name in s.CODED:
                put("wanted", name, len(line), *line)
            else:
                put("ranges", name, len(line), *(end(x) for pair in line for x in pair))
        put("percent", len(profile["percentages"]), *(x for pair in profile["percentages"].items() for x in pair))
    for name, grid in data.items():
        for i, one in enumerate(grid if name == "cover" else [grid], 1):
            one = [[v] for v in one] if name in ("area", "fine_area") else one
            put("map", f"cover{i}" if name == "cover" else name, len(one), len(one[0]) if one else 0, numbers(one))
    put("accepted", int(result["accepted"]))
    for name in RESULTS:
        put("result", name, len(result[name]), len(result[name][0]), numbers(result[name]))
    put("end")


# ---------------------------------------------------------------- 2: scores at the class limits
def value_with(name, label):
    """A value or code whose default label is `label`."""
    if name in s.CODED:
        return next(code for code, x in s.TABLES[name] if x == label)
    tests, otherwise = s.TABLES[name]
    for limit, side, x in tests:
        if x == label:
            return limit if side == "le" else limit - 1
    assert otherwise == label
    return tests[-1][0] + 1


def labels_there(name):
    """The labels in the default table of a variable."""
    outcomes = [x for _, x in s.TABLES[name]] if name in s.CODED else [t[2] for t in s.TABLES[name][0]] + [s.TABLES[name][1]]
    return sorted(set(outcomes) - {None})


def around(choices, weights, limits):
    """For each limit the labels of a score at the limit and of the nearest ones on both sides, by all sums there are."""
    flat = arrays.flat_weights(weights)
    sums = [{0: None}]
    for name in s.VARIABLES:
        each = sum(share * w for _, share, w in flat[name])
        new = {}
        for total in sums[-1]:
            for label in choices[name]:
                new.setdefault(total + each * label, (total, label))
        sums.append(new)
    line = sorted(sums[-1])
    for limit in limits:
        for target in (max(x for x in line if x < limit), limit, min(x for x in line if x > limit)):
            check(target in sums[-1], f"no labels give {target}")
            labels, at = {}, target
            for name, step in zip(reversed(s.VARIABLES), reversed(sums)):
                at, labels[name] = step[at]
            yield limit, target, labels


def one_pixel(values, metres):
    """A map of 1 x 9 pixels of 30 m x 30 m in which pixel 0 has the given values and distances of 0 to 240 metres."""
    wide = lambda v: [[v] * 9]
    data = {name: wide(values[name]) for name in s.MEASURED + s.SOIL_CODES}
    data["inside"] = [[1] + [0] * 8]
    for name in ("road", "stream"):
        data[name] = [[int(metres[name] == 30 * c) for c in range(9)]]
    fine = [[values["land_cover"]] * 27 for _ in range(3)]
    if metres["settlement"] < 270:
        assert metres["settlement"] % 10 == 0
        fine[1][1 + metres["settlement"] // 10] = 1
    data["cover"] = [copy.deepcopy(fine) for _ in range(3)]
    data["area"], data["fine_area"] = [9_000_000], [1_000_000] * 3
    return data


def class_limits(cases):
    # Classes that are shown: land cover 7 has label 1, and 8 has 5.
    choices = {name: labels_there(name) for name in s.VARIABLES}
    metres = {1: 30, 2: 60, 3: 120, 4: 180, 5: 240}
    place = {1_500_000: 1, 2_500_000: 2, 3_500_000: 3, 4_500_000: 4}
    for limit, target, labels in around(choices, s.WEIGHTS, (*place, 3_000_000)):
        values = {n: value_with(n, labels[n]) for n in s.MEASURED + s.SOIL_CODES}
        values["land_cover"] = {1: 7, 5: 8}[labels["land_cover"]]
        data = one_pixel(values, {n: metres[labels[n]] for n in s.DISTANCES})
        for scale in ("five", "site"):
            arguments = dict(missing="none", unlisted="none", tie="none", total="refuse", scale=scale)
            out = same(f"score {target}", data, s.default_profile(), arguments)
            cases.append((data, s.default_profile(), arguments, out))
            want = 1 + sum(target >= x for x in place) if scale == "five" else int(target < 3_000_000)
            check((out["final"][0][0], out["class"][0][0]) == (target, want), f"score {target} with {scale}")
            seen[f"score {'at' if target == limit else 'below' if target < limit else 'above'} {limit}"] += 1
    for limit, target, labels in around({n: (0, 1) for n in s.VARIABLES}, s.WEIGHTS, (500_000,)):
        wanted = {n: [(0, None)] if labels[n] else [(10 * s.UNIT, None)] for n in s.MEASURED}
        wanted.update({n: [(0, None)] if labels[n] else [(300 * s.UNIT, None)] for n in s.DISTANCES})
        wanted.update({n: [5] if n == "land_cover" and labels[n] else [6] if n == "land_cover" else [2 - labels[n]] for n in s.CODED})
        values = {n: 0 for n in s.MEASURED}
        values.update({n: 1 for n in s.SOIL_CODES}, land_cover=5)
        data = one_pixel(values, {n: 240 for n in s.DISTANCES})
        profile = s.own_profile(wanted, dict(zip(s.THEMES, s.WEIGHTS["final"])))
        arguments = dict(missing="none", unlisted="none", tie="none", total="refuse", scale="own")
        out = same(f"own score {target}", data, profile, arguments)
        cases.append((data, profile, arguments, out))
        check((out["final"][0][0], out["class"][0][0]) == (target, int(target > limit)), f"own score {target}")
        seen[f"score {'at' if target == limit else 'below' if target < limit else 'above'} {limit}"] += 1


# ---------------------------------------------------------------- 3: every limit of the default tables
# The pieces between the limits, copied from the tables of the rule by hand a second time. [ and ] hold the end, ( and )
# do not. "best" is what an unlisted value gets here.
PIECES = """
rain (,1000] 5 (1000,1300] 4 (1300,1500] 3 (1500,2000] 2 (2000,) 1
temperature (,5] 5 (5,10] 4 (10,15] 3 (15,20] 2 (20,) 1
aridity (,5000] 5 (5000,10000] 4 (10000,15000] 3 (15000,35000] 2 (35000,) 1
evapotranspiration (,1000] 5 (1000,1100] 4 (1100,1250] 3 (1250,1450] 2 (1450,) 1
top_ph (,4.6] 5 (4.6,5.5] 2 (5.5,7.2) 1 [7.2,7.4) 2 [7.4,7.6) 3 [7.6,) 5
sub_ph (,4.6] 5 (4.6,5.5] 2 (5.5,7.2) 1 [7.2,7.4) 2 [7.4,7.6) 3 [7.6,) 5
top_carbon (,0.6] 4 (0.6,1] 3 (1,2] 2 (2,3.71) 1 [3.71,) 5
sub_carbon (,0.2] 4 (0.2,0.4] 3 (0.4,0.6] 2 (0.6,1.03) 1 [1.03,) 5
top_cec (,5] 4 (5,10] 3 (10,13] 2 (13,26) 1 [26,) 5
sub_cec (,1] 4 (1,5] 3 (5,10] 2 (10,) 1
top_density (,1.4) 1 [1.4,1.44) 2 [1.44,1.48) 3 [1.48,) 4
sub_density (,1.2) 1 [1.2,1.4) 2 [1.4,1.58) 3 [1.58,1.66) 4 [1.66,) 5
elevation (,1500) 1 [1500,2200) 2 [2200,3500) 3 [3500,4500) 4 [4500,) 5
slope (,0) best [0,5) 1 [5,10) 2 [10,15) 3 [15,20) 4 [20,) 5
aspect (,0) best [0,67.5) 3 [67.5,292.5) 1 [292.5,360] 3 (360,) best
ndvi (,0.1] 5 (0.1,0.2] 4 (0.2,0.4] 3 (0.4,0.6] 2 (0.6,0.9] 1 (0.9,) best
"""
CODE_LINES = """
top_texture 0: 5, 1: 3, 2: 2, 3: 1
sub_texture 0: 5, 1: 3, 2: 5, 3: 3, 4: 2, 5: 1, 6: 5, 7: 1, 8: 5, 9: 1, 10: 3, 11: 5, 12: 2, 13: 5
drainage 0: 4, 1: 4, 2: 3, 3: 2, 4: 1, 5: 2, 6: 2
awc 0: 5, 1: 1, 2: 1, 3: 2, 4: 2, 5: 3, 6: 4, 7: 5
land_cover 0: 5, 1: 5, 2: 5, 3: 5, 4: 5, 5: 5, 6: 5, 7: 1, 8: 5, 9: 5, 10: 5, 11: 5, 12: 1
"""


def code_tables():
    for line in CODE_LINES.strip().splitlines():
        name, rest = line.split(" ", 1)
        table = {int(a): int(b) for a, b in (pair.split(":") for pair in rest.split(","))}
        for code in range(256):
            got = [s.label(s.default_profile(), name, code, "none", way) for way in ("best", "worst", "none")]
            check(got == [table.get(code, x) for x in (1, max(table.values()), None)], f"{name} {code}: {got}")
    for a, metres in enumerate((60, 120, 180, 240), 1):
        for name in s.DISTANCES:        # pixels of 1 m x 1 m
            got = [s.distance_label(s.default_profile(), name, metres ** 2 + d, 10_000, "none") for d in (-1, 0, 1)]
            check(got == [a, a + 1, a + 1], f"{name} at {metres}: {got}")


def table_limits():
    for line in PIECES.strip().splitlines():
        name, *words = line.split()
        pieces = list(zip(words[::2], words[1::2]))
        limits = {Decimal(x) for piece, _ in pieces for x in piece[1:-1].split(",") if x}
        check(sorted(int(x * 10_000) for x in limits) == [t[0] for t in s.TABLES[name][0]], f"{name}: other limits")
        for x in sorted({int(l * 10_000) + d for l in limits for d in (-1, 0, 1)} | {-s.LARGEST, s.LARGEST}):
            here = []
            for piece, label in pieces:
                a, b = piece[1:-1].split(",")
                low = not a or x > Decimal(a) * 10_000 or piece[0] == "[" and x == Decimal(a) * 10_000
                high = not b or x < Decimal(b) * 10_000 or piece[-1] == "]" and x == Decimal(b) * 10_000
                if low and high:
                    here.append(label)
            check(len(here) == 1, f"{name} {x}: {here}")
            for way, other in (("best", 1), ("worst", None), ("none", None)):
                want = int(here[0]) if here[0] != "best" else other if way != "worst" else {"slope": 5, "aspect": 3, "ndvi": 5}[name]
                check(s.label(s.default_profile(), name, x, "none", way) == want, f"{name} {x} {way}")
            seen["values at limits of tables"] += 1
    worst = dict(aspect=3, top_density=4, sub_cec=4, drainage=4)
    for name in s.MEASURED + s.CODED:
        empty = s.NO_CODE if name in s.CODED else s.MISSING
        got = [s.label(s.default_profile(), name, empty, way, "best") for way in ("best", "worst", "none")]
        check(got == [1, worst.get(name, 5), None], f"{name}: missing gives {got}")


# ---------------------------------------------------------------- 4: refusals
def refusals(cases, seed):
    rng = random.Random(seed)
    good = s.default_profile()
    own = random_profile(rng, "own")
    own["percentages"] = dict(zip(s.THEMES, (35, 20, 25, 10, 10)))
    base = random_map(rng, good)
    while len(base["inside"]) < 2 or len(base["inside"][0]) < 2:
        base = random_map(rng, good)
    arguments = dict(missing="best", unlisted="best", tie="lowest", total="accept", scale="five")
    in_map = lambda name, v: lambda d, p: d[name][0].__setitem__(0, v)
    table = lambda name, t: lambda d, p: p["tables"].__setitem__(name, t)
    weight = lambda group, line: lambda d, p: p["weights"].__setitem__(group, line)
    want = lambda name, w: lambda d, p: p["wanted"].__setitem__(name, w)
    percent = lambda theme, v: lambda d, p: p["percentages"].__setitem__(theme, v)
    size, area, limit, whole = "size does not fit", "not one number for each row", "is out of range", "not a whole number of metres"
    five, ownscale = {}, {"scale": "own"}
    line = [
        ("a row short", good, five, lambda d, p: d["rain"].pop(), size),
        ("a column short", good, five, lambda d, p: d["awc"][-1].pop(), size),
        ("a road map of another size", good, five, lambda d, p: d["road"].append(list(d["road"][0])), size),
        ("land cover too low", good, five, lambda d, p: d["cover"][1].pop(), size),
        ("land cover too narrow", good, five, lambda d, p: [r.pop() for r in d["cover"][2]], size),
        ("an area short", good, five, lambda d, p: d["area"].pop(), area),
        ("a 10 m area short", good, five, lambda d, p: d["fine_area"].pop(), area),
        ("a value too large", good, five, in_map("rain", s.LARGEST + 1), limit),
        ("a value too small", good, five, in_map("ndvi", -s.LARGEST - 1), limit),
        ("nearly missing", good, five, in_map("slope", s.MISSING + 1), limit),
        ("code 256", good, five, in_map("drainage", 256), limit),
        ("code -2", good, five, in_map("top_texture", -2), limit),
        ("land cover 256", good, five, lambda d, p: d["cover"][0][0].__setitem__(0, 256), limit),
        ("land cover -2", good, five, lambda d, p: d["cover"][2][0].__setitem__(0, -2), limit),
        ("yes is 2", good, five, in_map("road", 2), limit),
        ("inside is 2", good, five, in_map("inside", 2), limit),
        ("area 0", good, five, lambda d, p: d["area"].__setitem__(0, 0), limit),
        ("area too large", good, five, lambda d, p: d["fine_area"].__setitem__(1, s.LARGEST_AREA + 1), limit),
        ("limits the same", good, five, table("rain", ([(5, "lt", 1), (5, "le", 2)], 3)), "not increasing"),
        ("limits falling", good, five, table("road", ([(60 * s.UNIT, "lt", 1), (50 * s.UNIT, "lt", 2)], 3)), "not increasing"),
        ("a limit too large", good, five, table("rain", ([(s.LARGEST + 1, "lt", 1)], 3)), limit),
        ("label 0", good, five, table("rain", ([(5, "lt", 0)], 3)), "not from 1 to 5"),
        ("label 6", good, five, table("rain", ([(5, "lt", 1)], 6)), "not from 1 to 5"),
        ("label 6 for a code", good, five, table("awc", [(1, 6)]), "not from 1 to 5"),
        ("a code twice", good, five, table("awc", [(1, 2), (1, 2)]), "there twice"),
        ("code 256 in a table", good, five, table("awc", [(256, 2)]), "a code is out of range"),
        ("a table without a label", good, five, table("rain", ([(5, "lt", None)], None)), "no label"),
        ("half a metre", good, five, table("road", ([(5_000, "lt", 1)], 3)), whole),
        ("10,001 metres", good, five, table("stream", ([(10_001 * s.UNIT, "lt", 1)], 3)), whole),
        ("a distance below 0", good, five, table("settlement", ([(-s.UNIT, "lt", 1)], 3)), whole),
        ("weight 101", good, five, weight("climate", (101, 0, 0, 0)), "not from 0 to 100"),
        ("weight -1", good, five, weight("soil", (-1, 50, 50, 1, 0)), "not from 0 to 100"),
        *((f"{group} does not add up", good, {"total": "refuse"}, weight(group, (0,) * (len(parts) - 1) + (99,)), "add up to 99")
          for group, parts in s.GROUPS.items()),
        ("own profile does not add up", own, {"total": "refuse", "scale": "own"}, percent("climate", 34), "add up to 99"),
        *((f"own profile without {name}", own, ownscale, lambda d, p, n=name: p["wanted"].pop(n), "nothing is wanted") for name in s.VARIABLES),
        ("an empty list of ranges", own, ownscale, want("rain", []), "nothing is wanted"),
        *((f"own profile without {theme}", own, ownscale, lambda d, p, t=theme: p["percentages"].pop(t), "no percentage") for theme in s.THEMES),
        ("12.5 percent", own, ownscale, percent("soil", Fraction(25, 2)), "not whole"),
        ("101 percent", own, ownscale, percent("soil", 101), "not from 0 to 100"),
        ("a range of one number", own, ownscale, want("rain", [(5, 5)]), "a range is empty"),
        ("a range backwards", own, ownscale, want("rain", [(1, 9), (9, 5)]), "a range is empty"),
        ("an end too large", own, ownscale, want("rain", [(None, s.LARGEST + 1)]), limit),
        ("a wanted distance of half a metre", own, ownscale, want("road", [(5_000, None)]), whole),
        ("wanted code 0", own, ownscale, want("awc", [0]), "not on the list"),
        ("wanted land cover 13", own, ownscale, want("land_cover", [5, 13]), "not on the list"),
        ("wanted land cover 4", own, ownscale, want("land_cover", [4]), "not on the list"),
        ("own profile with five", own, five, None, "scale does not fit"),
        ("own profile with site", own, {"scale": "site"}, None, "scale does not fit"),
        ("default profile with own", good, ownscale, None, "scale does not fit"),
        ("an unknown argument", good, {"missing": "middle"}, None, "not a choice"),
    ]
    for name, profile, change, spoil, reason in line:
        data, profile = copy.deepcopy(base), copy.deepcopy(profile)
        chosen = {**arguments, **change}
        if name != "an unknown argument" and reason != "scale does not fit":
            check(s.run(data, profile, **chosen)["accepted"], f"{name}: refused before it was spoiled")
        if spoil:
            spoil(data, profile)
        out = s.run(data, profile, **chosen)
        check(not out["accepted"] and reason in out["reason"], f"{name}: {out['accepted']} {out['reason']}")
        check(all(v == -1 for part in RESULTS for r in out[part] for v in r), f"{name}: a result is not -1")
        seen["kinds of refusal"] += 1
        if name not in ("12.5 percent", "an unknown argument"):
            cases.append((data, profile, chosen, out))


# ---------------------------------------------------------------- 5: parts by themselves
def parts(rng):
    for _ in range(400):
        rows, columns = rng.randint(1, 9), rng.randint(1, 9)
        yes = [[int(rng.random() < 0.1) for _ in range(columns)] for _ in range(rows)]
        points = [(r, c) for r in range(rows) for c in range(columns) if yes[r][c]]
        want = [[min(((r - a) ** 2 + (c - b) ** 2 for a, b in points), default=None) for c in range(columns)] for r in range(rows)]
        check(s.nearest(yes) == want, "the nearest pixel in second.py")
        far = [[arrays.FAR if v is None else v for v in line] for line in want]
        check(arrays.squares(np.array(yes), 10 ** 12).tolist() == far, "the nearest pixel in arrays.py")
    top = 2 * (s.LARGEST_SIDE - 1) ** 2
    for area in (1, 9_000_000, s.LARGEST_AREA):
        for metres in (0, 1, 59, 60, 240, 9_999, 10_000):
            n = metres * metres * 10_000 // area
            for m in {0, max(n - 1, 0), n, n + 1, top}:
                for side in ("lt", "le"):
                    profile = s.default_profile({"road": ([(metres * s.UNIT, side, 1)], 2)})
                    root = Decimal(m * area)      # compared with the square of the limit in hundredths of a metre
                    inside = root < Decimal(100 * metres) ** 2 or side == "le" and root == Decimal(100 * metres) ** 2
                    one = s.distance_label(profile, "road", m, area, "none")
                    two = int(arrays.distances(profile, "road", np.array([[m]]), np.array([[area]]), "none")[0, 0])
                    check(one == two == 2 - inside, f"distance {m} {area} {metres} {side}: {one} {two}")
                    seen["distances at a limit"] += root == Decimal(100 * metres) ** 2
    for n in range(0, 12):
        for k in range(n + 1):
            for good in range(k + 1):
                for other, d in (("leave", k), ("count", n)):
                    states = [4] * k + [2] * (n - k)
                    got = s.site(states, [1] * good + [0] * (k - good) + [-1] * (n - k), other)
                    if d == 0:
                        want = -1, -1
                    else:
                        mean = Fraction(good, d)
                        answer = int(mean + Fraction(1, 2))       # rounded, a half up
                        want = answer, int((1 - abs(mean - answer)) * 10_000)
                    check(got == want, f"site {n} {k} {good} {other}: {got} {want}")
                    seen["sites"] += 1
    for _ in range(3000):
        x = Decimal(rng.randint(-10 ** 9, 10 ** 9)).scaleb(-rng.randint(3, 9))
        check(s.to_unit(Fraction(x)) == int((x * 10_000).to_integral_value(ROUND_HALF_UP)), f"rounding {x}")
    lines = (("aridity", s.aridity_name, {0: "hyper-arid", 300: "arid", 2000: "semi-arid", 5000: "dry sub-humid", 6500: "humid"}),
             ("direction", s.direction_name, {0: "north", 22.5: "north-east", 67.5: "east", 112.5: "south-east", 157.5: "south",
                                              202.5: "south-west", 247.5: "west", 292.5: "north-west", 337.5: "north"}))
    for what, name, starts in lines:
        for start in starts:
            for x in (int(start * 10_000) + d for d in (-1, 0, 1)):
                want = [starts[a] for a in starts if a * 10_000 <= x]
                check(name(x) == (want[-1] if want else None), f"{what} {x}")
        check([name(-1), name(s.MISSING)] == [None, None], f"{what} without a name")
    check(s.direction_name(3_600_000) == "north" and s.direction_name(3_600_001) is None, "direction at 360")
    for order in range(256):
        check(s.is_drainage_line(order) == (order in (3, 4, 5, 6, 7)), f"stream of order {order}")


def coverage():
    want = [f"state {i}" for i in (1, 2, 3, 4)] + [f"class five {i}" for i in range(1, 6)]
    want += [f"class {scale} {i}" for scale in ("site", "own") for i in (0, 1)] + [f"cover {i}" for i in (-1, *range(1, 14))]
    want += [f"{a} {v} {kind} state {i}" for a in ("missing", "unlisted", "tie", "total") for v in s.ARGUMENTS[a]
             for kind in ("default", "own") for i in (2, 4)]
    want += [f"{a} none {kind} state 3" for a in ("missing", "unlisted") for kind in ("default", "own")]
    want += [f"score {side} {x}" for side in ("below", "at", "above") for x in (500_000, 1_500_000, 2_500_000, 3_000_000, 3_500_000, 4_500_000)]
    for name in want + ["accepted", "refused", "distances at a limit"]:
        check(seen[name], f"never reached: {name}")


def main(count=1500, seed=7, file=None):
    rng, cases = random.Random(int(seed)), []
    for i in range(int(count)):
        kind = rng.choice(("default", "default", "own"))
        profile = random_profile(rng, kind)
        data = random_map(rng, profile)
        # Half of the maps get few gaps, so that scores and classes are common with `none` too.
        if rng.random() < 0.5:
            for name in s.MEASURED:
                data[name] = [[0 if v == s.MISSING else v for v in line] for line in data[name]]
        arguments = {a: rng.choice(v) for a, v in s.ARGUMENTS.items()}
        arguments["total"] = rng.choice(("accept", "accept", "refuse"))
        arguments["scale"] = "own" if kind == "own" else rng.choice(("five", "five", "site"))
        out = same(f"case {i}", data, profile, arguments)
        cases.append((data, profile, arguments, out))
    class_limits(cases)
    table_limits()
    code_tables()
    refusals(cases, int(seed))
    parts(rng)
    coverage()
    if file:
        with open(file, "w") as f:
            for i, case in enumerate(cases):
                write(f, i, *case)
    print(f"{seen['accepted']} maps with results, {seen['refused']} refused at random, {seen['kinds of refusal']} refusals with a reason, "
          f"{seen['values at limits of tables']} values at limits of tables, {seen['sites']} sites")
    print("pixels by state:", {i: seen[f"state {i}"] for i in (1, 2, 3, 4)}, "classes:", {i: seen[f"class five {i}"] for i in range(1, 6)})
    sys.exit(f"{len(bad)} wrong" if bad else print("all equal"))


if __name__ == "__main__":
    main(*sys.argv[1:])
