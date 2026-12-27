"""Suitability of land for plantations: the rule of experiments/pipelines/E/rule.md.

Everything is a Python integer. A map is a list of rows. Section numbers are those of the rule.
`run` labels and scores a map, `site` answers for a site, `aridity_name` and `direction_name` name a number.
"""
from fractions import Fraction

UNIT = 10_000                  # a measured value is in ten-thousandths
MISSING = -2_000_000_000       # a missing measured value
NO_CODE = -1                   # a missing code
LARGEST = 1_000_000_000
LARGEST_AREA = 100_000_000     # square centimetres
LARGEST_SIDE = 1_000_000
UNLISTED = None                # the outcome of a table that has no label for a value

MEASURED = ("rain", "temperature", "aridity", "evapotranspiration",
            "top_ph", "top_carbon", "top_cec", "top_density",
            "sub_ph", "sub_carbon", "sub_cec", "sub_density",
            "elevation", "slope", "aspect", "ndvi")
SOIL_CODES = ("top_texture", "sub_texture", "drainage", "awc")
CODED = SOIL_CODES + ("land_cover",)
DISTANCES = ("road", "stream", "settlement")
VARIABLES = MEASURED + CODED + DISTANCES
THEMES = ("climate", "soil", "topography", "ecology", "distances")

# Section 6: the parts of each group, in order.
GROUPS = {
    "climate": ("rain", "temperature", "aridity", "evapotranspiration"),
    "topsoil": ("top_ph", "top_carbon", "top_cec", "top_texture"),
    "subsoil": ("sub_ph", "sub_carbon", "sub_cec", "sub_texture"),
    "rooting": ("top_ph", "top_density", "sub_ph", "sub_density"),
    "soil": ("topsoil", "subsoil", "rooting", "drainage", "awc"),
    "topography": ("elevation", "slope", "aspect"),
    "ecology": ("ndvi", "land_cover"),
    "distances": DISTANCES,
    "final": THEMES,
}
WEIGHTS = {
    "climate": (35, 35, 15, 15),
    "topsoil": (25, 25, 25, 25),
    "subsoil": (25, 25, 25, 25),
    "rooting": (25, 25, 25, 25),
    "soil": (20, 20, 20, 20, 20),
    "topography": (40, 40, 20),
    "ecology": (50, 50),
    "distances": (34, 33, 33),
    "final": (35, 20, 25, 10, 10),
}


class Refused(Exception):
    """The whole input is refused. The text says why."""


def need(condition, reason):
    if not condition:
        raise Refused(reason)


def to_unit(value):
    """The nearest ten-thousandth, halves away from 0 (section 1). `value` is any exact number or a float."""
    scaled = Fraction(value) * UNIT
    size = (2 * abs(scaled.numerator) + scaled.denominator) // (2 * scaled.denominator)
    return size if scaled >= 0 else -size


# ---------------------------------------------------------------- section 3a: the default tables
# A table of a measured value or a distance is (tests, otherwise). A test is (limit, side, label): side "le" holds for
# a value equal to the limit, "lt" does not. A table of codes is a list of (code, label).

def _table(text, otherwise):
    tests = []
    for part in text.split(";"):
        side, limit, label = part.split()
        tests.append((to_unit(Fraction(limit)), {"<=": "le", "<": "lt"}[side],
                      UNLISTED if label == "-" else int(label)))
    return tests, otherwise


_PH = _table("<= 4.6 5; <= 5.5 2; < 7.2 1; < 7.4 2; < 7.6 3", 5)
_DISTANCE = _table("< 60 1; < 120 2; < 180 3; < 240 4", 5)
TABLES = {
    "rain": _table("<= 1000 5; <= 1300 4; <= 1500 3; <= 2000 2", 1),
    "temperature": _table("<= 5 5; <= 10 4; <= 15 3; <= 20 2", 1),
    "aridity": _table("<= 5000 5; <= 10000 4; <= 15000 3; <= 35000 2", 1),
    "evapotranspiration": _table("<= 1000 5; <= 1100 4; <= 1250 3; <= 1450 2", 1),
    "top_ph": _PH, "sub_ph": _PH,
    "top_carbon": _table("<= 0.6 4; <= 1 3; <= 2 2; < 3.71 1", 5),
    "sub_carbon": _table("<= 0.2 4; <= 0.4 3; <= 0.6 2; < 1.03 1", 5),
    "top_cec": _table("<= 5 4; <= 10 3; <= 13 2; < 26 1", 5),
    "sub_cec": _table("<= 1 4; <= 5 3; <= 10 2", 1),
    "top_density": _table("< 1.4 1; < 1.44 2; < 1.48 3", 4),
    "sub_density": _table("< 1.2 1; < 1.4 2; < 1.58 3; < 1.66 4", 5),
    "elevation": _table("< 1500 1; < 2200 2; < 3500 3; < 4500 4", 5),
    "slope": _table("< 0 -; < 5 1; < 10 2; < 15 3; < 20 4", 5),
    "aspect": _table("< 0 -; < 67.5 3; < 292.5 1; <= 360 3", UNLISTED),
    "ndvi": _table("<= 0.1 5; <= 0.2 4; <= 0.4 3; <= 0.6 2; <= 0.9 1", UNLISTED),
    "road": _DISTANCE, "stream": _DISTANCE, "settlement": _DISTANCE,
    "top_texture": list(enumerate((5, 3, 2, 1))),
    "sub_texture": list(enumerate((5, 3, 5, 3, 2, 1, 5, 1, 5, 1, 3, 5, 2, 5))),
    "drainage": list(enumerate((4, 4, 3, 2, 1, 2, 2))),
    "awc": list(enumerate((5, 1, 1, 2, 2, 3, 4, 5))),
    "land_cover": list(enumerate((5, 5, 5, 5, 5, 5, 5, 1, 5, 5, 5, 5, 1))),
}
# Section 3c: the codes that a project can choose from.
CHOICES = {
    "top_texture": range(1, 4), "sub_texture": range(1, 14), "drainage": range(1, 8),
    "awc": range(1, 8), "land_cover": range(5, 13),
}
# Section 3c: a direction as wanted ranges of the aspect. North ends "up to and with 360".
DIRECTIONS = {
    "north": [(0, 225_000), (3_375_000, 3_600_001)],
    **{name: [(225_000 + 450_000 * i, 675_000 + 450_000 * i)] for i, name in enumerate(
        ("north-east", "east", "south-east", "south", "south-west", "west", "north-west"))},
}


def default_profile(tables=None, weights=None):
    return {"kind": "default", "tables": {**TABLES, **(tables or {})}, "weights": {**WEIGHTS, **(weights or {})}}


def own_profile(wanted, percentages):
    """`wanted`: for a measured value or a distance a list of (a, b) in ten-thousandths, None for an open end; for a
    code a list of codes. `percentages`: the five themes by name."""
    return {"kind": "own", "wanted": wanted, "percentages": percentages}


# ---------------------------------------------------------------- section 9: checks of a profile

def whole(x):
    return isinstance(x, int) and not isinstance(x, bool)


def check_limit(name, limit):
    need(whole(limit) and -LARGEST <= limit <= LARGEST, f"{name}: limit {limit} is out of range")
    if name in DISTANCES:
        need(limit % UNIT == 0 and 0 <= limit <= 10_000 * UNIT,
             f"{name}: a limit for a distance is not a whole number of metres from 0 to 10,000")


def check_profile(profile, total):
    """The weights of the profile by group, or Refused."""
    if profile["kind"] == "default":
        for name in VARIABLES:
            need(name in profile["tables"], f"{name}: no table")
            table = profile["tables"][name]
            if name in CODED:
                codes, labels = [c for c, _ in table], [label for _, label in table]
                need(all(whole(c) and 0 <= c <= 255 for c in codes), f"{name}: a code is out of range")
                need(len(set(codes)) == len(codes), f"{name}: a code is there twice")
            else:
                tests, otherwise = table
                for limit, _, _ in tests:
                    check_limit(name, limit)
                need(all(a[0] < b[0] for a, b in zip(tests, tests[1:])), f"{name}: limits are not increasing")
                labels = [t[2] for t in tests] + [otherwise]
                labels = [label for label in labels if label is not UNLISTED]
            need(labels, f"{name}: the table has no label")
            need(all(whole(label) and 1 <= label <= 5 for label in labels), f"{name}: a label is not from 1 to 5")
        weights = profile["weights"]
    else:
        for name in VARIABLES:
            wanted = profile["wanted"].get(name)
            need(wanted, f"{name}: nothing is wanted")
            if name in CODED:
                need(all(c in CHOICES[name] for c in wanted), f"{name}: a wanted code is not on the list")
                need(len(set(wanted)) == len(wanted), f"{name}: a code is there twice")
            else:
                for a, b in wanted:
                    for limit in (a, b):
                        if limit is not None:
                            check_limit(name, limit)
                    need(a is not None or b is not None, f"{name}: a range without an end")
                    need(a is None or b is None or a < b, f"{name}: a range is empty")
        percentages = profile["percentages"]
        for theme in THEMES:
            need(percentages.get(theme) is not None, f"{theme}: no percentage")
            need(Fraction(percentages[theme]).denominator == 1, f"{theme}: the percentage is not whole")
        weights = {**WEIGHTS, "final": tuple(int(percentages[theme]) for theme in THEMES)}
    for group, parts in GROUPS.items():
        line = weights[group]
        need(len(line) == len(parts), f"{group}: not one weight for each part")
        need(all(whole(w) and 0 <= w <= 100 for w in line), f"{group}: a weight is not from 0 to 100")
        if total == "refuse":
            need(sum(line) == 100, f"{group}: the weights add up to {sum(line)}")
    return weights


# ---------------------------------------------------------------- section 3: the label of one value

def absent(argument, worst):
    """The label where the table gives none (3b): `argument` is `best`, `worst` or `none`. None is no label."""
    return {"best": 1, "worst": worst, "none": None}[argument]


def label(profile, name, value, missing, unlisted):
    """The label of a measured value or a code."""
    own = profile["kind"] == "own"
    if name in CODED:
        if own:
            wanted = profile["wanted"][name]
            line = {code: int(code in wanted) for code in CHOICES[name]}
        else:
            line = dict(profile["tables"][name])
        worst = 0 if own else max(line.values())
        if value == NO_CODE:
            return absent(missing, worst)
        return line[value] if value in line else absent(unlisted, worst)
    if own:
        if value == MISSING:
            return absent(missing, 0)
        return int(any((a is None or a <= value) and (b is None or value < b) for a, b in profile["wanted"][name]))
    tests, otherwise = profile["tables"][name]
    worst = max(x for x in [t[2] for t in tests] + [otherwise] if x is not UNLISTED)
    if value == MISSING:
        return absent(missing, worst)
    found = otherwise
    for limit, side, outcome in tests:
        if value < limit or (side == "le" and value == limit):
            found = outcome
            break
    return absent(unlisted, worst) if found is UNLISTED else found


def distance_label(profile, name, n, area, unlisted):
    """The label of a distance of sqrt(n * area) / 100 metres; n is None when the map has no "yes" (section 4)."""
    def against(limit):
        """Negative when the distance is less than the limit, 0 when equal, positive when greater."""
        if n is None:
            return 1
        metres = limit // UNIT
        return n * area - metres * metres * 10_000

    if profile["kind"] == "own":
        return int(any((a is None or against(a) >= 0) and (b is None or against(b) < 0)
                       for a, b in profile["wanted"][name]))
    tests, otherwise = profile["tables"][name]
    found = otherwise
    for limit, side, outcome in tests:
        order = against(limit)
        if order < 0 or (side == "le" and order == 0):
            found = outcome
            break
    if found is UNLISTED:
        return absent(unlisted, max(x for x in [t[2] for t in tests] + [otherwise] if x is not UNLISTED))
    return found


# ---------------------------------------------------------------- section 4: distances

def nearest(yes):
    """For each pixel the smallest dx*dx + dy*dy over the "yes" pixels of the map, None when there is none."""
    rows, columns = len(yes), len(yes[0]) if yes else 0
    above = [[None] * columns for _ in range(rows)]      # rows to the nearest "yes" in the same column
    for c in range(columns):
        for order in (range(rows), range(rows - 1, -1, -1)):
            last = None
            for r in order:
                if yes[r][c]:
                    last = r
                if last is not None and (above[r][c] is None or abs(r - last) < above[r][c]):
                    above[r][c] = abs(r - last)
    out = []
    for r in range(rows):
        line = []
        for c in range(columns):
            best = None
            for step in range(columns):
                if best is not None and step * step >= best:
                    break
                for x in {c - step, c + step}:
                    if 0 <= x < columns and above[r][x] is not None:
                        n = step * step + above[r][x] ** 2
                        if best is None or n < best:
                            best = n
            line.append(best)
        out.append(line)
    return out


def is_drainage_line(order):
    """Section 2: a stream of order 3 to 7."""
    return int(3 <= order <= 7)


# ---------------------------------------------------------------- section 5: land cover over three years

def land_class(years, tie):
    """The class of three years, oldest first; NO_CODE when there is none."""
    votes = [y for y in years if 1 <= y <= 13]
    for y in votes:
        if votes.count(y) >= 2:
            return y
    if not votes:
        return NO_CODE
    if len(votes) == 1:
        return votes[0]
    return {"lowest": min(votes), "latest": votes[-1], "none": NO_CODE}[tie]


# ---------------------------------------------------------------- sections 6 and 7: score and class

def add(weights, parts, times=1):
    if any(p is None for p in parts):
        return None
    return times * sum(w * p for w, p in zip(weights, parts))


def scores(weights, labels):
    """The five themes in ten-thousandths and the final score in millionths; None where a label is absent."""
    part = {group: add(weights[group], [labels[v] for v in GROUPS[group]])
            for group in ("topsoil", "subsoil", "rooting")}
    themes = {group: add(weights[group], [labels[v] for v in GROUPS[group]], 100)
              for group in ("climate", "topography", "ecology", "distances")}
    # A part is in hundredths, a label is made hundredths, so the sum is in ten-thousandths.
    inside = [part[g] for g in ("topsoil", "subsoil", "rooting")]
    inside += [None if labels[v] is None else 100 * labels[v] for v in ("drainage", "awc")]
    themes["soil"] = add(weights["soil"], inside)
    line = [themes[t] for t in THEMES]
    return line, add(weights["final"], line)


def pixel_class(scale, final):
    if scale == "five":
        return 1 + sum(final >= limit for limit in (1_500_000, 2_500_000, 3_500_000, 4_500_000))
    if scale == "site":
        return int(final < 3_000_000)
    return int(final > 500_000)


def is_shown(own, cover):
    return cover >= 5 if own else cover == 5 or cover >= 7


# ---------------------------------------------------------------- the whole map

ARGUMENTS = {"missing": ("best", "worst", "none"), "unlisted": ("best", "worst", "none"),
             "tie": ("lowest", "latest", "none"), "total": ("accept", "refuse"), "scale": ("five", "site", "own")}


def check_maps(data):
    """Refuses maps that do not fit together or hold a number out of range. `data`: see `run`."""
    inside = data["inside"]
    rows, columns = len(inside), len(inside[0]) if inside else 0
    need(rows <= LARGEST_SIDE and columns <= LARGEST_SIDE, "the map is too large")

    def shape(name, grid, r, c):
        need(len(grid) == r and all(len(line) == c for line in grid), f"{name}: the size does not fit")

    def values(name, grid, fits):
        for line in grid:
            for v in line:
                need(whole(v) and fits(v), f"{name}: {v} is out of range")

    code = lambda v: v == NO_CODE or 0 <= v <= 255
    flag = lambda v: v in (0, 1)
    for name in MEASURED:
        shape(name, data[name], rows, columns)
        values(name, data[name], lambda v: v == MISSING or -LARGEST <= v <= LARGEST)
    for name in SOIL_CODES:
        shape(name, data[name], rows, columns)
        values(name, data[name], code)
    for name in ("inside", "road", "stream"):
        shape(name, data[name], rows, columns)
        values(name, data[name], flag)
    need(len(data["cover"]) == 3, "cover: not three years")
    for year in data["cover"]:
        shape("cover", year, 3 * rows, 3 * columns)
        values("cover", year, code)
    for name, length in (("area", rows), ("fine_area", 3 * rows)):
        need(len(data[name]) == length, f"{name}: not one number for each row")
        values(name, [data[name]], lambda v: 1 <= v <= LARGEST_AREA)
    return rows, columns


def run(data, profile, missing="best", unlisted="best", tie="lowest", total="accept", scale="five"):
    """The rule on a map.

    `data` has 30 m maps under the names of MEASURED and SOIL_CODES and "inside", "road", "stream" (0 or 1);
    "cover", three maps of 10 m, oldest first; "area" and "fine_area", square centimetres for each row of 30 m and 10 m.
    The result has "accepted" and "reason", and maps "state", "class", "final", "cover" and one for each of THEMES.
    When the input is refused, every number of the maps is -1.
    """
    names = ("state", "class", "final", "cover") + THEMES
    try:
        chosen = {"missing": missing, "unlisted": unlisted, "tie": tie, "total": total, "scale": scale}
        for argument, value in chosen.items():
            need(value in ARGUMENTS[argument], f"{argument}: {value} is not a choice")
        own = profile["kind"] == "own"
        need(own == (scale == "own"), "the scale does not fit the profile")
        weights = check_profile(profile, total)
        rows, columns = check_maps(data)
    except Refused as why:
        return {"accepted": False, "reason": str(why),
                **{name: [[-1] * len(line) for line in data["inside"]] for name in names}}
    cover = [[land_class([year[r][c] for year in data["cover"]], tie) for c in range(3 * columns)]
             for r in range(3 * rows)]
    away = {"road": nearest(data["road"]), "stream": nearest(data["stream"]),
            "settlement": [line[1::3] for line in nearest([[int(v == 1) for v in line] for line in cover])[1::3]]}
    out = {name: [[-1] * columns for _ in range(rows)] for name in names}
    for r in range(rows):
        for c in range(columns):
            if not data["inside"][r][c]:
                out["state"][r][c] = 1
                continue
            here = cover[3 * r + 1][3 * c + 1]
            labels = {name: label(profile, name, data[name][r][c], missing, unlisted)
                      for name in MEASURED + SOIL_CODES}
            labels["land_cover"] = label(profile, "land_cover", here, missing, unlisted)
            for name in DISTANCES:
                area = data["fine_area"][3 * r + 1] if name == "settlement" else data["area"][r]
                labels[name] = distance_label(profile, name, away[name][r][c], area, unlisted)
            themes, final = scores(weights, labels)
            for name, score in zip(THEMES + ("final",), themes + [final]):
                out[name][r][c] = -1 if score is None else score
            out["cover"][r][c] = here
            if not is_shown(own, here):
                out["state"][r][c] = 2
            elif final is None:
                out["state"][r][c] = 3
            else:
                out["state"][r][c] = 4
                out["class"][r][c] = pixel_class(scale, final)
    return {"accepted": True, "reason": "", **out}


# ---------------------------------------------------------------- section 8: the answer for a site

def answer(k, s, n, other):
    """(answer, confidence) from the pixels with a class, the suitable ones and all pixels of the site."""
    d = {"leave": k, "count": n}[other]
    if d == 0:
        return -1, -1
    if 2 * s >= d:
        return 1, s * 10_000 // d
    return 0, (d - s) * 10_000 // d


def site(states, classes, other="leave", scale="site"):
    """(answer, confidence) of a site, given as the states and classes of its pixels."""
    if scale not in ("site", "own"):
        raise ValueError("only the scales `site` and `own` have an answer for a site")
    k = sum(state == 4 for state in states)
    s = sum(state == 4 and c == 1 for state, c in zip(states, classes))
    return answer(k, s, len(states), other)


# ---------------------------------------------------------------- section 10: names for a site

def aridity_name(value):
    """The name of an index x 10,000, given in ten-thousandths."""
    if value == MISSING or value < 0:
        return None
    for limit, name in ((300, "hyper-arid"), (2000, "arid"), (5000, "semi-arid"), (6500, "dry sub-humid")):
        if value < limit * UNIT:
            return name
    return "humid"


def direction_name(value):
    """The name of an aspect, given in ten-thousandths of a degree."""
    if value == MISSING or not 0 <= value <= 360 * UNIT:
        return None
    names = ("north", "north-east", "east", "south-east", "south", "south-west", "west", "north-west")
    return names[(value + 225_000) // 450_000 % 8]
