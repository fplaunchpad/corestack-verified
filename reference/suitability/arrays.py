"""The rule once more, for whole maps, with numpy arrays of 64-bit integers.

It takes other steps than second.py: a label is found by the place of a value among limits, a distance by the number of
squared pixels that a limit allows, and the final score as one sum over the 24 labels with the products of their weights.
It shares with second.py the tables, the weights, the checks of a profile and the class of pixel land (`land_class`).
cases.py compares the two. Also here: the format of the files of inputs.py.

The format. A folder with `maps.txt` and one file for each map. `maps.txt` has the lines `rows R` and `columns C`, then
one line for each map: its name, `i32` or `i16`, its rows and its columns. The file `NAME.bin` has the numbers row by row,
from the north and from the west, as little-endian signed integers with no header. `cover1`, `cover2`, `cover3` are the
three years of land cover, oldest first. `area` and `fine_area` have one column. A missing measured value is
-2,000,000,000 and a missing code is -1.
"""
import pathlib

import numpy as np

import second as s

FAR = 1 << 62          # squared pixels when the map has no "yes"


def save(folder, maps):
    folder = pathlib.Path(folder)
    folder.mkdir(parents=True, exist_ok=True)
    lines = ["rows %d" % maps["inside"].shape[0], "columns %d" % maps["inside"].shape[1]]
    for name, grid in maps.items():
        kind = "i32" if name in s.MEASURED + ("area", "fine_area") else "i16"
        small = grid.astype("<" + kind[0] + str(int(kind[1:]) // 8))
        assert (small == grid).all(), name
        small.tofile(folder / f"{name}.bin")
        lines.append(f"{name} {kind} {grid.shape[0]} {grid.shape[1]}")
    (folder / "maps.txt").write_text("\n".join(lines) + "\n")


def load(folder):
    folder = pathlib.Path(folder)
    out = {}
    for line in (folder / "maps.txt").read_text().splitlines()[2:]:
        name, kind, rows, columns = line.split()
        out[name] = np.fromfile(folder / f"{name}.bin", "<i4" if kind == "i32" else "<i2").reshape(int(rows), int(columns))
    out["cover"] = [out.pop(f"cover{i}") for i in (1, 2, 3)]
    return out


def from_lists(data):
    """The input of second.run as arrays."""
    shape = lambda grid: np.array(grid, "i8").reshape(len(grid), -1)
    out = {name: shape(grid) for name, grid in data.items() if name not in ("cover", "area", "fine_area")}
    out["cover"] = [shape(year) for year in data["cover"]]
    out.update({name: np.array(data[name], "i8").reshape(-1, 1) for name in ("area", "fine_area")})
    return out


def spread(argument, worst):
    """The label where a table has none; 9 stands for no label."""
    return 9 if argument == "none" else 1 if argument == "best" else worst


def measured(profile, name, x, missing, unlisted):
    """Labels of an array of measured values, 9 where there is none."""
    if profile["kind"] == "own":
        out = np.zeros(x.shape, "i1")
        for a, b in profile["wanted"][name]:
            out |= ((x >= (-s.LARGEST if a is None else a)) & (x < (s.LARGEST + 1 if b is None else b))).astype("i1")
        out[x == s.MISSING] = spread(missing, 0)
        return out
    tests, otherwise = profile["tables"][name]
    # A test with "le" ends one ten-thousandth further on. Two limits can then be the same: the earlier test wins.
    ends = np.array([limit + (side == "le") for limit, side, _ in tests], "i8")
    outcomes = [t[2] for t in tests] + [otherwise]
    worst = max(o for o in outcomes if o is not None)
    line = np.array([spread(unlisted, worst) if o is None else o for o in outcomes], "i1")
    out = line[np.searchsorted(ends, x, "right")]
    out[x == s.MISSING] = spread(missing, worst)
    return out


def coded(profile, name, x, missing, unlisted):
    if profile["kind"] == "own":
        table, worst = {code: 0 for code in s.CHOICES[name]}, 0
        table.update({code: 1 for code in profile["wanted"][name]})
    else:
        table = dict(profile["tables"][name])
        worst = max(table.values())
    line = np.full(257, spread(unlisted, worst), "i1")
    for code, label in table.items():
        line[code] = label
    line[256] = spread(missing, worst)
    return line[np.where(x == s.NO_CODE, 256, x)]


def squares(yes, most):
    """dx*dx + dy*dy to the nearest "yes". Exact up to `most`; beyond it, only known to be more than `most`."""
    rows, columns = yes.shape
    if not yes.any():
        return np.full(yes.shape, FAR, "i8")
    r = np.arange(rows, dtype="i8")[:, None]
    none = 1 << 31
    before = np.maximum.accumulate(np.where(yes, r, -none), 0)
    after = np.minimum.accumulate(np.where(yes, r, none)[::-1], 0)[::-1]
    away = np.minimum(r - before, after - r)
    away = np.where(away >= none // 2, FAR // 2, away * away)
    out = away.copy()
    for dx in range(1, columns):
        if dx * dx > most:
            break
        np.minimum(out[:, dx:], away[:, :-dx] + dx * dx, out=out[:, dx:])
        np.minimum(out[:, :-dx], away[:, dx:] + dx * dx, out=out[:, :-dx])
    return out


def limits_of(profile, name):
    if profile["kind"] == "own":
        return [limit for pair in profile["wanted"][name] for limit in pair if limit is not None]
    return [t[0] for t in profile["tables"][name][0]]


def most_squares(profile, name, area):
    """No limit needs more squared pixels than this."""
    top = max(limits_of(profile, name), default=0) // s.UNIT
    return top * top * 10_000 // int(area.min()) + 1


def distances(profile, name, n, area, unlisted):
    """Labels of squared pixels `n`. A limit of c metres is reached at c * c * 10,000 / area squared pixels."""
    def enough(limit, after):
        """The smallest n whose distance is at the limit or more, or, with `after`, is more than the limit."""
        metres = limit // s.UNIT
        top = metres * metres * 10_000
        return top // area + 1 if after else -(-top // area)

    if profile["kind"] == "own":
        out = np.zeros(n.shape, bool)
        for a, b in profile["wanted"][name]:
            out |= (n >= (0 if a is None else enough(a, False))) & (True if b is None else n < enough(b, False))
        return out.astype("i1")
    tests, otherwise = profile["tables"][name]
    outcomes = [t[2] for t in tests] + [otherwise]
    worst = max(o for o in outcomes if o is not None)
    line = np.array([spread(unlisted, worst) if o is None else o for o in outcomes], "i1")
    place = np.zeros(n.shape, "i1")
    for limit, side, _ in tests:
        place += n >= enough(limit, side == "le")
    return line[place]


def modes(years, tie):
    """The class of three years for every pixel, through a table of all 14 x 14 x 14 triples."""
    votes = [np.where((y >= 1) & (y <= 13), y, 0).astype("i4") for y in years]
    table = np.array([s.land_class((a, b, c), tie) for a in range(14) for b in range(14) for c in range(14)], "i2")
    return table[votes[0] * 196 + votes[1] * 14 + votes[2]]


def flat_weights(weights):
    """The weight of each variable in the final score, in units of 1/10,000 for a theme part of hundredths."""
    out = {}
    for theme, share in zip(s.THEMES, weights["final"]):
        for part, w in zip(s.GROUPS[theme], weights[theme]):
            if part in s.GROUPS:
                for name, inner in zip(s.GROUPS[part], weights[part]):
                    out.setdefault(name, []).append((theme, share, w * inner))
            else:
                out.setdefault(part, []).append((theme, share, 100 * w))
    return out


def labels_of(data, profile, missing="best", unlisted="best", tie="lowest"):
    """The 24 maps of labels, 9 for no label, and the land class of each 30 m pixel."""
    fine = modes(data["cover"], tie)
    cover = fine[1::3, 1::3]
    out = {name: measured(profile, name, data[name], missing, unlisted) for name in s.MEASURED}
    out.update({name: coded(profile, name, data[name], missing, unlisted) for name in s.SOIL_CODES})
    out["land_cover"] = coded(profile, "land_cover", cover, missing, unlisted)
    maps = {"road": (data["road"] == 1, data["area"]), "stream": (data["stream"] == 1, data["area"]),
            "settlement": (fine == 1, data["fine_area"])}
    for name, (yes, area) in maps.items():
        area = area.astype("i8")
        n = squares(yes, most_squares(profile, name, area))
        if name == "settlement":
            n, area = n[1::3, 1::3], area[1::3]
        out[name] = distances(profile, name, n, area, unlisted)
    return out, cover


def scores(labels, weights):
    """The five themes and the final score, -1 where a label is absent."""
    shape = labels["rain"].shape
    themes = {theme: np.zeros(shape, "i8") for theme in s.THEMES}
    gone = {theme: np.zeros(shape, bool) for theme in s.THEMES}
    final = np.zeros(shape, "i8")
    for name, uses in flat_weights(weights).items():
        for theme, share, w in uses:
            themes[theme] += w * labels[name].astype("i8")
            final += share * w * labels[name].astype("i8")
            gone[theme] |= labels[name] == 9
    final[np.logical_or.reduce(list(gone.values()))] = -1
    for theme in s.THEMES:
        themes[theme][gone[theme]] = -1
    return themes, final


def classes(final, scale):
    if scale == "five":
        return np.searchsorted([1_500_000, 2_500_000, 3_500_000, 4_500_000], final, "right") + 1
    return (final < 3_000_000 if scale == "site" else final > 500_000).astype("i8")


def run(data, profile, missing="best", unlisted="best", tie="lowest", total="accept", scale="five"):
    """The rule on arrays that inputs.py or `from_lists` made. The result has the names of second.run."""
    weights = s.check_profile(profile, total)
    labels, cover = labels_of(data, profile, missing, unlisted, tie)
    themes, final = scores(labels, weights)
    inside = data["inside"] == 1
    shown = cover >= 5 if profile["kind"] == "own" else (cover >= 5) & (cover != 6)
    state = np.where(~inside, 1, np.where(~shown, 2, np.where(final < 0, 3, 4)))
    out = {**themes, "final": final, "cover": cover.astype("i8")}
    out = {name: np.where(inside, grid, -1) for name, grid in out.items()}
    return {**out, "state": state, "class": np.where(state == 4, classes(final, scale), -1)}
