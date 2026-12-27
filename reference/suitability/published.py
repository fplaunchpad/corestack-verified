"""Compares the rule with CoRE Stack's own functions, run from the checkout on the stand-in of standin.py.

usage: published.py CHECKOUT MAPS DATA [NUMBER [SEED [quick]]]      needs rasterio. NUMBER of random maps, default 600.
With `quick` only parts 2 and 3 run.

No published map of this pipeline is at hand, so nothing here is compared with a result of Earth Engine.

1. Chintamani. `get_pss` on the maps of DATA, with one NDVI for all pixels, five times, and with no NDVI, then on the
   stored numbers of MAPS, for a project with the default profile and for a project with a profile of its own.
2. NUMBER small random maps with the default profile and with profiles that `process_project_profile` makes from text. Then maps with
   many scores at a class limit and distances at a limit.
3. The answer for a site, and the names of an aridity index and of a direction.
4. What Chintamani would look like: classes for each label of NDVI, and what some of the choices change.
A difference has to be one of those named in EXPLAINED. Exits with 1 on any other, or when one that is expected is absent.
"""
import json
import pathlib
import random
import sys
from collections import Counter
from decimal import Decimal

import numpy as np

import arrays
import cases
import second as s
import standin
from standin import World

BANDS = dict(climate="Climate", soil="Soil", topography="Topography", ecology="Ecology", distances="Socioeconomic")
THEIRS = {**{ours: file for ours, file in (
    ("rain", "annualPrecipitation"), ("temperature", "meanAnnualTemperature"), ("aridity", "aridityIndex"),
    ("evapotranspiration", "referenceEvapoTranspiration"), ("elevation", "elevation"), ("slope", "slope"),
    ("aspect", "aspect"), ("ndvi", "NDVI"), ("drainage", "drainage"), ("awc", "AWC"))},
    **{f"{a}_{b}": f"{a}soil{c}" for a in ("top", "sub") for b, c in
       (("ph", "PH"), ("carbon", "OC"), ("cec", "CEC"), ("density", "BD"), ("texture", "Texture"))}}
EXPLAINED = {
    "stored": "the stored 32-bit number is on another side of a limit than the number rounded to a ten-thousandth",
    "class limit": "the score is exactly a class limit, and the sum in floating point falls on the other side",
    "337.5": "an aspect of exactly 337.5 is north here and north-west there, in a profile of a project",
    "no circle": "an aspect outside 0 to 360 is wanted there and not here, in a profile of a project",
    "all wanted": "the wanted ranges leave nothing out, and the project stops with an error",
    "empty site": "a site without any class is unsuitable there with confidence 1, and has no answer here",
}
used, bad = Counter(), []


def check(ok, text):
    if not ok:
        bad.append(text)
        if len(bad) < 10:
            print("WRONG:", text)


def world(data, raw=None):
    """Puts the maps of the rule into the stand-in. `raw` has numbers to use in place of the rounded ones."""
    World.clip30 = data["inside"] == 1
    World.clip10 = np.repeat(np.repeat(World.clip30, 3, 0), 3, 1)
    World.area30, World.area10 = data["area"] / 1e4, data["fine_area"] / 1e4
    World.roads = data["road"]
    World.images = {}
    for name in s.MEASURED + s.SOIL_CODES:
        grid = data[name]
        has = grid != (s.MISSING if name in s.MEASURED else s.NO_CODE)
        value = grid / 1e4 if name in s.MEASURED else grid.astype(float)
        World.images[THEIRS[name]] = (raw[name].astype(float) if raw and name in raw else value), has
    # An order inside 3 to 7 for a drainage line and one outside for the others, each of them somewhere.
    turn = np.add.outer(np.arange(data["stream"].shape[0]), np.arange(data["stream"].shape[1]))
    order = np.where(data["stream"] == 1, 3 + turn % 5, np.array([1, 2, 8, 255])[turn % 4])
    World.images["distToDrainage"] = order.astype(float), np.ones(order.shape, bool)
    for name, grid in zip(standin.cover_names(CODE), data["cover"]):
        World.images[name] = grid.astype(float), (grid >= 1) & (grid <= 13)


def cut(data):
    """The input with the land cover removed outside the area, as the project cuts it before it looks for settlements."""
    inside = np.repeat(np.repeat(data["inside"] == 1, 3, 0), 3, 1)
    return {**data, "cover": [np.where(inside, y, -1) for y in data["cover"]]}


def compare(name, data, profile, scale, own=None, stored=None, raw=None):
    """Runs both on the same maps. `stored` marks pixels where rounding can change a label. Gives the rule's result."""
    data = cut(data)
    ours = arrays.run(data, profile, scale=scale)
    world(data, raw)
    theirs = standin.raster(CODE, own=own, project=scale == "site")
    inside = data["inside"] == 1
    none = np.zeros(inside.shape, bool)
    stored = none if stored is None else stored
    aspect = data["aspect"]
    turn = (aspect == 3_375_000) if own else none
    away = ((aspect != s.MISSING) & ((aspect < 0) | (aspect > 3_600_000))) if own else none
    differs = none.copy()
    for theme, band in BANDS.items():
        x, has = theirs[band]
        check((has == inside).all(), f"{name}: {band} is there for other pixels")
        wrong = inside & (np.abs(x - ours[theme] / 1e4) > 1e-9)
        allowed = stored | (turn | away if theme == "topography" else none)
        check(not (wrong & ~allowed).any(), f"{name}: {band} differs in {(wrong & ~allowed).sum()} pixels")
        for key, mask in (("stored", stored), ("337.5", turn if theme == "topography" else none), ("no circle", away if theme == "topography" else none)):
            used[key] += int((wrong & mask).sum())
        differs |= wrong
    x, has = theirs["final_score"]
    check((has == (ours["state"] == 4)).all(), f"{name}: the class is shown for other pixels")
    limits = {"five": (1_500_000, 2_500_000, 3_500_000, 4_500_000), "site": (3_000_000,), "own": (500_000,)}[scale]
    exact = np.isin(ours["final"], limits)
    wrong = (ours["state"] == 4) & (x != ours["class"])
    check(not (wrong & ~differs & ~exact).any(), f"{name}: the class differs in {(wrong & ~differs & ~exact).sum()} pixels")
    used["class limit"] += int((wrong & exact & ~differs).sum())
    return ours, int(differs.sum()), int(wrong.sum())


# ---------------------------------------------------------------- 1: Chintamani
def raw_maps(maps, data, first):
    """The stored numbers of the measured maps at the centres of the pixels, and where rounding crosses a limit."""
    import rasterio
    with rasterio.open(maps / "slope.tif") as f:
        t = f.transform
    y = t.f + (first[0] + np.arange(data["inside"].shape[0]) + 0.5) * t.e
    x = t.c + (first[1] + np.arange(data["inside"].shape[1]) + 0.5) * t.a
    raw, crosses, where = {}, np.zeros(data["inside"].shape, bool), {}
    for name in s.MEASURED:
        if name == "ndvi":
            continue
        with rasterio.open(maps / f"{THEIRS[name]}.tif") as f:
            grid, t = f.read(1), f.transform
        raw[name] = grid[np.ix_(((y - t.f) / t.e).astype(int), ((x - t.c) / t.a).astype(int))].astype("f8")
        for limit, _, _ in s.TABLES[name][0]:
            moved = np.sign(raw[name] - float(Decimal(limit) / 10_000)) != np.sign(data[name] - limit)
            if (moved & (data["inside"] == 1)).any():
                where[name] = where.get(name, 0) + int((moved & (data["inside"] == 1)).sum())
            crosses |= moved
    return raw, crosses, where


def flat(data, value):
    return {**data, "ndvi": np.full(data["inside"].shape, value, "i8")}


def number(v):
    return format((Decimal(v) / 10_000).normalize(), "f")


def words(ranges):
    return ", ".join(f"<{number(b)}" if a is None else f">{number(a)}" if b is None else f"{number(a)}-{number(b)}" for a, b in ranges)


def form_of(wanted, directions, percentages):
    """The text that a project would fill in, for `process_project_profile`."""
    p = CODE.profile
    form = {}
    for name in s.MEASURED:
        if name != "aspect":
            form[THEIRS[name]] = words(wanted[name])
    for name, theirs in (("road", "distToRoad"), ("stream", "distToDrainage"), ("settlement", "distToSettlements")):
        form[theirs] = words(wanted[name])
    form["aspect"] = ", ".join(d.replace("-", "").capitalize() for d in directions)
    for name in s.SOIL_CODES:
        names = {code: text for text, code in p.class_mappings[THEIRS[name]].items()}
        form[THEIRS[name]] = ", ".join(names[c] for c in wanted[name])
    lands = p.class_mappings["LULC"]
    form["LULC"] = ", ".join(text for text, codes in lands.items() if codes and set(codes) <= set(wanted["land_cover"]))
    for theme, value in percentages.items():
        form[BANDS[theme]] = f"{value}%"
    return form


def make_profile(form):
    out = sys.stdout
    sys.stdout = open("/dev/null", "w")
    try:
        return CODE.profile.process_project_profile(form)
    finally:
        sys.stdout.close()
        sys.stdout = out


def a_project():
    """A made-up profile of a project that sorts the land of Chintamani: gentle slopes near water, away from roads."""
    u = s.UNIT
    wanted = {name: [(0, None)] for name in s.MEASURED + s.DISTANCES}
    wanted.update(rain=[(550 * u, 650 * u)], aridity=[(None, 3000 * u)], top_cec=[(10 * u, 26 * u)], top_carbon=[(7000, None)],
                  elevation=[(None, 900 * u)], slope=[(None, 3 * u), (8 * u, 12 * u)], road=[(100 * u, None)],
                  stream=[(None, 250 * u)], settlement=[(150 * u, 600 * u)], sub_carbon=[(4000, 6000)], ndvi=[(2000, 5000)],
                  temperature=[(25 * u, None)], evapotranspiration=[(None, 2000 * u)], sub_ph=[(70_000, 80_000)],
                  sub_density=[(None, 12_000)])
    directions = ("north", "north-west", "east")
    wanted["aspect"] = [pair for d in directions for pair in s.DIRECTIONS[d]]
    wanted.update(top_texture=[2, 3], sub_texture=[5, 7, 9], drainage=[3, 5], awc=[1, 2], land_cover=[5, 7, 8, 9, 10, 11])
    percentages = dict(climate=20, soil=20, topography=25, ecology=10, distances=25)
    return s.own_profile(wanted, percentages), make_profile(form_of(wanted, directions, percentages))


def chintamani(maps, data, first):
    raw, crosses, where = raw_maps(maps, data, first)
    print("pixels inside where rounding crosses a limit:", where)
    default = s.default_profile()
    for value in (500, 1500, 3000, 5000, 7000, s.MISSING):
        what = "no NDVI" if value == s.MISSING else f"NDVI {value / 1e4}"
        ours, _, wrong = compare(f"{what}, rounded", flat(data, value), default, "five")
        print(f"{what}: {(ours['state'] == 4).sum()} classes compared, {wrong} differ")
    _, themes, classes = compare("stored numbers", flat(data, 3000), default, "five", stored=crosses, raw=raw)
    print(f"NDVI 0.3, stored numbers: {themes} pixels have another theme score and {classes} another class")
    ours, _, wrong = compare("a project, default profile", flat(data, 3000), default, "site")
    print(f"default profile for a project: {wrong} of {(ours['state'] == 4).sum()} classes differ, {(ours['class'] == 1).sum()} suitable")
    own, theirs = a_project()
    for value in (3000, s.MISSING):
        ours, themes, wrong = compare("a project, own profile", flat(data, value), own, "own", own=theirs)
        print(f"own profile, NDVI {value}: {wrong} of {(ours['state'] == 4).sum()} classes differ, {(ours['class'] == 1).sum()} suitable")
        check(0 < (ours["class"] == 1).sum() < (ours["state"] == 4).sum(), "the own profile sorts nothing")
        if value == 3000:
            watersheds_as_sites(data, ours)


def watersheds_as_sites(data, ours):
    """No sites are at hand, so each watershed stands for one."""
    sheds = [data["watershed"] == i for i in range(1, int(data["watershed"].max()) + 1)]
    there = standin.sites(CODE, ours["class"].astype(float), ours["state"] == 4, sheds, False)
    found = Counter()
    for i, (here, got) in enumerate(zip(sheds, there), 1):
        states, classes = ours["state"][here].tolist(), ours["class"][here].tolist()
        answer, confidence = s.site(states, classes, "leave", "own")
        check(got["patch_score"].v == answer and confidence - 1e-7 <= got["patch_conf"].v * 10_000 < confidence + 1 + 1e-7, f"watershed {i} as a site")
        found[answer, s.site(states, classes, "count", "own")[0]] += 1
    print("watersheds as sites with this profile, (answer with `leave`, answer with `count`):", dict(found))


# ---------------------------------------------------------------- 2: random maps
def everything(ranges):
    """The ranges hold every number: one goes down without end, and the rest join up with one that goes up."""
    top = max((b for a, b in ranges if a is None), default=None)
    if top is None:
        return False
    while True:
        more = [b for a, b in ranges if a is not None and a <= top and (b is None or b > top)]
        if None in more:
            return True
        if not more:
            return False
        top = max(more)


def randoms(count, seed):
    rng = random.Random(seed)
    done = Counter()
    for i in range(count):
        kind = rng.choice(("five", "site", "own", "own"))
        profile, own = s.default_profile(), None
        if kind == "own":
            profile = cases.random_profile(rng, "own")
            for name in s.MEASURED + s.DISTANCES:       # most profiles leave something out for every variable
                if name != "aspect" and everything(profile["wanted"][name]) and rng.random() < 0.97:
                    profile["wanted"][name] = [profile["wanted"][name][0]]
            wanted, directions = profile["wanted"], rng.sample(list(s.DIRECTIONS), rng.randint(1, 8))
            wanted["aspect"] = [pair for d in directions for pair in s.DIRECTIONS[d]]
            lands = [codes for codes in CODE.profile.class_mappings["LULC"].values() if codes]
            wanted["land_cover"] = sorted({c for codes in rng.sample(lands, rng.randint(1, 4)) for c in codes})
            own = make_profile(form_of(wanted, directions, profile["percentages"]))
        data = arrays.from_lists(cases.random_map(rng, profile))
        if rng.random() < 0.3:                          # pixels at which a distance can be exactly 60 or 120 metres
            data["area"][:] = rng.choice((36_000_000, 28_800_000, 18_000_000, 7_200_000, 3_600_000, 2_000_000))
            data["fine_area"][:] = rng.choice((7_200_000, 3_600_000, 1_000_000))
        full = kind == "own" and [n for n in s.MEASURED + s.DISTANCES if n != "aspect" and everything(profile["wanted"][n])]
        try:
            compare(f"random {i} {kind}", data, profile, kind, own=own)
        except ValueError as error:
            check(full and "negInf" in str(error), f"random {i}: {error}")
            used["all wanted"] += 1
            continue
        check(not full, f"random {i}: the project did not stop at {full}")
        done[kind] += 1
    print("random maps compared:", dict(done), "and", used["all wanted"], "at which the project stops")


def at_limits(seed):
    """One map with 90,000 random sets of labels, some with a score of exactly a class limit, and small maps with a road
    at exactly 60, 120, 180 or 240 metres."""
    rng = np.random.default_rng(seed)
    default, shape = s.default_profile(), (300, 300)
    pick = lambda name: rng.choice([cases.value_with(name, x) for x in cases.labels_there(name)], shape)
    data = {name: pick(name) for name in s.MEASURED + s.SOIL_CODES}
    data.update(inside=np.ones(shape, "i8"), road=(rng.random(shape) < 0.05).astype("i8"), stream=(rng.random(shape) < 0.05).astype("i8"),
                area=np.full((300, 1), 9_000_000), fine_area=np.full((900, 1), 1_000_000))
    data["cover"] = [np.where(rng.random((900, 900)) < 0.01, 1, rng.choice((7, 8, 12), (900, 900)))] * 3
    for scale in ("five", "site"):
        ours, _, wrong = compare("scores at limits", data, default, scale)
        exact = np.isin(ours["final"], (1_500_000, 2_500_000, 3_500_000, 4_500_000) if scale == "five" else (3_000_000,)) & (ours["state"] == 4)
        print(f"random labels, {scale}: {exact.sum()} scores are exactly at a class limit, {wrong} classes differ")
    tried = 0
    for metres in (60, 120, 180, 240):
        for dx in range(1, 12):
            for dy in range(dx + 1):
                n, top = dx * dx + dy * dy, metres * metres * 10_000
                if top % n or top // n > s.LARGEST_AREA:
                    continue
                small = {name: grid[:12, :12] for name, grid in data.items() if name not in ("cover", "area", "fine_area")}
                road = np.zeros((12, 12), "i8")
                road[0, 0] = 1
                small.update(road=road, area=np.full((12, 1), top // n), fine_area=np.full((36, 1), 1_000_000), cover=[y[:36, :36] for y in data["cover"]])
                compare(f"a road at {metres} m", small, default, "five")
                tried += 1
    print(f"{tried} maps with a road at exactly a limit")


# ---------------------------------------------------------------- 3: sites and names
def sites_and_names(seed):
    rng = np.random.default_rng(seed)
    count = 0
    for _ in range(60):
        shape = 12, 12
        state = np.where(rng.random(shape) < rng.random(), 4, 2)
        score = np.where(rng.random(shape) < rng.choice((0.2, 0.5, 0.8)), 1, 0)
        pixels = [rng.random(shape) < rng.choice((0.01, 0.03, 0.3)) for _ in range(20)]
        for is_default in (True, False):
            for here, got in zip(pixels, standin.sites(CODE, score.astype(float), state == 4, pixels, is_default)):
                answer, confidence = s.site(state[here].tolist(), score[here].tolist())
                theirs = got["patch_score"].v, got["patch_conf"].v
                count += 1
                if answer == -1:
                    check(theirs == (0, 1) and got["patch_suitability"] == "Unsuitable", f"empty site: {theirs}")
                    used["empty site"] += 1
                    continue
                check(theirs[0] == answer and got["patch_suitability"] == ("Suitable" if answer else "Unsuitable"), f"site: {theirs} {answer}")
                check(confidence - 1e-7 <= theirs[1] * 10_000 < confidence + 1 + 1e-7, f"confidence: {theirs[1]} {confidence}")
    plain = lambda text: text.lower().replace("-", " ").strip()
    named = 0
    for limits, ours, theirs, top in (
            ((300, 2000, 5000, 6500), s.aridity_name, CODE.properties.classify_aridity, 10 ** 9),
            ((22.5, 67.5, 112.5, 157.5, 202.5, 247.5, 292.5, 337.5), s.direction_name, CODE.properties.classify_aspect, 3_600_000)):
        for x in sorted({int(l * 10_000) + d for l in limits for d in (-1, 0, 1)} | {0, 1, top}):
            named += 1
            check(plain(ours(x)) == plain(theirs(x / 10_000)), f"name of {x}: {ours(x)} {theirs(x / 10_000)}")
    print(f"{count} answers for sites and {named} names compared, {used['empty site']} of the sites are empty")


# ---------------------------------------------------------------- 4: what the map would say
def results(maps, data, names):
    default, inside = s.default_profile(), data["inside"] == 1
    base = arrays.run(flat(data, 3000), default)
    shown = base["state"] == 4
    less = base["final"] - 3 * 50_000       # NDVI has a weight of 5%: each step of its label adds 0.05
    by = [arrays.classes(less + 50_000 * label, "five") for label in range(1, 6)]
    print(f"inside {inside.sum()}, class shown {shown.sum()}")
    for label, line in enumerate(by, 1):
        final = (less + 50_000 * label)[shown]
        print(f"NDVI label {label}: classes {dict(sorted(Counter(line[shown].tolist()).items()))}, scores {final.min()} to {final.max()}")
        check(not np.isin(final, (1_500_000, 2_500_000, 3_000_000, 3_500_000, 4_500_000)).any(), "a score is at a limit")
    fixed = (by[0] == by[4]) & shown
    print(f"class the same for every NDVI: {fixed.sum()} of {shown.sum()}, class 2 {(fixed & (by[0] == 2)).sum()}, class 3 {(fixed & (by[0] == 3)).sum()}")
    labels, _ = arrays.labels_of(flat(data, 3000), default)
    print("labels that occur:", {name: np.unique(grid[inside]).tolist() for name, grid in labels.items() if len(np.unique(grid[inside])) > 1})
    import rasterio
    from rasterio.features import rasterize
    with rasterio.open(maps / "slope.tif") as f:
        here = f.transform * rasterio.Affine.translation(names["first_column"], names["first_row"])
    roads = [f["geometry"] for f in json.loads((maps / "roads.geojson").read_text())["features"]]
    centre = rasterize(roads, inside.shape, transform=here, dtype="uint8").astype("i8")
    for what, other, arguments in (
            ("settlements outside the area not seen", cut(data), {}), ("roads on fewer pixels, not all that they touch", {**data, "road": centre}, {}),
            ("a tie of land cover to the latest year", data, {"tie": "latest"}), ("a tie of land cover gives no class", data, {"tie": "none"})):
        new = arrays.run(flat(other, 3000), default, **arguments)
        print(f"{what}: score differs in {(inside & (new['final'] != base['final'])).sum()} pixels, "
              f"shown or not in {(new['state'] != base['state']).sum()}, class of a shown pixel in {(shown & (new['state'] == 4) & (new['class'] != base['class'])).sum()}")
    gone = arrays.run(data, default, missing="none")
    check(set(np.unique(gone["state"]).tolist()) == {1, 2, 3}, "without NDVI and with `none` a pixel has a class")
    # second.py on rows of the real map, with everything around them that a distance can need.
    top, left = 900, 700
    piece = lambda grid, k=1: grid[k * top:k * (top + 60), k * left:k * (left + 60)].tolist()
    small = {name: piece(flat(data, 3000)[name]) for name in s.MEASURED + s.SOIL_CODES + ("inside", "road", "stream")}
    small["cover"] = [piece(y, 3) for y in data["cover"]]
    small["area"], small["fine_area"] = data["area"][top:top + 60, 0].tolist(), data["fine_area"][3 * top:3 * top + 180, 0].tolist()
    one, middle = s.run(small, default), slice(10, 50)
    wrong = sum((np.array(one[part])[middle, middle] != base[part][top:top + 60, left:left + 60][middle, middle]).sum() for part in cases.RESULTS)
    print(f"second.py on 1,600 pixels in the middle of the map: {wrong} numbers differ")
    check(wrong == 0, "second.py differs from arrays.py on the real map")


def main(checkout, maps, folder, count=600, seed=11, quick=None):
    global CODE
    CODE = standin.load(checkout)
    maps = pathlib.Path(maps)
    if not quick:
        data = arrays.load(folder)
        names = json.loads((pathlib.Path(folder) / "names.json").read_text())
        chintamani(maps, data, (names["first_row"], names["first_column"]))
    randoms(int(count), int(seed))
    at_limits(int(seed))
    sites_and_names(int(seed))
    if not quick:
        results(maps, data, names)
    print("differences that are explained, in pixels, maps or sites:")
    for key, text in EXPLAINED.items():
        print(f"  {used[key]:>7}  {text}")
        if int(count) >= 600 and not (quick and key == "stored"):
            check(used[key], f"expected and not seen: {text}")
    sys.exit(f"{len(bad)} wrong" if bad else print("no other difference"))


if __name__ == "__main__":
    main(*sys.argv[1:])
