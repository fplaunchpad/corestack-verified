"""Compares second.py with CoRE Stack's own functions, run from the checkout,
and with what the published layers say.  Needs geopandas.

    python published.py [CHECKOUT]

The functions are taken out of their files and run as they are.  Nothing of
them is written here, and the tables that they give to a workbook are caught.
Every difference has to be one that is explained below: any other stops the
program.  Printed are totals only."""
import ast
import io
import json
import logging
import random
import sys
import warnings
from collections import Counter, defaultdict
from datetime import datetime
from fractions import Fraction
from pathlib import Path

import geopandas as gpd
import numpy as np
import pandas as pd
import shapely
from shapely.geometry import Point, box, shape

import inputs
from second import point_area, read, run

warnings.filterwarnings("ignore")
CHECKOUT = Path(sys.argv[1] if len(sys.argv) > 1 else
                inputs.ROOT / ".tools/core-stack-backend")
NAMES = {1: "Soil and water conservation", 2: "Land restoration",
         3: "Plantations", 4: "Irrigation on farms", 5: "Other farm works",
         6: "Off-farm livelihood assets", 7: "Community assets"}
TOWN = 803231
WARDS = 32
SHEETS = {}


class AnyKey(dict):
    def __missing__(self, key):
        return key


def catch(self, writer, sheet_name=None, index=None):
    SHEETS[sheet_name] = self.copy()


pd.DataFrame.to_excel = catch


def take(path, *names, **given):
    """The named functions of a file of the checkout."""
    tree = ast.parse((CHECKOUT / path).read_text())
    tree.body = [n for n in tree.body if isinstance(n, ast.FunctionDef)
                 and n.name in names]
    assert len(tree.body) == len(names), path
    space = dict(gpd=gpd, pd=pd, np=np, json=json, shape=shape, Point=Point,
                 datetime=datetime, logger=logging.getLogger("quiet"),
                 EXCEL_SHEET_BY_KEY=AnyKey(), CENSUS_BUFFER_M=90,
                 STATE_COLUMN="State Name", PAN_INDIA_VILLAGE_PATH=None,
                 PAN_INDIA_VILLAGE_NAME_FIELD="name",
                 PAN_INDIA_WATERBODIES_CENSUS_PATH=None) | given
    exec(compile(tree, path, "exec"), space)
    found = [space[n] for n in names]
    return found[0] if len(found) == 1 else found


def results(tables, **change):
    status, reason, r = run(tables | change)
    assert status == 0, reason
    return r


def near(ours, theirs, places):
    """Is `theirs` (percent) the exact share `ours` rounded to `places`?"""
    half = Fraction(1, 2 * 10**places) + Fraction(1, 10**9)
    return abs(Fraction(float(theirs)) - ours) <= half


class Layers:
    def __init__(self):
        def whole(path):
            with open(path) as f:
                return json.load(f)
        self.watersheds = whole(inputs.WATERSHEDS)
        self.villages = whole(inputs.VILLAGES)
        self.works = whole(inputs.WORKS)
        self.bodies = whole(inputs.BODIES)
        # The download has the position as two fields and no shape.
        self.works["crs"] = self.villages["crs"]
        for f in self.works["features"]:
            p = f["properties"]
            f["geometry"] = {"type": "Point",
                             "coordinates": [p["lon"], p["lat"]]}

    def fetch(self, kind, name):
        return {"panchayat_boundaries": self.villages,
                "nrega_assets": self.works}[kind]

    def village_gdf(self):
        return gpd.GeoDataFrame.from_features(self.villages["features"],
                                              crs=4326)


# ---------------------------------------------------------------- step 1

def overlaps(layers, t, keys):
    code = take("stats_generator/utils.py", "create_excel_mws_inters_villages")
    code(layers.watersheds, None, None, "", "", layers)
    theirs = {(uid, v): x["percentage_of_area"] for uid, details in zip(
        SHEETS["mws_intersect_villages"]["MWS UID"],
        SHEETS["mws_intersect_villages"]["Village Details"])
        for v, x in details.items()}
    r = results(t)
    ours = {(keys["watersheds"][w - 1], keys["villages"][v - 1]): p
            for (w, v, _), p in zip(t["overlaps"], r["overlap_share"])}
    exact = {(keys["watersheds"][w - 1], keys["villages"][v - 1]):
             100 * a / t["watersheds"][w - 1] for w, v, a in t["overlaps"]}
    extra = theirs.keys() - ours.keys()
    assert not ours.keys() - theirs.keys() and len(extra) == 1

    # The last part of a village, in metres.
    last, number = {}, Counter()
    for f in layers.villages["features"]:
        last[f["properties"]["vill_ID"]] = f["geometry"]
        number[f["properties"]["vill_ID"]] += 1
    w_shape = {f["properties"]["uid"]: s for f, s in zip(
        layers.watersheds["features"], inputs.metres(
            [shape(f["geometry"]) for f in layers.watersheds["features"]]))}
    ids = sorted({v for _, v in theirs})
    v_last = dict(zip(ids, inputs.metres([shape(last[v]) for v in ids])))
    v_all = {f: s for f, s in zip(ids, inputs.metres([shapely.union_all(
        [shape(f["geometry"]) for f in layers.villages["features"]
         if f["properties"]["vill_ID"] == v]) for v in ids]))}
    for uid, v in extra:
        assert w_shape[uid].intersection(v_all[v]).area < .5

    split, worst = [], 0
    for (uid, v), p in ours.items():
        # Theirs is rounded to the nearest 0.01, and has areas in degrees.
        off = theirs[uid, v] - exact[uid, v]
        assert p == int(100 * exact[uid, v] + 1e-9)
        if abs(off) <= .01:
            worst = max(worst, abs(off))
            continue
        assert number[v] > 1, (uid, v)
        whole = w_shape[uid]
        part = whole.intersection(v_last[v]).area / whole.area * 100
        assert abs(part - theirs[uid, v]) <= .01
        split.append(abs(off))
    assert len(split) == 6
    print(f"step 1, share of a watershed: {len(ours) - 6} of {len(ours)} "
          f"pairs within {worst:.3f} points. The other 6 are villages in "
          f"parts, where the code has the share of the last part (up to "
          f"{max(split):.1f} points off). One more pair in the code: below "
          f"half a square metre")
    print(f"    shares shown as 0% by the code: "
          f"{sum(x == 0 for x in theirs.values())}, by us below 0.01%: "
          f"{sum(p == 0 for p in ours.values())}")


# ----------------------------------------------------------- steps 2 and 3

def people(layers, t, keys):
    code = take("stats_generator/utils.py", "create_excel_for_village_boun")
    code(layers.villages, None)
    sheet = SHEETS["social_economic_indicator"]
    sheet = sheet[sheet["village_id"] != 0]
    assert sorted(sheet["village_id"]) == keys["villages"]
    extract = take("stats_generator/village_indicators.py", "extract_soc_eco")
    place = {c: i for i, c in enumerate(keys["villages"])}
    raw = defaultdict(list)
    for f in layers.villages["features"]:
        p = f["properties"]
        raw[p["vill_ID"]].append(tuple(p[k] for k in (
            "TOT_P", "P_SC", "P_ST")))
    for parts in (1, 0):
        r = results(t, parts=parts)
        different, shares = [], 0
        for _, x in sheet.iterrows():
            i = place[x["village_id"]]
            c = r["counts"][i]
            theirs = tuple(int(x[k]) for k in (
                "total_population_count", "total_SC_population_count",
                "total_ST_population_count"))
            if theirs != (c[0], c[2], c[3]):
                # The code adds the rows, and we take the largest one.
                mine = raw[x["village_id"]]
                assert parts == 0 and len(mine) > 1
                assert theirs == tuple(map(sum, zip(*mine)))
                assert (c[0], c[2], c[3]) == max(mine, key=lambda m: m[0])
                different.append(i)
                continue
            given = extract(sheet, x["village_id"])
            for p, count, key in zip(
                    r["village_shares"][i], (c[1], c[2], c[3], c[2] + c[3]),
                    ("literacy_level", "percent_sc_population",
                     "percent_st_population", "percent_sc_st_population")):
                if c[0] == 0:
                    assert p == -1 and given[key] == 0
                    continue
                exact = Fraction(100 * count, c[0])
                assert p == exact * 100 // 1 and near(exact, given[key], 4)
                shares += 1
        assert len(different) == (0 if parts else 7)
        none = sum(c[0] == 0 for c in r["counts"])
        print(f"steps 2 and 3, parts = {parts}: people, SC and ST the same "
              f"for {338 - len(different)} of 338 villages, and their "
              f"{shares} shares to 4 decimals. {none} villages have nobody")
        if different:
            print("    the 7 others are the villages with several rows, "
                  "which the code adds up")

    code = take("dpr/gen_village_report.py", "calculate_demographics")
    checked = 0
    for f in layers.villages["features"]:
        p = f["properties"]
        c = tuple(p[k] for k in ("TOT_P", "P_LIT", "P_SC", "P_ST"))
        given = code(p)
        r = results(t, villages=[1], rows=[(1, *c)], overlaps=[], works=[],
                    work_villages=[], bodies=[], body_watersheds=[],
                    body_villages=[])
        for ours, count, key in zip(
                r["village_shares"][0], c[1:],
                ("literacy_percentage", "sc_percentage", "st_percentage")):
            if c[0]:
                exact = Fraction(100 * count, c[0])
                assert ours == exact * 100 // 1 and near(exact, given[key], 2)
            else:
                assert ours == -1 and given[key] == 0
            checked += 1
    print(f"step 3, the village report: {checked} shares of 443 rows the "
          "same, rounded to the nearest. 0 there, and -1 here, if nobody "
          "lives in a row")


# ----------------------------------------------------------- steps 6 to 8

def works(layers, t, keys):
    code = take("stats_generator/utils.py", "create_excel_for_nrega_assets")
    for end in (2026, 2025, 2021):
        code(layers.works, layers.watersheds, None, None, 2005, end)
        sheet = SHEETS["nrega_annual"].set_index("mws_id")
        r = results(t, first=2005, last=end - 1)
        absent = 0
        lost = Counter()
        same = 0
        for i, uid in enumerate(keys["watersheds"]):
            if uid not in sheet.index:
                assert r["watershed_total"][i] == 0
                assert r["low"][i] == 1
                absent += 1
                continue
            for y, line in enumerate(r["watershed_works"][i], 2005):
                for k, name in NAMES.items():
                    theirs = sheet.loc[uid, f"{name}_count_{y}"]
                    if k == 2:
                        assert theirs == 0
                        lost[2] += line[2]
                    else:
                        assert theirs == line[k], (uid, y, k)
                        same += line[k]
                lost[0] += line[0]
        assert same == sheet.to_numpy().sum()
        print(f"steps 6 to 8, watersheds, range({2005}, {end}) in the code "
              f"and last = {end - 1} here: {same} works the same in every "
              f"year and category. Not in the code: {lost[2]} of category 2, "
              f"{lost[0]} of category 0, and rows for {absent} watersheds "
              "without works")
    assert sum(sum(x[-1]) for x in results(t)["watershed_works"]) == 0

    # Villages: the last year counts.
    shapes = [shape(f["geometry"]) for f in layers.villages["features"]
              if f["properties"]["vill_ID"] == 0]
    records = [f["properties"] for f in layers.works["features"]]
    held = {a for a, _ in inputs.pairs(
        shapely.points([(p["lon"], p["lat"]) for p in records]), shapes,
        "within")}
    without = [inputs.year(records[i - 1]["creation_t"]) for i in held
               if inputs.category(records[i - 1]["WorkCatego"])]
    fetch = take("stats_generator/utils.py", "fetch_village_asset_count",
                 "create_excel_village_nrega_assets")[0]
    extract = take("stats_generator/village_indicators.py", "extract_nrega")
    for last in (2025, 2020):
        fetch("", "", "", None, None, 2005, last, layers)
        sheet = SHEETS["nrega_assets_village"]
        r = results(t, last=last, shared=1, unknown=2)
        rows = sheet.set_index("vill_id")
        same = town = 0
        counts = sheet.set_index(["vill_id", "vill_name"])
        unnumbered = int(counts.loc[0].to_numpy().sum())
        assert unnumbered == sum(2005 <= y <= last for y in without)
        for i, c in enumerate(keys["villages"]):
            times = WARDS if c == TOWN else 1
            for y, line in enumerate(r["village_works"][i], 2005):
                for k, name in NAMES.items():
                    theirs = rows.loc[c, f"{name}_count_{y}"]
                    assert theirs == times * line[k], (c, y, k)
            total = r["village_total"][i]
            assert extract(sheet, c) == times * total
            if c == TOWN:
                town = total
            else:
                same += total
        print(f"steps 6 to 8, villages, {2005} to {last}, shared = 1 and "
              f"unknown = 2: {same} works the same in every village, year "
              f"and category. Town {TOWN}: {town} here, {WARDS * town} in the "
              f"code, once for each of its 32 rows. In shapes without a "
              f"number, which have no village here: {unnumbered} in the code")


# ---------------------------------------------------------------- step 9

def bodies(layers, t, keys):
    names = defaultdict(set)
    zero = []
    for f in layers.villages["features"]:
        p = f["properties"]
        if p["vill_ID"]:
            names[p["vill_ID"]].add(p["vill_name"])
        else:
            zero.append((p["vill_name"], shape(f["geometry"])))
    villages = layers.village_gdf()
    code = take("computing/surface_water_bodies/swb3_local.py",
                "add_village_name_flag",
                _load_reference=lambda *a: villages)
    gdf = gpd.GeoDataFrame.from_features(layers.bodies["features"], crs=4326)
    published = [json.loads(x) for x in gdf["intersecting_villages"]]
    out = code(gdf, village_name_field="vill_name")
    r = results(t)
    held = defaultdict(set)
    for b, v in t["body_villages"]:
        held[b - 1].add(keys["villages"][v - 1])
    unnumbered = defaultdict(set)
    a, b = shapely.STRtree([s for _, s in zero]).query(
        gdf.geometry.values, predicate="intersects")
    for x, y in zip(a, b):
        unnumbered[int(x)].add(zero[y][0])
    fewer = more = 0
    for i, listed in enumerate(out["intersecting_villages"]):
        ours = set().union(*[names[c] for c in held[i]])
        assert r["body_villages"][i] == len(held[i])
        assert set(json.loads(listed)) == ours | unnumbered[i]
        count = out["intersecting_villages_count"][i]
        fewer += len(ours) < len(held[i])
        more += len(ours | unnumbered[i]) > len(ours)
        assert (count == len(held[i])) or len(ours) < len(held[i]) \
            or unnumbered[i]
    agree = sum(set(p) == set(json.loads(x)) for p, x in
                zip(published, out["intersecting_villages"]))
    print(f"step 9, villages of a body: the names are those of our numbers "
          f"for all {len(gdf)} bodies. {fewer} touch two numbers with one "
          f"name, {more} touch a name without a number. The names of the "
          f"published layer, from another village layer, agree with those of "
          f"the code on ours for {agree}")

    uids = set(keys["watersheds"])
    of_body = defaultdict(set)
    for b, w in t["body_watersheds"]:
        of_body[b - 1].add(keys["watersheds"][w - 1])
    outside, bodies_outside, differ = set(), 0, 0
    for i, text in enumerate(gdf["mws_uid_list"]):
        theirs = set(text.split("|")) if text else set()
        outside |= theirs - uids
        bodies_outside += bool(theirs - uids)
        differ += theirs & uids != of_body[i]
        assert len(of_body[i]) == r["body_watersheds"][i]
    print(f"step 9, watersheds of a body: the same as in the published layer "
          f"for {len(gdf) - differ} of {len(gdf)}. {bodies_outside} bodies "
          f"also name {len(outside)} watersheds outside our 114")
    assert differ == 0


# ----------------------------------------------------------- steps 10 to 12

def published_points(layers):
    """Step 10 on the records that the layer has for 212 bodies."""
    fill = take("computing/surface_water_bodies/swb4_local.py",
                "_fill_missing_area")
    fields = ("water_spread_area_of_water_body",
              "storage_capacity_water_body_original",
              "max_depth_water_body_fully_filled")
    records = pd.DataFrame([[f["properties"][k] for k in fields]
                            for f in layers.bodies["features"]
                            if f["properties"]["census_id"] != "NA"],
                           columns=fields)

    def whole(text, times):
        try:
            value = Fraction(text) * times
        except (ValueError, TypeError):
            return -1
        return int(value + Fraction(1, 2))

    kinds = Counter()
    for (_, x), theirs in zip(records.iterrows(), fill(records)):
        spread, capacity, depth = (whole(x[k], n) for k, n in
                                   zip(fields, (10_000, 1, 1000)))
        area = point_area(spread, capacity, depth, 1)
        # Theirs is not rounded, and capacity can have decimals.
        assert abs((area or 0) - theirs * 10_000) <= 1, (x.tolist(), theirs)
        kinds["spread area" if spread > 0 else
              "from capacity and depth" if area else "none"] += 1
    print(f"step 10, the {len(records)} published census records: the same "
          f"area, within 1 m2: {dict(kinds)}")


def match(squares, points):
    """swb4_local.py on squares and points of a plane in UTM 43N.  A square
    is (x, y, side, area in m2), a point (x, y, spread, capacity, depth)."""
    gdf = gpd.GeoDataFrame(
        dict(UID=[str(i) for i in range(1, len(squares) + 1)],
             area_ored=[a / 10_000 for *_, a in squares]),
        geometry=[box(x, y, x + s, y + s) for x, y, s, _ in squares],
        crs=32643).to_crs(4326)

    def cell(value, by):
        return None if value == -1 else value / by

    census = gpd.GeoDataFrame({
        "unique_id": [str(i) for i in range(1, len(points) + 1)],
        "State Name": "Made Up",
        "water_spread_area_of_water_body": [cell(p[2], 10_000)
                                            for p in points],
        "storage_capacity_water_body_original": [cell(p[3], 1)
                                                 for p in points],
        "max_depth_water_body_fully_filled": [cell(p[4], 1000)
                                              for p in points]},
        geometry=[Point(p[0], p[1]) for p in points],
        crs=32643).to_crs(4326)
    code = take("computing/surface_water_bodies/swb4_local.py",
                "waterbody_wbc_intersection_local", "_load_census_points",
                "_fill_missing_area", "_normalize_state",
                read_vector_in_bounds=lambda *a: census,
                _padded_bounds=lambda *a: None)[0]
    out = code(gdf, "Made Up")
    return [0 if x == "NA" else int(x) for x in out["census_id"]]


def reach(square, point):
    """Distance of a point from a square."""
    x, y, s, _ = square
    return np.hypot(max(x - point[0], 0, point[0] - x - s),
                    max(y - point[1], 0, point[1] - y - s))


def made_up(t):
    """2,000 groups of 1 to 4 bodies and 1 to 6 points, 2 km apart."""
    rng = random.Random(4)
    squares, points, pairs, groups = [], [], [], []
    while len(groups) < 2000:
        g = len(groups)
        x0, y0 = 200_000 + 2000 * (g % 50), 1_490_000 + 2000 * (g // 50)
        mine = [(x0 + rng.uniform(0, 200), y0 + rng.uniform(0, 200),
                 rng.uniform(10, 80), rng.randint(1000, 60_000))
                for _ in range(rng.randint(1, 4))]
        given = []
        for _ in range(rng.randint(1, 6)):
            # A third of the points have no area, or one from the capacity.
            kind = rng.randrange(6)
            spread = rng.randint(1000, 60_000) if kind < 4 else \
                rng.choice((-1, 0))
            capacity, depth = (rng.randint(1000, 90_000),
                               rng.randint(1000, 5000)) if kind == 4 else \
                rng.choice(((-1, -1), (0, 2000), (50, -1), (50, 0)))
            given.append((x0 + rng.uniform(-100, 300),
                          y0 + rng.uniform(-100, 300),
                          spread, capacity, depth))
        # The code has a circle of straight pieces, and our whole numbers
        # cannot tell differences of less than 1 m2: leave both out.
        far = [reach(s, p) for s in mine for p in given]
        if any(88 < f < 92 for f in far):
            continue
        near_by = [[s[3] for s in mine if reach(s, p) <= 90] for p in given]
        areas = [point_area(*p[2:], 1) or 0 for p in given]
        off = [abs(a - b) for a, m in zip(areas, near_by) for b in m]
        off.sort()
        if any(b - a < 3 for a, b in zip(off, off[1:])):
            continue
        for i, p in enumerate(given, len(points) + 1):
            pairs += [(i, j) for j, s in enumerate(mine, len(squares) + 1)
                      if reach(s, p) <= 90]
        squares += mine
        points += given
        groups.append(1)
    theirs = match(squares, points)
    empty = dict(works=[], work_villages=[], body_watersheds=[],
                 body_villages=[])
    d = empty | dict(bodies=[s[3] for s in squares],
                     points=[p[2:] for p in points], near=pairs)
    r = results(t, **d)
    assert theirs == r["body_point"]
    without = sum(point_area(*p[2:], 1) is None and b > 0
                  for p, b in zip(points, r["point_body"]))
    print(f"steps 10 to 12, {len(points)} made-up points and {len(squares)} "
          f"bodies: the same point for every body. "
          f"{sum(b > 0 for b in theirs)} bodies have a point, "
          f"{sum(b > 0 for b in r['point_body'])} points chose a body, "
          f"{without} of them without an area")
    for name, change in (("noarea = 1", dict(noarea=1)),
                         ("keep = 1", dict(keep=1)),
                         ("unit = 1000", dict(unit=1000))):
        other = results(t, **d, **change)["body_point"]
        changed = sum(a != b for a, b in zip(other, theirs))
        assert changed
        print(f"    with {name} {changed} bodies have another point")


def ties(t):
    """Equal areas: the code follows the order of its tables."""
    x, y = 200_000, 1_490_000
    squares = [(x + 60 * i, y, 40, 10_000) for i in range(2)]
    points = [(x + 50, y + 20, 20_000, -1, -1)]
    first = match(squares, points)
    points = [(x + 20, y + 20 + i, 12_000, -1, -1) for i in range(2)]
    second = match(squares[:1], points)
    print(f"ties: a point between two equal bodies goes to {first} in the "
          f"code and to the first here. Of two equal points a body keeps "
          f"{second} in the code and 1 here")


def main():
    layers = Layers()
    t = read(inputs.DATA / "chintamani.txt")
    keys = json.loads((inputs.DATA / "keys.json").read_text())
    overlaps(layers, t, keys)
    people(layers, t, keys)
    works(layers, t, keys)
    bodies(layers, t, keys)
    published_points(layers)
    made_up(t)
    ties(t)


if __name__ == "__main__":
    main()
