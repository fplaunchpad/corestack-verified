"""Makes the real input for Chintamani from the downloaded layers.

    python inputs.py          (needs geopandas and shapely)

Writes, to the git-ignored folder native/build/villages-data:
    chintamani.txt   the tables, in the format of README.md
    keys.json        the identifiers of watersheds, villages and water bodies,
                     in the order of their numbers

From the layer of works it keeps a region, a year and a category for each
record, and no other field and no coordinate."""
import json
import os
import re
from pathlib import Path

import geopandas as gpd
import numpy as np
import shapely
from shapely.geometry import shape

from second import run, write

# breaks.py runs copies of these programs, and says where the data is.
ROOT = Path(os.environ.get("VILLAGES_ROOT",
                           Path(__file__).resolve().parents[2]))
BUILD = ROOT / "native/build"
DATA = Path(os.environ.get("VILLAGES_DATA", BUILD / "villages-data"))
WATERSHEDS = BUILD / "india/watersheds.json"
VILLAGES = BUILD / "pipelines/C/panchayat_boundaries.chik_ballapur_chintamani.json"
WORKS = BUILD / "pipelines/C/nrega_assets.chik_ballapur_chintamani.json"
BODIES = BUILD / ("pipelines/A/"
                  "swb.surface_waterbodies_chik_ballapur_chintamani.json")

CATEGORY = {
    "SWC - Landscape level impact": 1,
    "Agri Impact - HH, Community": 2,
    "Plantation": 3,
    "Irrigation - Site level impact": 4,
    "Irrigation Site level - Non RWH": 5,
    "Household Livelihood": 6,
    "Others - HH, Community": 7,
}
MONTHS = "jan feb mar apr may jun jul aug sep oct nov dec".split()
DAYS = (31, 29, 31, 30, 31, 30, 31, 31, 30, 31, 30, 31)
CLOCK = r" (\d\d):(\d\d):(\d\d)(?:\.\d{0,6})?"

# Arguments of the file.  2005 to 2025 are the years of the trial.
ARGUMENTS = dict(slack=100, parts=0, carry=0, first=2005, last=2025,
                 unknown=0, shared=0, have=1, least=100, unit=1, noarea=0,
                 keep=0)


def features(path):
    with open(path) as f:
        return json.load(f)["features"]


def category(text):
    return CATEGORY.get(" ".join((text or "").split()), 0)


def year(text):
    """The calendar year of a date, or -1 if it cannot be read."""
    text = (text or "").strip()
    if m := re.fullmatch(r"(\d{4})-(\d\d)-(\d\d)" + CLOCK, text):
        y, month, day = int(m[1]), int(m[2]), int(m[3])
        clock = m.groups()[3:]
    elif m := re.fullmatch(r"(\d\d)-([A-Za-z]{3})-(\d\d)" + CLOCK, text):
        if m[2].lower() not in MONTHS:
            return -1
        y, month, day = 2000 + int(m[3]), MONTHS.index(m[2].lower()) + 1, \
            int(m[1])
        clock = m.groups()[3:]
    else:
        return -1
    hour, minute, second = map(int, clock)
    leap = y % 4 == 0 and (y % 100 != 0 or y % 400 == 0)
    if not (1 <= month <= 12 and 1 <= day <= DAYS[month - 1]
            and (leap or (month, day) != (2, 29))
            and hour < 24 and minute < 60 and second < 60
            and 1900 <= y <= 2200):
        return -1
    return y


def metres(shapes):
    """The shapes in metres, UTM 43N."""
    return gpd.GeoSeries(shapes, crs=4326).to_crs(32643)


def whole(areas):
    return [int(a) for a in np.floor(np.asarray(areas) + 0.5)]


def pairs(left, right, predicate):
    """1-based pairs (left, right) in strict order."""
    tree = shapely.STRtree(right)
    a, b = tree.query(left, predicate=predicate)
    return sorted((int(x) + 1, int(y) + 1) for x, y in zip(a, b))


def make():
    watersheds = features(WATERSHEDS)
    uids = [f["properties"]["uid"] for f in watersheds]
    w_shape = [shape(f["geometry"]) for f in watersheds]

    parts = features(VILLAGES)
    census = sorted({f["properties"]["vill_ID"] for f in parts} - {0})
    number = {c: i for i, c in enumerate(census, 1)} | {0: 0}
    rows = [tuple([number[p["vill_ID"]]]
                  + [int(p[k]) for k in ("TOT_P", "P_LIT", "P_SC", "P_ST")])
            for p in (f["properties"] for f in parts)]
    v_shape = [shapely.union_all([shape(f["geometry"]) for f in parts
                                  if f["properties"]["vill_ID"] == c])
               for c in census]

    w_metric = metres(w_shape)
    v_metric = metres(v_shape)
    overlaps = []
    for w, v in pairs(list(w_metric), list(v_metric), "intersects"):
        area = whole([w_metric[w - 1].intersection(v_metric[v - 1]).area])[0]
        if area:
            overlaps.append((w, v, area))

    records = [f["properties"] for f in features(WORKS)]
    points = shapely.points([(p["lon"], p["lat"]) for p in records])
    in_watershed = pairs(points, w_shape, "within")
    first = {}
    for work, w in in_watershed:
        first.setdefault(work, w)
    assert len(first) == len(in_watershed), "a work in two watersheds"
    works = [(first.get(i, 0), year(p["creation_t"]), category(p["WorkCatego"]))
             for i, p in enumerate(records, 1)]

    bodies = features(BODIES)
    b_shape = [shape(f["geometry"]) for f in bodies]
    assert len({f["properties"]["wb_id"] for f in bodies}) == len(bodies)

    tables = ARGUMENTS | dict(
        watersheds=whole(w_metric.area), villages=whole(v_metric.area),
        rows=rows, overlaps=overlaps, works=works,
        work_villages=pairs(points, v_shape, "within"),
        bodies=whole(metres(b_shape).area),
        body_watersheds=pairs(b_shape, w_shape, "intersects"),
        body_villages=pairs(b_shape, v_shape, "intersects"),
        points=[], near=[])
    keys = dict(watersheds=uids, villages=census,
                bodies=[f["properties"]["wb_id"] for f in bodies])
    return tables, keys


if __name__ == "__main__":
    tables, keys = make()
    DATA.mkdir(exist_ok=True)
    write(tables, DATA / "chintamani.txt")
    (DATA / "keys.json").write_text(json.dumps(keys))
    for name in list(tables)[len(ARGUMENTS):]:
        print(f"{name:16} {len(tables[name]):7}")
    status, reason, _ = run(tables)
    print("status", status, reason)
    assert status == 0
