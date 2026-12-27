"""Checks native/build/villages-data/chintamani.txt against the raw layers with
numpy only: no geopandas, no shapely, and nothing from inputs.py.

    python check_inputs.py

Own code here: the map projection (series of Krueger), areas by the shoelace
formula, areas of overlap by lines one metre apart (ten to a metre where these differ by more
than 25 m2), points in polygons by counting crossings, and touching shapes by
exact signs of turns."""
import json
import math
import os
import re
from collections import Counter
from fractions import Fraction
from pathlib import Path

import numpy as np

BUILD = Path(os.environ.get("VILLAGES_ROOT", Path(__file__).resolve()
                            .parents[2])) / "native/build"
DATA = Path(os.environ.get("VILLAGES_DATA", BUILD / "villages-data"))
WIDTH = (("watersheds", 1), ("villages", 1), ("rows", 5), ("overlaps", 3),
         ("works", 3), ("work_villages", 2), ("bodies", 1),
         ("body_watersheds", 2), ("body_villages", 2), ("points", 3),
         ("near", 2))
COARSE, FINE = 1.0, 0.1       # metres between two lines


def load(path):
    return json.load(open(path))["features"]


def tables():
    lines = (DATA / "chintamani.txt").read_text().split("\n")
    assert len(lines[0].split()) == 12
    at, result = 1, {}
    for name, width in WIDTH:
        n = int(lines[at])
        body = [tuple(map(int, x.split())) for x in lines[at + 1:at + 1 + n]]
        assert all(len(x) == width for x in body), name
        result[name] = body
        at += n + 1
    assert lines[at:] == [""]
    return result


def utm(lon, lat):
    """East and north in zone 43 on WGS84, in metres."""
    a, f = 6378137.0, 1 / 298.257223563
    n = f / (2 - f)
    big = a / (1 + n) * (1 + n**2 / 4 + n**4 / 64)
    alpha = (n / 2 - 2 * n**2 / 3 + 5 * n**3 / 16,
             13 * n**2 / 48 - 3 * n**3 / 5, 61 * n**3 / 240)
    phi, lam = np.radians(lat), np.radians(np.asarray(lon) - 75)
    e = 2 * math.sqrt(n) / (1 + n)
    t = np.sinh(np.arctanh(np.sin(phi)) - e * np.arctanh(e * np.sin(phi)))
    xi = np.arctan2(t, np.cos(lam))
    eta = np.arctanh(np.sin(lam) / np.sqrt(1 + t * t))
    x, y = eta.copy(), xi.copy()
    for k, c in enumerate(alpha, 1):
        x += c * np.cos(2 * k * xi) * np.sinh(2 * k * eta)
        y += c * np.sin(2 * k * xi) * np.cosh(2 * k * eta)
    return 500000 + 0.9996 * big * x, 0.9996 * big * y


def rings(geometry):
    """All rings of a shape, holes too, as arrays of (lon, lat)."""
    polygons = [geometry["coordinates"]] if geometry["type"] == "Polygon" \
        else geometry["coordinates"]
    return [[np.array(r)[:, :2] for r in p] for p in polygons]


def edges(part):
    """(n, 4): x1, y1, x2, y2 of every edge of one feature."""
    return np.vstack([np.hstack([r[:-1], r[1:]]) for p in part for r in p])


def metric(part):
    return [[np.column_stack(utm(r[:, 0], r[:, 1])) for r in p] for p in part]


def shoelace(part):
    total = 0.0
    for p in part:
        for k, r in enumerate(p):
            q = r - r[0]
            area = abs(np.sum(q[:-1, 0] * q[1:, 1] - q[1:, 0] * q[:-1, 1])) / 2
            total += -area if k else area
    return total


def spans(e, step=COARSE):
    """For each line y = (k + 1/2) step: the sorted crossings, as {k: xs}."""
    lines, xs = [], []
    low, high = np.minimum(e[:, 1], e[:, 3]), np.maximum(e[:, 1], e[:, 3])
    first = np.ceil(low / step - 0.5).astype(int)
    last = np.ceil(high / step - 0.5).astype(int)      # low <= y < high
    for (x1, y1, x2, y2), a, b in zip(e, first, last):
        if b > a:
            k = np.arange(a, b)
            y = (k + 0.5) * step
            lines.append(k)
            xs.append(x1 + (y - y1) * (x2 - x1) / (y2 - y1))
    k, x = np.concatenate(lines), np.concatenate(xs)
    order = np.lexsort((x, k))
    k, x = k[order], x[order]
    where = np.flatnonzero(np.diff(k)) + 1
    return {int(g[0]): h for g, h in zip(np.split(k, where),
                                         np.split(x, where))}


def merge(several):
    """Spans of a village from those of its parts, each place once."""
    if len(several) == 1:
        return several[0]
    result = {}
    for k in set().union(*several):
        got = sorted((s[k][i], s[k][i + 1]) for s in several if k in s
                     for i in range(0, len(s[k]), 2))
        out = []
        for a, b in got:
            if out and a <= out[-1]:
                out[-1] = max(out[-1], b)
            else:
                out += [a, b]
        result[k] = np.array(out)
    return result


def common(a, b, step=COARSE):
    """Area that two sets of spans have in common."""
    total = 0.0
    for k in a.keys() & b.keys():
        p, q = a[k], b[k]
        low = np.maximum(p[::2, None], q[None, ::2])
        high = np.minimum(p[1::2, None], q[None, 1::2])
        total += np.maximum(high - low, 0).sum()
    return total * step


def inside(px, py, e):
    """Which points lie in the shape with the edges e, by crossings."""
    result = np.zeros(len(px), bool)
    for x1, y1, x2, y2 in e:
        hit = (y1 > py) != (y2 > py)
        if hit.any():
            at = np.flatnonzero(hit)
            x = x1 + (py[at] - y1) * (x2 - x1) / (y2 - y1)
            result[at] ^= px[at] < x
    return result


def box(e):
    return (min(e[:, 0].min(), e[:, 2].min()),
            min(e[:, 1].min(), e[:, 3].min()),
            max(e[:, 0].max(), e[:, 2].max()),
            max(e[:, 1].max(), e[:, 3].max()))


def turn(a, b, c):
    """The sign of the turn a, b, c: exact."""
    left = (b[0] - a[0]) * (c[1] - a[1])
    right = (b[1] - a[1]) * (c[0] - a[0])
    if abs(left - right) > 1e-12 * (abs(left) + abs(right)) + 1e-24:
        return 1 if left > right else -1
    a, b, c = ([Fraction(float(v)) for v in p] for p in (a, b, c))
    value = (b[0] - a[0]) * (c[1] - a[1]) - (b[1] - a[1]) * (c[0] - a[0])
    return (value > 0) - (value < 0)


def cross(p, q):
    """Two edges whose boxes meet: do they have a point in common?"""
    a, b, c, d = p[:2], p[2:], q[:2], q[2:]
    return turn(a, b, c) * turn(a, b, d) <= 0 \
        and turn(c, d, a) * turn(c, d, b) <= 0


def touch(e, f, starts_e, starts_f):
    """Two shapes with edges e and f: do they have a point in common?  If no
    edges meet, one point of each separate polygon decides."""
    A, B = box(e), box(f)
    if A[0] > B[2] or B[0] > A[2] or A[1] > B[3] or B[1] > A[3]:
        return False
    lo = lambda m, i: np.minimum(m[:, i], m[:, i + 2])
    hi = lambda m, i: np.maximum(m[:, i], m[:, i + 2])
    f_near = f[(lo(f, 0) <= A[2]) & (hi(f, 0) >= A[0])
               & (lo(f, 1) <= A[3]) & (hi(f, 1) >= A[1])]
    meet = np.ones((len(e), len(f_near)), bool)
    for i in (0, 1):
        meet &= lo(e, i)[:, None] <= hi(f_near, i)[None]
        meet &= hi(e, i)[:, None] >= lo(f_near, i)[None]
    for i, j in zip(*np.nonzero(meet)):
        if cross(e[i], f_near[j]):
            return True
    return bool(inside(*starts_e.T, f).any() or inside(*starts_f.T, e).any())


NAMES = {"SWC": 1, "Agri": 2, "Plantation": 3, "Irrigation -": 4,
         "Irrigation Site": 5, "Household": 6, "Others": 7}


def main():
    t = tables()
    keys = json.loads((DATA / "keys.json").read_text())
    w = load(BUILD / "india/watersheds.json")
    v = load(BUILD / "pipelines/C/panchayat_boundaries."
             "chik_ballapur_chintamani.json")
    b = load(BUILD / "pipelines/A/swb.surface_waterbodies_chik_ballapur_"
             "chintamani.json")
    n = load(BUILD / "pipelines/C/nrega_assets.chik_ballapur_chintamani.json")

    # Identifiers and rows.
    assert keys["watersheds"] == [f["properties"]["uid"] for f in w]
    assert len(set(keys["watersheds"])) == len(w) == 114
    assert keys["bodies"] == [f["properties"]["wb_id"] for f in b]
    villages = keys["villages"]
    assert villages == sorted(set(villages)) and 0 not in villages
    fields = ("vill_ID", "TOT_P", "P_LIT", "P_SC", "P_ST")
    raw = Counter(tuple(f["properties"][k] for k in fields) for f in v)
    ours = Counter((villages[r[0] - 1] if r[0] else 0, *r[1:])
                   for r in t["rows"])
    assert raw == ours
    print(f"rows of villages: {len(t['rows'])}, the same as in the layer")

    # Areas.
    w_deg = [rings(f["geometry"]) for f in w]
    b_deg = [rings(f["geometry"]) for f in b]
    parts = [[rings(f["geometry"]) for f in v
              if f["properties"]["vill_ID"] == c] for c in villages]
    worst = max(abs(shoelace(metric(p)) - a)
                for p, (a,) in zip(w_deg + b_deg, t["watersheds"]
                                   + t["bodies"]))
    print(f"areas of watersheds and water bodies: within {worst:.2f} m2")
    assert worst <= 0.51
    w_spans = [spans(edges(metric(p))) for p in w_deg]
    v_spans = [merge([spans(edges(metric(p))) for p in several])
               for several in parts]
    single = max(abs(shoelace(metric(p[0])) - a)
                 for p, (a,) in zip(parts, t["villages"]) if len(p) == 1)
    print(f"areas of villages with one row: within {single:.2f} m2")
    assert single <= 0.51
    relative = max(abs(common(s, s) - a) / a
                   for p, s, (a,) in zip(parts, v_spans, t["villages"])
                   if len(p) > 1)
    print(f"areas of villages with several rows: within {relative:.5%}")
    assert relative < 1e-4

    # Works: region, year and category.
    lon = np.array([f["properties"]["lon"] for f in n])
    lat = np.array([f["properties"]["lat"] for f in n])
    region = np.zeros(len(n), int)
    for i, p in enumerate(w_deg, 1):
        hit = inside(lon, lat, edges(p))
        assert not region[hit].any()
        region[hit] = i
    years = []
    for f in n:
        text = f["properties"]["creation_t"]
        years.append(int(text[:4]) if re.match(r"\d{4}-", text)
                     else 2000 + int(text.split()[0].split("-")[2]))
    kinds = []
    for f in n:
        text = f["properties"]["WorkCatego"] or ""
        kinds.append(next((c for s, c in NAMES.items() if text.startswith(s)),
                          0))
    assert t["works"] == list(zip(region.tolist(), years, kinds))
    held = [(int(k) + 1, j) for j, several in enumerate(parts, 1)
            for k in np.flatnonzero(np.any(
                [inside(lon, lat, edges(p)) for p in several], axis=0))]
    assert sorted(held) == t["work_villages"]
    print(f"works: {len(n)} with the same watershed, year and category, "
          f"{len(held)} pairs with villages")

    # Water bodies that touch a region.
    def ready(p):
        return edges(p), np.array([polygon[0][0] for polygon in p])

    b_ready = [ready(p) for p in b_deg]
    for name, shapes in (("body_watersheds", [[p] for p in w_deg]),
                         ("body_villages", parts)):
        shapes = [[ready(p) for p in several] for several in shapes]
        found = [(i, j) for i, (e, p) in enumerate(b_ready, 1)
                 for j, several in enumerate(shapes, 1)
                 if any(touch(e, f, p, q) for f, q in several)]
        assert found == t[name], (name, set(found) ^ set(t[name]))
        print(f"{name}: {len(found)} pairs, the same")
    assert not t["points"] and not t["near"]

    # Overlaps, for all pairs.
    listed = {(i, j): a for i, j, a in t["overlaps"]}
    again, worst, extra = [], 0, 0
    for i, s in enumerate(w_spans, 1):
        for j, q in enumerate(v_spans, 1):
            if min(s) > max(q) or min(q) > max(s):
                assert (i, j) not in listed
                continue
            area = common(s, q)
            if (i, j) not in listed:
                extra = max(extra, area)
            elif abs(area - listed[i, j]) > 25:
                again.append((i, j))
            else:
                worst = max(worst, abs(area - listed[i, j]))
    fine = 0
    for i, j in again:
        s = spans(edges(metric(w_deg[i - 1])), FINE)
        q = merge([spans(edges(metric(p)), FINE) for p in parts[j - 1]])
        fine = max(fine, abs(common(s, q, FINE) - listed[i, j]))
    print(f"overlaps: {len(listed) - len(again)} pairs within {worst:.1f} m2 "
          f"by lines 1 m apart, {len(again)} within {fine:.1f} m2 by lines "
          f"10 cm apart, at most {extra:.2f} m2 in any other pair")
    assert fine < 3 and extra < 0.5


if __name__ == "__main__":
    main()
