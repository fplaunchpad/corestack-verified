"""Sections 2 to 7 of rule_2.md in exact numbers. Slow and close to the words."""
from fractions import Fraction as F
from rule_1 import near, steep, M
SECTORS = ["north", "north-east", "east", "south-east", "south", "south-west", "west", "north-west"]


def sector(x, y):
    """x to the east and y to the north, downhill. 0 to 7, or -1 for flat"""
    if x == 0 and y == 0: return -1
    a, b = abs(x), abs(y)
    if a < b and (a + b) ** 2 < 2 * b * b: return 0 if y > 0 else 4
    if b < a and (a + b) ** 2 < 2 * a * a: return 2 if x > 0 else 6
    return {(True, True): 1, (True, False): 3, (False, False): 5, (False, True): 7}[(x > 0, y > 0)]


def aspects(h, east, south):
    return [M if M in (gx, gy) else sector(-gx, gy) for gx, gy in steep(h, east, south)]


def angle(x, y):
    """thousandths of a degree, clockwise from north. In 64-bit numbers: a check, and it stops near a half"""
    from math import atan2, degrees, floor
    if x == 0 and y == 0: return -1
    v = degrees(atan2(x, y)) * 1000 % 360000
    assert abs(v % 1 - .5) > 1e-6
    return floor(v + .5) % 360000


def known(vals, zero):
    return [(v, w) for v, w in vals if v is not M and not (zero == "missing" and v == 0)]


def summary(vals, zero="value"):
    k = known(vals, zero); W, S = sum(w for _, w in vals), sum(w for _, w in k)
    return {"count": len(k), "known": near(F(10 ** 6 * S, W)) if W else M,
            "mean": near(F(sum(v * w for v, w in k), 100 * S)) if k else M,
            "least": min(v for v, _ in k) if k else M}


def percentile(vals, p, zero="value"):
    v = sorted(x for x, _ in known(vals, zero))
    if not v: return M
    q, r = divmod((len(v) - 1) * p, 100)
    return near(F(v[q] * 100 + (r * (v[q + 1] - v[q]) if r else 0), 10_000))


def most(vals, table, zero="missing", listed="before"):
    s = {}
    for v, w in known(vals, zero):
        if listed == "after" or v in table: s[v] = s.get(v, 0) + w
    if not s: return M
    c = min(s, key=lambda k: (-s[k], k))
    return c if c in table else M


WATER = {1: 150, 2: 125, 3: 100, 4: 75, 5: 50, 6: 15, 7: 0}
TOP = {1: "Coarse", 2: "Medium", 3: "Fine"}
SUB = dict(enumerate(["Clay (heavy)", "Silty clay", "Clay", "Silty clay loam", "Clay loam", "Silt", "Silt loam", "Sandy clay",
                      "Loam", "Sandy clay loam", "Sandy loam", "Loamy sand", "Sand"], 1))
_D = ["Excessively drained", "Somewhat excessively drained", "Well drained", "Moderately well drained", "Imperfectly drained",
      "Poorly drained", "Very poorly drained"]
DRAIN = {"from0": dict(enumerate(_D)), "from1": dict(enumerate(_D, 1)), "turned": dict(enumerate(_D[::-1], 1))}


def direction(dirs):
    """dirs: (sector or -1 or missing, weight)"""
    k = [(d, w) for d, w in dirs if d is not M]
    if not k: return M
    s = [sum(w for d, w in k if d == i) for i in range(8)]
    return -1 if max(s) == 0 else s.index(max(s))


NAMES = {"topsoil": {v: [k] for k, v in TOP.items()}, "subsoil": {v: [k] for k, v in SUB.items()},
         "water": {str(v): [k] for k, v in WATER.items()},
         "land": {"Forest": [6], "Grassland": [12], "Flooded vegetation": [6], "Cropland": [5, 8, 9, 10, 11], "Shrub and scrub": [12],
                  "Bare ground": [7], "Snow and ice": []},
         "aspect": {n: [i] for i, n in enumerate(["North", "Northeast", "East", "Southeast", "South", "Southwest", "West", "Northwest"])}}


def profile(variable, text, drains="from0"):
    if variable == "drainage": t = {v: [k] for k, v in DRAIN[drains].items()}
    elif variable in NAMES: t = NAMES[variable]
    else: return "Variable"
    names = [n for n in (x.strip(" ") for x in text.split(",")) if n]
    if not names: return "Empty"
    for i, n in enumerate(names, 1):
        if n not in t: return ("Name", i)
    on = {c for n in names for c in t[n]}
    return [(c, int(c in on)) for c in sorted({c for v in t.values() for c in v})]
