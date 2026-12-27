"""Pipeline B in exact whole numbers, written from experiments/pipelines/B/rule.md.

usage: second.py            the worked examples of the rule
       second.py FILE       the results for the watersheds of FILE, one line each

indicators(watershed, args) gives the 22 results for one watershed, or raises Refused.
A watershed is a dict with n, the yearly lists, farmland, ndvi and season. An onset is M or (month, day).

FILE holds whole numbers in decimal, separated by spaces or line ends. A list is its length and then
its entries. The file starts with the number of watersheds, and each watershed is
    least drop crit level weeks sure peak by dates
    n
    the lists rain, kharif, runoff, storage, intensity, one, two, three
    farmland
    the number of years with labels, and for each the list of its labels
    the lists spell, onset, ndvi, season
An onset is 100 x month + day. A missing value is -1000000000000.
A line of output is the 22 results in the order of RESULTS, or the word refused.
"""
import sys
from bisect import bisect_left, insort
from math import lcm

M = -1_000_000_000_000
DAYS = {1: 31, 2: 28, 3: 31, 4: 30, 5: 31, 6: 30, 7: 31, 8: 31, 9: 30, 10: 31, 11: 30, 12: 31}

DEFAULTS = {"least": 1, "drop": 3, "crit": 384_145_882, "level": 0, "weeks": 5, "sure": 0, "peak": 0, "by": 0,
            "dates": 20}
ARG_RANGE = {"least": (1, 100), "drop": (0, 99), "crit": (0, 10**9), "level": (0, 1), "weeks": (1, 53),
             "sure": (0, 1), "peak": (0, 1), "by": (0, 1), "dates": (1, 27)}
YEARLY = {"rain": (0, 10**8), "kharif": (0, 10**8), "runoff": (0, 10**8), "storage": (-10**8, 10**8),
          "intensity": (0, 30_000), "one": (0, 10**14), "two": (0, 10**14), "three": (0, 10**14),
          "spell": (0, 53)}
LISTS = [k for k in YEARLY if k != "spell"]
RESULTS = ["rain_mean", "runoff_mean", "storage_mean", "intensity_mean", "rain_trend", "intensity_trend",
           "intensity_slope", "ground_trend", "kharif_share", "one_share", "two_share", "three_share",
           "drought_category", "drought_weeks", "spell_mean", "spell_max", "onset_range", "onset_first",
           "onset_last", "ndvi_mean", "ndvi_trend", "ndvi_slope"]


class Refused(Exception):
    pass


def R(a, b):
    """a / b to the nearest whole number, a half up."""
    assert b > 0
    return (2 * a + b) // (2 * b)


def present(x):
    return [v for v in x if v != M]


def mean(x, least):
    v = present(x)
    return R(sum(v), len(v)) if v and len(v) >= least else M


def S_and_V(v):
    """The score of Mann and Kendall and 18 times its variance, for values without a gap."""
    c, S, before, groups = len(v), 0, [], {}
    for x in v:
        lower = bisect_left(before, x)
        equal = groups.get(x, 0)
        S += lower - (len(before) - lower - equal)
        insort(before, x)
        groups[x] = equal + 1
    return S, c * (c - 1) * (2 * c + 5) - sum(t * (t - 1) * (2 * t + 5) for t in groups.values())


def trend(x, crit=DEFAULTS["crit"]):
    v = present(x)
    if len(v) < 5:
        return M
    S, V = S_and_V(v)
    if S == 0 or 18 * (abs(S) - 1) ** 2 * 10**8 <= crit * V:
        return 0
    return 1 if S > 0 else -1


def slope(x):
    at = [(p, v) for p, v in enumerate(x) if v != M]
    if len(at) < 2:
        return M
    common = lcm(*range(1, at[-1][0] - at[0][0] + 1))
    part = [0] + [common // d for d in range(1, at[-1][0] - at[0][0] + 1)]
    q = sorted((b - a) * part[j - i] for k, (i, a) in enumerate(at) for j, b in at[k + 1:])
    m = len(q)
    return R(100 * (q[(m - 1) // 2] + q[m // 2]), 2 * common)


def running_total(x):
    out, total = [], 0
    for v in x:
        total = M if M in (v, total) else total + v
        out.append(total)
    return out


def day_number(onset):
    month, day = onset
    return sum(DAYS[k] for k in range(1, month)) + day


def whole(v):
    return type(v) is int


def check(w, a):
    if set(a) != set(ARG_RANGE):
        raise Refused("arguments: names")
    for name, (low, high) in ARG_RANGE.items():
        if not whole(a[name]) or not low <= a[name] <= high:
            raise Refused(f"argument {name}: range")
    n = w["n"]
    if not whole(n) or not 1 <= n <= 100:
        raise Refused("n: range")
    for name, (low, high) in YEARLY.items():
        if len(w[name]) != n:
            raise Refused(f"{name}: length")
        if any(not whole(v) or v != M and not low <= v <= high for v in w[name]):
            raise Refused(f"{name}: range")
    if not whole(w["farmland"]) or w["farmland"] != M and not 0 <= w["farmland"] <= 10**14:
        raise Refused("farmland: range")
    if len(w["labels"]) != n:
        raise Refused("labels: length")
    if any(len(year) > 53 for year in w["labels"]):
        raise Refused("labels: more than 53 weeks")
    if any(not whole(v) for year in w["labels"] for v in year):
        raise Refused("labels: not whole")
    if len(w["onset"]) != n:
        raise Refused("onset: length")
    for onset in w["onset"]:
        if onset != M and not (3 <= onset[0] <= 12 and 1 <= onset[1] <= DAYS[onset[0]]):
            raise Refused("onset: not a day")
    k = len(w["ndvi"])
    if k > 260:
        raise Refused("ndvi: more than 260 dates")
    if len(w["season"]) != k:
        raise Refused("season: length")
    if any(not whole(v) or v != M and not -10**6 <= v <= 10**6 for v in w["ndvi"]):
        raise Refused("ndvi: range")
    if any(not whole(s) or not 1 <= s <= n for s in w["season"]):
        raise Refused("season: range")
    if any(s > t for s, t in zip(w["season"], w["season"][1:])):
        raise Refused("season: falls")


def share_of_rain(kharif, rain, least):
    both = [(k, r) for k, r in zip(kharif, rain) if M not in (k, r)]
    total = sum(r for _, r in both)
    return M if len(both) < least or total == 0 else R(10_000 * sum(k for k, _ in both), total)


def share_of_land(x, farmland, least):
    v = present(x)
    if len(v) < least or farmland in (M, 0):
        return M
    return R(1_000_000 * sum(v), len(v) * farmland)


def drought(labels, least, weeks, sure, peak):
    known = [(y.count(2), y.count(3)) for y in labels if y and all(v in (0, 1, 2, 3) for v in y)]
    if len(known) < least:
        return M, M
    d = sum(m + s >= weeks for m, s in known)
    category = min(2, d)
    if sure and category != min(2, d + len(labels) - len(known)):
        category = M
    if peak:
        return category, max(m + s for m, s in known)
    return category, max(m for m, _ in known) + max(s for _, s in known)


def yearly_ndvi(n, ndvi, season, dates):
    years = [[] for _ in range(n)]
    for v, s in zip(ndvi, season):
        years[s - 1].append(v)
    return [mean(y, dates) for y in years]


def indicators(w, args=None):
    a = {**DEFAULTS, **(args or {})}
    check(w, a)
    least, crit, n = a["least"], a["crit"], w["n"]
    r = {f"{name}_mean": mean(w[name], least) for name in ("rain", "runoff", "storage", "intensity")}
    r["rain_trend"] = trend(w["rain"], crit)
    first = w["intensity"][:max(0, n - a["drop"])]
    r["intensity_trend"], r["intensity_slope"] = trend(first, crit), slope(first)
    r["ground_trend"] = trend(running_total(w["storage"]) if a["level"] else w["storage"], crit)
    r["kharif_share"] = share_of_rain(w["kharif"], w["rain"], least)
    for name in ("one", "two", "three"):
        r[f"{name}_share"] = share_of_land(w[name], w["farmland"], least)
    r["drought_category"], r["drought_weeks"] = drought(w["labels"], least, a["weeks"], a["sure"], a["peak"])
    spell = present(w["spell"])
    enough = len(spell) >= least
    r["spell_mean"] = R(10_000 * sum(spell), len(spell)) if enough else M
    r["spell_max"] = max(spell) if enough else M
    onset = sorted((day_number(o), 100 * o[0] + o[1]) for o in w["onset"] if o != M)
    if len(onset) < least:
        r["onset_range"] = r["onset_first"] = r["onset_last"] = M
    else:
        r["onset_range"] = onset[-1][0] - onset[0][0]
        r["onset_first"], r["onset_last"] = onset[0][1], onset[-1][1]
    r["ndvi_mean"] = mean(w["ndvi"], 1)
    x = yearly_ndvi(n, w["ndvi"], w["season"], a["dates"]) if a["by"] else w["ndvi"]
    r["ndvi_trend"], r["ndvi_slope"] = trend(x, crit), slope(x)
    assert list(r) == RESULTS
    return r


def as_text(w, a):
    """One watershed in the format of FILE."""
    line = lambda v: " ".join(map(str, [len(v), *v]))
    onset = [M if o == M else 100 * o[0] + o[1] for o in w["onset"]]
    rows = [" ".join(str(a[k]) for k in ARG_RANGE), str(w["n"])]
    rows += [line(w[k]) for k in LISTS] + [str(w["farmland"]), str(len(w["labels"]))]
    rows += [line(v) for v in [*w["labels"], w["spell"], onset, w["ndvi"], w["season"]]]
    return "\n".join(rows) + "\n"


def from_text(text):
    """The watersheds of a FILE, as pairs of a watershed and its arguments."""
    words = iter(map(int, text.split()))
    some = lambda: [next(words) for _ in range(next(words))]
    out = []
    for _ in range(next(words)):
        a = {k: next(words) for k in ARG_RANGE}
        w = {"n": next(words), **{k: some() for k in LISTS}, "farmland": next(words)}
        w["labels"] = [some() for _ in range(next(words))]
        w["spell"], onset, w["ndvi"], w["season"] = some(), some(), some(), some()
        w["onset"] = [M if o == M else divmod(o, 100) for o in onset]
        out.append((w, a))
    if next(words, None) is not None:
        raise ValueError("numbers after the last watershed")
    return out


def answer(w, a):
    try:
        return " ".join(map(str, indicators(w, a).values()))
    except Refused:
        return "refused"


def empty(n, **given):
    """A watershed of n years in which everything is missing, except what is given."""
    w = {"n": n, "farmland": M, "labels": [[] for _ in range(n)], "onset": [M] * n, "ndvi": [], "season": []}
    w.update({name: [M] * n for name in YEARLY})
    w.update(given)
    return w


def examples():
    """The worked examples of section 7 as (number, result, expected)."""
    def run(n, args=None, **given):
        return indicators(empty(n, **given), args)

    def seq(v):
        return trend(v), slope(v)

    out = []

    def is_(k, got, expected):
        out.append((k, got, expected))

    is_("R", [R(1, 2), R(7, 2), R(-7, 2), R(1, 3)], [1, 4, -3, 0])
    x = [800_000, M, 1_000_000, 900_001]
    is_(1, [run(4, rain=x)["rain_mean"], run(4, {"least": 4}, rain=x)["rain_mean"]], [900_000, M])
    is_(2, [mean(v, 1) for v in ([M, M], [], [0, 0], [3, 4], [-3, -4])], [M, M, 0, 4, -3])
    x = [1, 2, 3, 8, 4, 5, 6, 7]
    is_(3, S_and_V(x) + seq(x), (20, 1176, 1, 83))
    is_(3, [18 * (s - 1) ** 2 * 10**8 > DEFAULTS["crit"] * 1176 for s in (18, 16)], [True, False])
    x = [1, 2, 8, 3, 4, 5, 7, 6]
    is_(3, S_and_V(x) + seq(x), (16, 1176, 0, 75))
    is_(4, seq([1, 2, 3, 4]), (M, 100))
    is_(4, S_and_V([1, 2, 3, 4, 5]) + seq([1, 2, 3, 4, 5]), (10, 300, 1, 100))
    is_(4, seq([M, 1, 2, M, 3, 4, 5]), (1, 78))
    is_(5, S_and_V([1, 1, 2, 3, 4]) + (trend([1, 1, 2, 3, 4]),), (9, 282, 1))
    x = [1] * 7 + [2, 3]
    is_(6, S_and_V(x) + seq(x), (15, 858, 1, 0))
    is_(7, S_and_V([5] * 8) + seq([5] * 8), (0, 0, 0, 0))
    is_(7, S_and_V(list(range(8, 0, -1)))[:1] + seq(list(range(8, 0, -1))), (-28, -1, -100))
    is_(8, [slope(v) for v in ([10, M, 14, 10], [10, 0, M, 4], [0, 1, 1], [7])], [0, -200, 50, M])
    is_(9, [run(8, {"level": k}, storage=[-10] * 8)["ground_trend"] for k in (0, 1)], [0, -1])
    is_(9, running_total([10, -30, M, 5]), [10, -20, M, M])
    for k, r, e in (([600, 500, M], [1000] * 3, 5500), ([600], [0], M), ([0, 0], [5, 5], 0), ([1, 2], [3, M], 3333)):
        is_(10, run(len(k), kharif=k, rain=r)["kharif_share"], e)
    for one, land, e in (([20, M, 10], 40, 375_000), ([20, M, 10], 0, M), ([0, 0], 40, 0), ([50], 40, 1_250_000)):
        is_(11, run(len(one), one=one, farmland=land)["one_share"], e)

    def year(m, s):
        return [2] * m + [3] * s + [0] * (20 - m - s)

    def dry(labels, **args):
        r = run(len(labels), args, labels=labels)
        return r["drought_category"], r["drought_weeks"]

    five = [year(0, 0), year(4, 0), year(5, 0), year(0, 4), []]
    is_(12, [dry(five), dry(five, weeks=6)[0], dry(five, sure=1)[0], dry(five, peak=1)[1], dry(five, least=5)],
        [(1, 9), 0, M, 5, (M, M)])
    is_(13, [dry([year(5, 0), year(3, 2), []], sure=1)[0], dry([[1, 2, -1]])], [2, (M, M)])

    def rains(onset, **args):
        r = run(len(onset), args, onset=onset)
        return r["onset_range"], r["onset_first"], r["onset_last"]

    is_(14, [day_number(o) for o in ((6, 24), (6, 28), (5, 31), (1, 1), (7, 1), (12, 31))],
        [175, 179, 151, 1, 182, 365])
    is_(14, [rains([(6, 24), (6, 28), M, (5, 31)]), rains([(6, 1)]), rains([(6, 1)], least=2)],
        [(28, 531, 628), (0, 601, 601), (M, M, M)])
    x = [937_060, 438_507, 591_844, 1_056_299, 1_306_497, 600_252, 627_215, 817_446]
    is_(15, (mean(x, 1), S_and_V(x)[0], trend(x)), (796_890, 6, 0))
    x = [91_934, -46_529, -107_055, 150_150, 206_364, -210_535, 14_685, -32_943]
    y = running_total(x)
    is_(15, (mean(x, 1), S_and_V(x)[0], trend(x), S_and_V(y)[0], trend(y)), (8_259, -2, 0, 2, 0))
    x = [11_859, 9_800, 9_082, 16_776, 16_410, 14_832, 9_876, 17_010, 13_697]
    is_(15, (mean(x, 1),) + seq(x) + seq(x[:6]), (13_260, 0, 21_488, 0, 113_775))
    is_(15, dry([year(m, 0) for m in (0, 4, 0, 0, 0, 0, 4, 4, 4)])[0], 0)
    everything = run(3)
    is_("5", set(everything.values()), {M})
    return out


if __name__ == "__main__":
    if len(sys.argv) > 1:
        for w, a in from_text(open(sys.argv[1]).read()):
            print(answer(w, a))
        raise SystemExit
    bad = [e for e in examples() if e[1] != e[2]]
    for number, got, expected in bad:
        print(f"example {number}: {got}, the rule says {expected}")
    print(f"{len(examples())} checks of the examples, {len(bad)} wrong")
    raise SystemExit(bool(bad))
