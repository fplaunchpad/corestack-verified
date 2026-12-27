"""Water bodies, villages and census: the rule of experiments/pipelines/C/rule.md
in exact whole numbers.  -1 is a missing value, 0 is no region.

    python second.py input.txt [output.txt]

README.md gives the format of both files."""
import sys

ARGUMENTS = ("slack", "parts", "carry", "first", "last", "unknown", "shared",
             "have", "least", "unit", "noarea", "keep")
RANGES = dict(slack=(0, 10**6), parts=(0, 1), carry=(0, 2),
              first=(1900, 2200), last=(1900, 2200), unknown=(0, 2),
              shared=(0, 1), have=(0, 1), least=(0, 10**6), unit=(1, 1000),
              noarea=(0, 1), keep=(0, 1))
# Name of each table and the numbers in one entry, in the order of the file.
TABLES = (("watersheds", 1), ("villages", 1), ("rows", 5), ("overlaps", 3),
          ("works", 3), ("work_villages", 2), ("bodies", 1),
          ("body_watersheds", 2), ("body_villages", 2), ("points", 3),
          ("near", 2))
MOST_PEOPLE = 10**7
PAIRS = 10**6


class Refused(Exception):
    def __init__(self, status, reason):
        super().__init__(reason)
        self.status, self.reason = status, reason


def share(a, b):
    """P of the rule: hundredths of a percent, rounded down."""
    return -1 if a == -1 or b in (-1, 0) else 10_000 * a // b


# ---------------------------------------------------------------- refusals

def within(value, low, high):
    return low <= value <= high


def known_or(value, low, high):
    return value == -1 or low <= value <= high


def need(condition, status, reason):
    if not condition:
        raise Refused(status, reason)


def check_pairs(pairs, left, right, status, name):
    need(len(pairs) <= PAIRS, status, f"{name}: too many")
    before = (0, 0)
    for pair in pairs:
        need(before < tuple(pair), status, f"{name}: not in strict order")
        need(within(pair[0], 1, left) and within(pair[1], 1, right), status,
             f"{name}: a number that does not exist")
        before = tuple(pair)


def check_arguments(d):
    for name in ARGUMENTS:
        need(within(d[name], *RANGES[name]), 1, f"argument {name}")
    need(d["first"] <= d["last"], 1, "first is after last")
    need(d["last"] - d["first"] + 1 <= 100, 1, "more than 100 years")


def check_rows(d):
    rows, n = d["rows"], len(d["villages"])
    need(len(rows) <= 100_000, 4, "village rows: too many")
    total, unknown = [0] * (n + 1), [False] * (n + 1)
    for village, people, literate, sc, st in rows:
        need(within(village, 0, n), 4, "village rows: number of the village")
        for count in (people, literate, sc, st):
            need(known_or(count, 0, MOST_PEOPLE), 4, "village rows: a count")
        if people != -1:
            need(max(literate, sc, st) <= people, 4,
                 "village rows: a count above the people")
            if sc != -1 and st != -1:
                need(sc + st <= people, 4,
                     "village rows: SC and ST above the people")
            total[village] += people
        else:
            unknown[village] = True
    if d["parts"] == 1:
        for v in range(1, n + 1):
            need(unknown[v] or total[v] <= MOST_PEOPLE, 4,
                 "village rows: the sum of a village is too large")


def check_overlaps(d):
    overlaps, w, v = d["overlaps"], d["watersheds"], d["villages"]
    check_pairs([o[:2] for o in overlaps], len(w), len(v), 5, "overlaps")
    total = [0] * (len(v) + 1)
    for i, j, area in overlaps:
        need(1 <= area <= min(w[i - 1], v[j - 1]), 5, "overlaps: an area")
        total[j] += area
    for j, area in enumerate(v, 1):
        need(total[j] <= area + d["slack"], 5,
             "overlaps: a village is covered more than once")


def check_works(d):
    works, pairs = d["works"], d["work_villages"]
    if d["have"] == 0:
        need(not works and not pairs, 6, "works without a layer of works")
    need(len(works) <= 10**6, 6, "works: too many")
    for watershed, year, category in works:
        need(within(watershed, 0, len(d["watersheds"])), 6,
             "works: number of the watershed")
        need(known_or(year, 1900, 2200), 6, "works: a year")
        need(within(category, 0, 7), 6, "works: a category")
    check_pairs(pairs, len(works), len(d["villages"]), 6, "works in villages")


def check_bodies(d):
    bodies = d["bodies"]
    need(len(bodies) <= 100_000, 7, "water bodies: too many")
    for area in bodies:
        need(within(area, 1, 10**10), 7, "water bodies: an area")
    check_pairs(d["body_watersheds"], len(bodies), len(d["watersheds"]), 7,
                "water bodies in watersheds")
    check_pairs(d["body_villages"], len(bodies), len(d["villages"]), 7,
                "water bodies in villages")


def check_points(d):
    points = d["points"]
    need(len(points) <= 100_000, 8, "census points: too many")
    for spread, capacity, depth in points:
        need(known_or(spread, 0, 10**10), 8, "census points: spread area")
        need(known_or(capacity, 0, 10**9), 8, "census points: capacity")
        need(known_or(depth, 0, 10**6), 8, "census points: depth")
    check_pairs(d["near"], len(points), len(d["bodies"]), 8,
                "points near bodies")


def check(d):
    check_arguments(d)
    need(within(len(d["watersheds"]), 1, 10_000), 2, "number of watersheds")
    for area in d["watersheds"]:
        need(within(area, 1, 10**9), 2, "area of a watershed")
    need(len(d["villages"]) <= 10_000, 3, "villages: too many")
    for area in d["villages"]:
        need(within(area, 1, 10**9), 3, "area of a village")
    check_rows(d)
    check_overlaps(d)
    check_works(d)
    check_bodies(d)
    check_points(d)


# ------------------------------------------------------- parts A to D

def largest(pairs):
    """The number with the largest area, the lowest number on a tie, or 0."""
    return min(pairs, key=lambda p: (-p[1], p[0]))[0] if pairs else 0


def counts_of_village(rows, parts):
    """Step 2.  `rows` are the four counts of each row of one village."""
    if parts == 0:
        known = [r for r in rows if r[0] != -1]
        return tuple(max(known, key=lambda r: r[0])) if known else (-1,) * 4
    if not rows:
        return (-1,) * 4
    return tuple(-1 if any(r[k] == -1 for r in rows)
                 else sum(r[k] for r in rows) for k in range(4))


def village_shares(counts):
    """Step 3: literate, SC, ST, and SC and ST together."""
    people, literate, sc, st = counts
    both = -1 if -1 in (people, sc, st) else sc + st
    return tuple(share(c, people) for c in (literate, sc, st, both))


def people_part(d, r):
    """Parts A and B."""
    areas, villages = d["watersheds"], d["villages"]
    of_watershed = [[] for _ in areas]
    of_village = [[] for _ in villages]
    for w, v, area in d["overlaps"]:
        of_watershed[w - 1].append((v, area))
        of_village[v - 1].append((w, area))
    r["overlap_share"] = [share(a, areas[w - 1]) for w, _, a in d["overlaps"]]
    r["main"] = [largest(p) for p in of_watershed]
    r["home"] = [largest(p) for p in of_village]
    covered = [sum(a for _, a in p) for p in of_watershed]
    r["open"] = [max(s - c, 0) for s, c in zip(areas, covered)]
    r["double"] = [max(c - s, 0) for s, c in zip(areas, covered)]

    rows = [[] for _ in villages]
    for v, *counts in d["rows"]:
        if v:
            rows[v - 1].append(counts)
    counts = [counts_of_village(x, d["parts"]) for x in rows]
    r["counts"] = counts
    r["village_shares"] = [village_shares(c) for c in counts]

    takes_part = [-1 not in c for c in counts]
    divisor = [max(s, sum(a for _, a in p))
               for s, p in zip(villages, of_village)]

    def carried(w, v, area, count):
        if d["carry"] == 0:
            return 100 * count * area // divisor[v - 1]
        if d["carry"] == 1:
            return 100 * count
        return 100 * count if r["home"][v - 1] == w else 0

    given = [0] * len(villages)
    r["people"], r["people_shares"], r["gaps"] = [], [], []
    for w, met in enumerate(of_watershed, 1):
        total, some, gaps = [0] * 4, False, 0
        for v, area in met:
            if not takes_part[v - 1]:
                gaps += 1
                continue
            some = True
            got = [carried(w, v, area, c) for c in counts[v - 1]]
            given[v - 1] += got[0]
            total = [a + b for a, b in zip(total, got)]
        total = tuple(total) if some else (-1,) * 4
        r["people"].append(total)
        r["people_shares"].append(tuple(share(c, total[0]) for c in total[1:]))
        r["gaps"].append(gaps)
    r["rest"] = [-1 if d["carry"] == 1 or c[0] == -1 else 100 * c[0] - g
                 for c, g in zip(counts, given)]


UNDATED, OTHER, LEFT_OUT, OUTSIDE, COUNTED = range(5)


def works_table(d, regions_of, n):
    """Steps 7 and 8: five numbers, table, totals and shares of n regions."""
    years = d["last"] - d["first"] + 1
    if d["have"] == 0:
        none = (-1,) * 8
        return (-1,) * 5, [[none] * years for _ in range(n)], [-1] * n, \
            [none] * n
    five = [0] * 5
    table = [[[0] * 8 for _ in range(years)] for _ in range(n)]
    for (_, year, category), regions in zip(d["works"], regions_of):
        if year == -1:
            five[UNDATED] += 1
        elif not d["first"] <= year <= d["last"]:
            five[OTHER] += 1
        elif category == 0 and d["unknown"] == 2:
            five[LEFT_OUT] += 1
        elif not regions:
            five[OUTSIDE] += 1
        else:
            five[COUNTED] += 1
            column = 7 if category == 0 and d["unknown"] == 1 else category
            for region in regions:
                table[region - 1][year - d["first"]][column] += 1
    table = [[tuple(y) for y in t] for t in table]
    by_category = [[sum(c) for c in zip(*t)] for t in table]
    totals = [sum(c) for c in by_category]
    shares = [tuple(share(c, t) for c in cs)
              for cs, t in zip(by_category, totals)]
    return tuple(five), table, totals, shares


def works_part(d, r):
    """Part C."""
    in_watershed = [[w] if w else [] for w, _, _ in d["works"]]
    in_villages = [[] for _ in d["works"]]
    for work, village in d["work_villages"]:
        in_villages[work - 1].append(village)
    if d["shared"] == 0:
        in_villages = [v[:1] for v in in_villages]
    for name, regions, n in (("watershed", in_watershed, len(d["watersheds"])),
                             ("village", in_villages, len(d["villages"]))):
        five, table, totals, shares = works_table(d, regions, n)
        r[name + "_five"], r[name + "_works"] = five, table
        r[name + "_total"], r[name + "_works_shares"] = totals, shares
    r["low"] = [-1 if d["have"] == 0 else int(t < d["least"])
                for t in r["watershed_total"]]


def point_area(spread, capacity, depth, unit):
    """Step 10: the area in square metres, or None."""
    if spread >= 1:
        return spread
    if capacity >= 1 and depth >= 1:
        return capacity * unit * 1000 // depth or None
    return None


def choose(area, near, noarea):
    """Step 11: (body, difference) for a point.  `near` holds (body, area)
    in growing order.  The difference None is larger than every number."""
    if area is None and noarea == 1:
        return (near[0][0], None) if len(near) == 1 else (0, None)
    if not near:
        return 0, None
    wanted = area or 0
    return min(((b, abs(a - wanted)) for b, a in near),
               key=lambda c: (c[1], c[0]))


def bodies_part(d, r):
    """Part D."""
    bodies = d["bodies"]
    for name in ("body_watersheds", "body_villages"):
        count = [0] * len(bodies)
        for body, _ in d[name]:
            count[body - 1] += 1
        r[name] = count
    near = [[] for _ in d["points"]]
    for point, body in d["near"]:
        near[point - 1].append((body, bodies[body - 1]))
    r["point_body"] = []
    wanting = [[] for _ in bodies]
    for p, (point, close) in enumerate(zip(d["points"], near), 1):
        body, difference = choose(point_area(*point, d["unit"]), close,
                                  d["noarea"])
        r["point_body"].append(body)
        if body:
            order = (difference is None, difference or 0, p)
            wanting[body - 1].append(order if d["keep"] == 0 else (p,))
    r["body_point"] = [min(w)[-1] if w else 0 for w in wanting]


def run(d):
    """(status, reason, results).  Results are empty unless status is 0."""
    try:
        check(d)
    except Refused as refused:
        return refused.status, refused.reason, {}
    r = {}
    people_part(d, r)
    works_part(d, r)
    bodies_part(d, r)
    return 0, "", r


# ----------------------------------------------------------------- files

RESULTS = (
    "main", "open", "double", "people", "people_shares", "gaps",
    "watershed_works", "watershed_total", "watershed_works_shares", "low",
    "overlap_share", "home", "counts", "village_shares", "rest",
    "village_works", "village_total", "village_works_shares",
    "watershed_five", "village_five", "body_watersheds", "body_villages",
    "body_point", "point_body")


def read(path):
    with open(path) as f:
        numbers = iter([int(x) for x in f.read().split()])
    d = {name: next(numbers) for name in ARGUMENTS}
    for name, width in TABLES:
        n = next(numbers)
        flat = [next(numbers) for _ in range(n * width)]
        d[name] = flat if width == 1 else list(
            zip(*(flat[k::width] for k in range(width))))
    if next(numbers, None) is not None:
        raise ValueError("numbers after the last table")
    return d


def write(d, path):
    with open(path, "w") as f:
        f.write(" ".join(str(d[name]) for name in ARGUMENTS) + "\n")
        for name, width in TABLES:
            f.write(f"{len(d[name])}\n")
            for entry in d[name]:
                f.write((str(entry) if width == 1
                         else " ".join(map(str, entry))) + "\n")


def flat(value):
    if isinstance(value, int):
        return [value]
    return [x for part in value for x in flat(part)]


def write_results(status, r, out):
    out.write(f"{status}\n")
    if status == 0:
        for name in RESULTS:
            out.write(" ".join(map(str, [name] + flat(r[name]))) + "\n")


if __name__ == "__main__":
    status, reason, results = run(read(sys.argv[1]))
    if reason:
        print(reason, file=sys.stderr)
    if len(sys.argv) > 2:
        with open(sys.argv[2], "w") as out:
            write_results(status, results, out)
    else:
        write_results(status, results, sys.stdout)
