#!/usr/bin/env python3
"""Random small inputs: the answer of the program against the rule worked out here with fractions.

test.py [CASES] [SEED]. It also writes files for the runner, see [write_run] and [write_archive]."""
import array, datetime, math, os, random, subprocess, sys, tempfile
from fractions import Fraction

M = -10**12
HERE = os.path.dirname(os.path.abspath(__file__))
RUN = os.path.join(HERE, "../build/wells/run")

ONES = "year month day days cells sheds need start strict gaps low gap weight each part n".split()
ARCHIVE = "strict marked west north dx dy nx ny area_west area_south area_east area_north".split()

def row(r): return [len(r)] + list(r)
def rows(a): return [len(a)] + [v for r in a for v in row(r)]
def grids(g): return [g["size"]] + row(g["at"]) + rows(g["values"]) + rows(g["centre"]) + rows(g["touched"]) + rows(g["share"])

def words(i):
    w = [1] + [i[k] for k in ONES] + row(i["hours"]) + rows(i["rates"]) + row(i["id"]) + row(i["cell"]) + grids(i["daily"]) + grids(i["monthly"])
    for k in ("covered", "yield", "known", "first", "last"): w += row(i[k])
    return w

def write_words(path, w):
    with open(path, "wb") as f: array.array("q", w).tofile(f)

def write_run(path, runoff_path, i):
    """The runoff begins with the ids of the pixels, or with those in i["ids"]."""
    write_words(path, words(i))
    with open(runoff_path, "wb") as f:
        array.array("i", [max(-2**31, min(v, 2**31 - 1)) for v in i.get("ids", i["id"])]).tofile(f)
        for r in i["runoff"]: array.array("i", [-2**31 if v == M else v for v in r]).tofile(f)

def write_archive(path, a): write_words(path, [2] + [a[k] for k in ARCHIVE] + row(a["have"]) + row(a["want"]) + rows(a["rain"]))

def run(*args):
    p = subprocess.run([RUN, *args], capture_output=True, text=True)
    if p.returncode: raise SystemExit(f"the program stopped: {p.stderr}")
    return {tuple(l.split()[:2]): [M if v == "M" else int(v) for v in l.split()[2:]] for l in p.stdout.splitlines()}

# The rule.
def R(a, b): return math.floor(Fraction(a, b) + Fraction(1, 2))
def plus(l): return M if M in l else sum(l)

def answer(i):
    day0 = datetime.date(i["year"], 7, 1)
    out, C, W, D = {}, i["cells"], i["sheds"], i["days"]
    years = [(datetime.date(i["year"] + y, 7, 1) - day0).days for y in range(41)]
    Y = years.index(D)
    image = dict(zip(i["hours"], i["rates"]))
    rain = []
    for c in range(C):
        r = []
        for d in range(D):
            v = [image[h][c] for h in range(24 * d + i["start"], 24 * d + i["start"] + 24) if h in image]
            v = [x for x in v if x != M]
            r.append(R(24 * sum(v), len(v)) if len(v) >= i["need"] else M)
        rain.append(r); out["cell_rain", str(c + 1)] = r
    P, Q = [], []
    for d in range(D):
        p, q = [], []
        for w in range(1, W + 1):
            mine = [x for x in range(len(i["id"])) if i["id"][x] == w]
            a = [M if i["cell"][x] == 0 else rain[i["cell"][x] - 1][d] for x in mine]
            a = [0 if v == M else v for v in a] if i["gaps"] else [v for v in a if v != M]
            b = [i["runoff"][d][x] for x in mine if i["runoff"][d][x] != M]
            p.append(R(sum(a), len(a)) if a else M); q.append(R(sum(b), len(b)) if b else M)
        P.append(p); Q.append(q)
        out["day_rain", str(d)] = p; out["day_runoff", str(d)] = q

    def month(d):
        t = day0 + datetime.timedelta(d)
        return (t.year - i["year"]) * 12 + t.month - 7

    def part(g, w, weight, clean):
        def cell(c):
            found = [(clean(g["values"][k][c]), n) for k, n in weight.items()]
            good = [v * n for v, n in found if v != M]
            return M if not good or (i["gap"] and len(good) < len(found)) else sum(good)
        a = [cell(c) for c in g["centre"][w]]
        a = [(v, 1) for v in a if v != M]
        if not a:
            a = [(cell(c), s if i["weight"] else 1) for c, s in zip(g["touched"][w], g["share"][w])]
            a = [(v, s) for v, s in a if v != M]
        return R(86400 * sum(v * s for v, s in a), 10**9 * sum(s for _, s in a)) if a else M

    def et(first, last, w):
        ok = i["covered"][w] if i["each"] else all(i["covered"])
        dg, mg = i["daily"], i["monthly"]
        daily = {dg["at"].index(d): 1 for d in range(first, last) if ok and d in dg["at"]}
        need = {}
        for d in range(first, last):
            if not (ok and d in dg["at"]): need[month(d)] = need.get(month(d), 0) + 1
        parts = []
        if daily: parts.append(part(dg, w, daily, lambda v: M if v < 0 else v))
        if need:
            if any(m not in mg["at"] for m in need): return M
            parts.append(part(mg, w, {mg["at"].index(m): n for m, n in need.items()}, lambda v: v if v == M or v >= 0 else 0 if i["low"] else M))
        return plus(parts)

    depths = []
    for y in range(Y):
        name = str(i["year"] + y)
        p = [plus([P[d][w] for d in range(years[y], years[y + 1])]) for w in range(W)]
        q = [plus([Q[d][w] for d in range(years[y], years[y + 1])]) for w in range(W)]
        if any(v > 10**8 for v in p + q): return None
        e = [et(years[y], years[y + 1], w) for w in range(W)]
        change = [M if M in (a, b, c) else a - b - c for a, b, c in zip(p, q, e)]
        depth = []
        for w, c in enumerate(change):
            u, k = i["yield"][w], i["known"][w]
            v = M if M in (c, u, k) or u == 0 or k < i["part"] else R(10**9 * c, u)
            depth.append(v if abs(v) <= 10**10 else M)
        depths.append(depth)
        for k, v in (("year_rain", p), ("year_runoff", q), ("year_et", e), ("year_change", change), ("well_depth", depth)): out[k, name] = v
    for y in range(Y - i["n"] + 1):
        out["net_change", str(i["year"] + y)] = [plus([depths[k][w] for k in range(y, y + i["n"])]) for w in range(W)]
    for k, (a, b) in enumerate(zip(i["first"], i["last"])): out["period_et", str(k + 1)] = [et(a, b, w) for w in range(W)]
    return out

# Inputs.
def some_grids(r, W, ats, most, low, good):
    size = r.randint(1, 5)
    g = dict(size=size, at=ats, values=[[M if r.random() > good else r.choice([r.randint(low, most), r.randint(0, most)]) for _ in range(size)] for _ in ats], centre=[], touched=[], share=[])
    for _ in range(W):
        t = r.sample(range(size), r.randint(0, size))
        g["touched"].append(t); g["centre"].append(r.sample(t, r.randint(0, len(t)))); g["share"].append([r.randint(1, 10**6 // size) for _ in t])
    return g

def some_input(r):
    Y, year, W, C = r.randint(1, 3), r.randint(1900, 2100), r.randint(1, 4), r.randint(1, 3)
    D = (datetime.date(year + Y, 7, 1) - datetime.date(year, 7, 1)).days
    n, full = r.randint(0, 14), r.random() < .85
    top = r.choice([3000, 3000, 400000]) if full else 400000
    start = r.randint(-23, 23)
    hours = [h for h in range(-30, 24 * D + 30) if full or r.random() < .97]
    if not full: r.shuffle(hours)
    zero = r.random() < .5
    good = r.choice([1, 1, 1, .9995, .5])
    whole = r.random() < .6
    days = r.sample(range(-5, D + 5), r.randint(0, D)) if not whole else list(range(D))
    months = list(range(12 * Y)) if whole or r.random() < .6 else r.sample(range(-3, 12 * Y + 3), r.randint(0, 12 * Y))
    r.shuffle(months)
    first = [r.randint(0, D - 1) for _ in range(3)]
    runoff_good = r.choice([1, 1, .9])
    return dict(
        year=year, month=7, day=1, days=D, cells=C, sheds=W, need=r.choice([24, 20, 1]) if not full else 24, start=start, strict=0, gaps=r.randint(0, 1), low=r.randint(0, 1), gap=r.randint(0, 1),
        weight=r.randint(0, 1), each=r.randint(0, 1), part=r.choice([0, 5000, 10000]), n=r.randint(1, 3),
        hours=hours, rates=[[M if r.random() > good else 0 if zero and r.random() < .5 else r.randint(0, top) for _ in range(C)] for _ in hours],
        id=[r.randint(0, W) for _ in range(n)], cell=[r.randint(0 if r.random() < .3 else 1, C) for _ in range(n)],
        daily=some_grids(r, W, days, r.choice([10**8, 2 * 10**8]), -10**7, r.choice([1, .9])), monthly=some_grids(r, W, months, 2 * 10**8, -10**8, r.choice([1, .9])),
        covered=[int(r.random() < .8) for _ in range(W)], first=first, last=[r.randint(a + 1, D) for a in first],
        known=[r.choice([M, 4999, 5000] + [10000] * 9) for _ in range(W)], **{"yield": [r.choice([M, 0, 1, 1000] + [20 * 10**6, 10**9, r.randint(10**6, 10**9)] * 4) for _ in range(W)]},
        runoff=[[M if r.random() > runoff_good else r.choice([r.randint(0, 5000), r.randint(0, 300000)]) for _ in range(n)] for _ in range(D)])

def spoil(r, i):
    """One change after which the input has to be refused, and its first line."""
    D, W, C = i["days"], i["sheds"], i["cells"]
    k = r.randrange(26)
    g = i[r.choice(["daily", "monthly"])]
    t = [w for w in range(W) if g["touched"][w]]
    if k == 0: i["need"] = r.choice([0, 25])
    elif k == 1: i["start"] = r.choice([-24, 24])
    elif k == 2: i[r.choice(["strict", "gaps", "low", "gap", "weight", "each"])] = r.choice([-1, 2])
    elif k == 3: i["part"] = r.choice([-1, 10001])
    elif k == 4: i["n"] = r.choice([0, 21])
    elif k == 5: i["hours"][0] = i["hours"][-1]
    elif k == 6: i["rates"][r.randrange(len(i["rates"]))][r.randrange(C)] = r.choice([-1, 400001])
    elif k == 7: i["year"] = r.choice([1899, 2101])
    elif k == 8: i["days"] = D - 1; i["runoff"].pop()
    elif k == 9: i[r.choice(["month", "day"])] = 6
    elif k == 10: i["yield"][0] = r.choice([-1, 10**9 + 1])
    elif k == 11: i["known"][0] = r.choice([-1, 10001])
    elif k == 12: i["covered"][0] = r.choice([-1, 2, M])
    elif k == 13: g["values"].append([0] * g["size"]); g["at"].append(g["at"][0] if g["at"] else 0); g["at"] += g["at"][:1]; g["values"] += g["values"][:1]
    elif k == 14: g["at"].append(10**6); g["values"].append([r.choice([-200000001, 200000001])] + [0] * (g["size"] - 1))
    elif k == 15 and t: g["touched"][t[0]].append(g["touched"][t[0]][0]); g["share"][t[0]].append(1)
    elif k == 16 and t: g["share"][t[0]][0] = r.choice([0, 10**6 + 1])
    elif k == 17: g["touched"][0] = []; g["share"][0] = []; g["centre"][0] = [0]
    elif k == 18: g["touched"][0] = [g["size"]]; g["share"][0] = [1]; g["centre"][0] = []
    elif k == 19: i["last"][0] = r.choice([i["first"][0], D + 1])
    elif k == 20: i["rates"][0] = i["rates"][0] + [0]
    elif k == 21 and i["id"]: i["id"][0] = r.choice([-1, W + 1])
    elif k == 22 and i["id"]: i["cell"][0] = r.choice([-1, C + 1])
    elif k == 23 and i["id"]: d = r.randrange(D); i["runoff"][d][0] = r.choice([-1, 10**7 + 1]); return "refused_runoff_of_day", d
    elif k == 24 and i["id"]: x = r.randrange(len(i["id"])); i["ids"] = list(i["id"]); i["ids"][x] += r.choice([-1, 1]); return "runoff_file_of_other_pixels", x + 1
    elif k == 25 and i["id"]:
        d = r.randrange(D); i["runoff"][d] = i["runoff"][d][:r.randrange(len(i["id"]))]; del i["runoff"][d + 1:]
        return "runoff_file_ends_at_day", d
    else: i["sheds"] = 0
    return "refused_input", 0

def some_archive(r):
    nx, ny, n = r.randint(1, 3), r.randint(1, 3), r.randint(0, 4)
    have = [r.randint(0, 2) for _ in range(n)]
    dx, dy, west, north = r.randint(1, 5), r.randint(1, 5), r.randint(-9, 9), r.randint(-9, 9)
    e = lambda: r.choice([0, 0, 0, 0, 0, 1, -1])
    wet = r.choice([.1, .9])
    return dict(strict=r.randint(0, 1), marked=r.randint(0, 1), west=west, north=north, dx=dx, dy=dy, nx=nx, ny=ny,
        area_west=west + e(), area_north=north + e(), area_east=west + nx * dx + e(), area_south=north - ny * dy + e(),
        have=have, want=have if r.random() < .8 else have[1:] if r.random() < .5 else have[::-1],
        rain=[[M if r.random() < .05 else r.randint(1, 10**7) if r.random() < wet else 0 for _ in range(nx * ny)] for _ in have])

def archive_answer(a):
    if a["area_west"] > a["area_east"] or a["area_south"] > a["area_north"]: return "refused_archive"
    if not a["want"] or a["have"] != a["want"]: return "archive_days"
    if not a["marked"] and any(max(r) <= 0 for r in a["rain"]): return "archive_dry"
    if a["strict"] and any(M in r for r in a["rain"]): return "archive_gap"
    if a["west"] > a["area_west"] or a["north"] - a["ny"] * a["dy"] > a["area_south"] or a["west"] + a["nx"] * a["dx"] < a["area_east"] or a["north"] < a["area_north"]: return "archive_area"
    return "archive_usable"

def main():
    cases, seed = int(sys.argv[1]) if len(sys.argv) > 1 else 60, int(sys.argv[2]) if len(sys.argv) > 2 else 1
    r = random.Random(seed)
    count = {}
    with tempfile.TemporaryDirectory() as t:
        a, b = os.path.join(t, "input"), os.path.join(t, "runoff")
        def tell(k): count[k] = count.get(k, 0) + 1
        for case in range(cases):
            i = some_input(r)
            write_run(a, b, i); got, want = run(a, b), answer(i)
            if want is None:
                if next(iter(got))[0] not in ("refused_rain_of_year", "refused_runoff_of_year"): raise SystemExit(f"case {case}: not refused")
                tell("too much")
            else:
                if got != want:
                    for k in want:
                        if got.get(k) != want[k]: raise SystemExit(f"case {case} {k}: {got.get(k)} and not {want[k]}")
                    raise SystemExit(f"case {case}: lines {set(got) - set(want)}")
                tell("figures")
                for k, v in got.items():
                    if k[0] in ("year_et", "well_depth", "net_change", "year_change"): count[k[0]] = count.get(k[0], 0) + sum(x != M for x in v)
            name, number = spoil(r, i)
            write_run(a, b, i); got = list(run(a, b))
            if got != [(name, str(number))]: raise SystemExit(f"case {case}: {got[:2]} and not {name} {number}")
            tell(name)
        for case in range(20 * cases):
            x = some_archive(r)
            write_archive(a, x); got = list(run(a))
            if got != [(archive_answer(x), "0")]: raise SystemExit(f"archive {x}: {got} and not {archive_answer(x)}")
            tell(archive_answer(x))
    print("all equal:", ", ".join(f"{k} {v}" for k, v in sorted(count.items())))

if __name__ == "__main__": main()
