"""Made-up inputs for second.py, and a check of every result by the definitions of the rule.

usage: cases.py [OUT]           OUT/cases.txt gets the cases and OUT/cases.out their results
       cases.py --quick         fewer cases, for breaks.py
       cases.py --maps FILE...  the same question for the real maps that inputs.py makes

`check` does not call the functions of second.py. It goes through the pixels one by one and counts as
the rule says. It does not work out a density: it takes the densities that second.py gives and asks
whether there is one x for which min(P, x * rate) adds up to T and gives each of them when rounded
down. As the exact densities are unique, only the right answer passes.
"""
import collections
import math
import pathlib
import random
import sys
from fractions import Fraction

import numpy as np

import second

P = 625_000_000
NAMES = second.NAMES


def expect(ok, what):
    if not ok:
        raise AssertionError(what)


# --- the definitions ------------------------------------------------------------------------------

def solves(regions, total, densities):
    """Is there an x > 0 with sum of n * min(P, x * L / A) = total, of which `densities` are the parts,
    rounded down? regions is [(n, L, A)]."""
    if total == 0:
        return all(q == 0 for q in densities)
    low, high = Fraction(0), None                     # x is at least low and below high
    for (_, l, a), q in zip(regions, densities):
        if not 0 <= q <= P or (l == 0 and q):
            return False
        if l:
            low = max(low, Fraction(q * a, l))
            if q < P:
                top = Fraction((q + 1) * a, l)
                high = top if high is None else min(high, top)
    common = math.lcm(*(a for _, _, a in regions))

    def amount(x):
        full = sum(n for n, l, a in regions if x * l >= P * a)
        rest = sum(n * l * (common // a) for n, l, a in regions if x * l < P * a)
        return P * full + x * Fraction(rest, common)

    if high is None:
        return amount(low) == total                   # every region with a rate is full
    return low < high and amount(low) <= total < amount(high)


def allowed(v, low, high):
    return low <= v <= high


def valid(px, years, gap, ahead):
    t1, t2, t3 = years
    n = len(px["inside"])
    if not (t1 < t2 < t3 and t3 - t1 <= 100 and gap in (0, 1, 2) and 1 <= ahead <= 100 and 1 <= n <= 2 ** 24):
        return False
    for i in range(n):
        if px["inside"][i] not in (0, 1):
            return False
        if px["inside"][i] == 0:
            continue
        if not allowed(px["division"][i], 0, 999):
            return False
        for y in "123":
            s, d = px["s" + y][i], px["d" + y][i]
            if s not in (-1, 0, 1) or (s == 0 and d != 0) or (s == 1 and not allowed(d, 25, 100_000)):
                return False
    return True


def class_by_count(d, n):
    """One more than the number of limits (0 to 29) that are above d."""
    return 1 + sum(d ** 29 < n ** (29 - i) * 25 ** i for i in range(30))


def check(px, years, gap, ahead, r, seen):
    """Raises unless r is what the rule says. Counts the branches it meets in `seen`."""
    if not valid(px, years, gap, ahead):
        expect(r["status"] == 1, "an input that is not allowed was taken")
        seen["status 1"] += 1
        return
    n = len(px["inside"])
    rows = [i for i in range(n) if px["inside"][i] == 1]
    s = [None] + [px["s" + y] for y in "123"]
    d = [None] + [px["d" + y] for y in "123"]

    def period(a, b):
        counted = [i for i in rows if s[a][i] == 1 and s[b][i] in (0, 1)]
        return counted, [i for i in counted if s[b][i] == 0]

    gone = sorted(d[1][i] for i in period(1, 3)[1])
    if not gone:
        expect(r["status"] == 2, "a threshold without a loss")
        seen["status 2"] += 1
        return
    expect(r["status"] == 0, f"refused: {r.get('reason')}")
    k = 0
    while Fraction(sum(v < gone[0] + 25 * (k + 1) for v in gone), len(gone)) < Fraction(995, 1000):
        k += 1
    big = gone[0] + 25 * k + 12
    expect(r["N"] == big, f"N is {r['N']}, not {big}")
    seen["threshold in bin 0" if k == 0 else "threshold in a later bin"] += 1
    if sum(v < gone[0] + 25 * (k + 1) for v in gone) * 1000 == 995 * len(gone):
        seen["99.5% exactly"] += 1
    if (gone[-1] - gone[0]) % 25 == 0:
        seen["largest loss at the end of a bin"] += 1
    memo = {}

    def cls(v):
        if v not in memo:
            memo[v] = class_by_count(v, big)
        return memo[v]

    amounts = {"test": P * len(period(2, 3)[1]),
               "application": math.floor(Fraction(P * ahead * len(gone), years[2] - years[0]))}
    if amounts["application"] * (years[2] - years[0]) != P * ahead * len(gone):
        seen["T rounded down"] += 1
    for name, (a, b), start in (("test", (1, 2), 2), ("application", (1, 3), 3)):
        g, total = r[name], amounts[name]
        area, lost = collections.Counter(), collections.Counter()
        counted, minus = period(a, b)
        for i in counted:
            area[cls(d[1][i]), px["division"][i]] += 1
        for i in minus:
            lost[cls(d[1][i]), px["division"][i]] += 1
        expect(g["table"] == [(*key, lost[key], area[key]) for key in sorted(area)], f"{name}: fitted table")
        here = collections.Counter((cls(d[start][i]), px["division"][i]) for i in rows if s[start][i] == 1)
        expect(g["regions"] == [(*key, here[key]) for key in sorted(here)], f"{name}: regions")
        expect(g["total"] == total, f"{name}: amount")
        have = {c for c, _ in area}
        rates = {}
        for c, v in here:
            if (c, v) in area:
                rates[c, v] = (c, lost[c, v], area[c, v])
                seen["a rate of its own"] += 1
                continue
            if c in have:
                seen["a rate of the other divisions"] += 1
            elif gap == 0 or not have:
                seen["no rate, empty table" if not have else "no rate, gap 0"] += 1
                rates[c, v] = None
                continue
            else:
                if gap == 1:
                    step = min(abs(h - c) for h in have)
                    seen["gap 1, a tie" if {c - step, c + step} <= have else "gap 1"] += 1
                    c2 = c + step if c + step in have else c - step
                else:
                    seen["gap 2, above" if max(have) > c else "gap 2, below"] += 1
                    c2 = min(h for h in have if h > c) if max(have) > c else max(have)
                rates[c, v] = (c2, sum(q for (h, _), q in lost.items() if h == c2),
                               sum(q for (h, _), q in area.items() if h == c2))
                continue
            rates[c, v] = (c, sum(q for (h, _), q in lost.items() if h == c),
                           sum(q for (h, _), q in area.items() if h == c))
        extra = {"origins", "densities", "pixels", "rest"}
        if None in rates.values():
            expect(g["status"] == 3 and not extra & set(g), f"{name}: a region has no rate")
            seen["status 3"] += 1
            continue
        room = P * sum(here[key] for key in here if rates[key][1])
        if total > room:
            expect(g["status"] == 4 and not extra & set(g), f"{name}: more than the room")
            seen["status 4"] += 1
            continue
        expect(g["status"] == 0, f"{name}: refused")
        order = sorted(here)
        expect(g["origins"] == [rates[key] for key in order], f"{name}: origin of the rates")
        parts = [(here[key], rates[key][1], rates[key][2]) for key in order]
        expect(solves(parts, total, g["densities"]), f"{name}: densities")
        of = dict(zip(order, g["densities"]))
        want = [-1 if px["inside"][i] == 0 or s[start][i] == -1 else
                of[cls(d[start][i]), px["division"][i]] if s[start][i] == 1 else 0 for i in range(n)]
        expect(list(g["pixels"]) == want, f"{name}: pixels")
        rest = total - sum(v for v in want if v > 0)
        expect(g["rest"] == rest and (rest == 0 or 0 < rest < sum(here.values())), f"{name}: rest")
        seen["status 0"] += 1
        if total == 0:
            seen["T is 0"] += 1
            if not here:
                seen["no forest to lose, T is 0"] += 1
        elif total == room:
            seen["T is the room"] += 1
        elif P in g["densities"]:
            seen["some full"] += 1
        else:
            seen["none full"] += 1
        if rest:
            seen["a rest"] += 1
        if any(l == 0 for _, l, _ in parts):
            seen["a rate of 0"] += 1


# --- random cases ---------------------------------------------------------------------------------

NEAR = (25, 26, 27, 28, 29, 30, 35, 36, 37, 50, 55, 70, 75, 79, 100, 101, 103, 111, 125, 150, 200)


def random_case(rng, unknown=True, n=None):
    n = n or rng.choice((1, 2, 3, 5, 8, 12, 20, 40, 80))
    pick = rng.choice((NEAR, (25, 35, 50), (25, 50, 100, 1000, 100_000), range(25, 140), (25,)))
    divisions = rng.choice(((1,), (1, 2), (0, 7, 999)))
    kept = [rng.choice((0, .1, .3, .6, .9, 1)) for _ in range(2)]       # share of forest that stays
    gain = rng.choice((0, .1, .5))
    fog = rng.choice((0, 0, .1, .5)) if unknown else 0
    out = rng.choice((0, .2, .9))
    px = {k: [] for k in NAMES}
    for _ in range(n):
        inside = int(rng.random() >= out)
        s = [int(rng.random() < rng.choice((.5, .9)))]
        for k in kept:
            s.append(int(rng.random() < (k if s[-1] else gain)))
        s = [-1 if rng.random() < fog else v for v in s]
        row = [inside, rng.choice(divisions), *s]
        same = rng.random() < .5
        first = rng.choice(pick)
        for v in s:
            row.append((first if same else rng.choice(pick)) if v == 1 else 0 if v == 0 else rng.randint(-9, 10 ** 6))
        if not inside and unknown:                                # not read, so it can be anything
            row = [0] + [rng.choice((-2 ** 60, -7, 0, 1, 2 ** 60)) for _ in range(7)]
        elif not inside:
            row = [0, row[1]] + [0] * 6
        for k, v in zip(NAMES, row):
            px[k].append(v)
    t1 = rng.choice((0, 2005, -40))
    whole = rng.choice((2, 3, 7, 10, 10, 100))
    return px, (t1, t1 + rng.randint(1, whole - 1), t1 + whole), rng.randint(0, 2), rng.choice((1, 1, 2, 6, 100))


def spoilt(rng):
    """One allowed case, then every way to leave section 2 by one step."""
    px = {"inside": [1, 1, 1], "division": [999, 0, 5], "s1": [1, 1, 0], "s2": [1, 0, 1], "s3": [0, 1, -1],
          "d1": [25, 100_000, 0], "d2": [100_000, 0, 25], "d3": [0, 25, -5]}
    base = (px, (2005, 2010, 2105), 0, 100)
    yield base
    changes = [("inside", 0, 2), ("inside", 0, -1), ("division", 0, 1000), ("division", 1, -1)]
    for y in "123":
        forest = px["s" + y].index(1)
        bare = px["s" + y].index(0)
        changes += [("s" + y, 0, 2), ("s" + y, 0, -2), ("d" + y, forest, 24), ("d" + y, forest, 100_001),
                    ("d" + y, forest, 0), ("d" + y, forest, -25), ("d" + y, bare, 25), ("d" + y, bare, -1)]
    for k, i, v in changes:
        new = {name: list(col) for name, col in px.items()}
        new[k][i] = v
        yield new, *base[1:]
        if k != "inside":                                         # the same outside is not read
            new = {name: list(col) for name, col in new.items()}
            new["inside"][i] = 0
            yield new, *base[1:]
    for years in ((2005, 2010, 2106), (2005, 2005, 2010), (2005, 2010, 2010), (2010, 2005, 2015), (2015, 2010, 2005)):
        yield px, years, 0, 100
    for gap, ahead in ((-1, 1), (3, 1), (0, 0), (0, 101), (0, -1)):
        yield px, base[1], gap, ahead
    yield {k: [] for k in NAMES}, base[1], 0, 1


def chosen():
    """Cases that chance reaches rarely."""
    def flat(rows):
        return dict(zip(NAMES, map(list, zip(*rows))))
    # 99.5% exactly, with the last loss far away, near and at the end of a bin
    for far in (50, 74, 75, 80, 400):
        yield flat([(1, 1, 1, 1, 0, 25, 25, 0)] * 199 + [(1, 1, 1, 0, 0, far, 0, 0)] + [(1, 1, 1, 1, 1, 25, 25, 25)] * 300), (0, 5, 10), 2, 1
        yield flat([(1, 1, 1, 1, 0, 25, 25, 0)] * 198 + [(1, 1, 1, 0, 0, far, 0, 0)] * 2 + [(1, 1, 1, 1, 1, 25, 25, 25)] * 300), (0, 5, 10), 2, 1
    # the examples 20 to 25 as pixels: rates 1/10 and 5/10, and amounts up to all the room and beyond
    for ahead, whole in ((5, 6 * 6), (12, 6 * 6), (10, 3), (10, 2)):
        rows = [(1, 1, 1, 1, 0, 25, 25, 0)] * 5 + [(1, 1, 1, 1, 1, 25, 25, 25)] * 5
        rows += [(1, 1, 1, 0, 0, 100, 0, 0)] + [(1, 1, 1, 1, 1, 100, 100, 100)] * 9
        yield flat(rows), (0, 1, whole), 0, ahead
    # all the room exactly: as many pixels left as lost
    yield flat([(1, 1, 1, 0, 0, 25, 0, 0), (1, 1, 1, 1, 1, 25, 25, 25)]), (0, 1, 2), 0, 2
    # nothing left to lose: T is 0 in the test and more than the room in the application
    yield flat([(1, 1, 1, 0, 0, 25, 0, 0)]), (0, 1, 2), 0, 1
    # nothing known in T2: the table of the test is empty
    yield flat([(1, 1, 1, -1, 0, 25, 9, 0), (1, 1, 0, 1, 1, 0, 25, 25), (1, 1, 1, -1, 1, 25, 9, 25)]), (0, 1, 2), 1, 1


def largest():
    """The most pixels, every division and class, and a large amount."""
    n = second.MOST
    rng = np.random.default_rng(1)
    d = rng.integers(25, 1200, n)
    left = rng.random(n) < .55                                    # a little more is left than is lost
    px = {"inside": np.ones(n, dtype=np.int64), "division": rng.integers(0, 1000, n),
          "s1": np.ones(n, dtype=np.int64), "s2": np.ones(n, dtype=np.int64), "s3": left.astype(np.int64),
          "d1": d, "d2": d, "d3": np.where(left, d, 0)}
    r = second.calculate(px, (0, 1, 100), 0, 100)
    expect(r["status"] == 0 and r["test"]["status"] == 4, "largest: status")   # no loss from T1 to T2
    a = r["application"]
    expect(a["status"] == 0 and a["total"] == P * int((~left).sum()), "largest: amount")
    parts = [(c, l, s) for (_, _, c), (_, l, s) in zip(a["regions"], a["origins"])]
    expect(len(parts) > 29_000 and solves(parts, a["total"], a["densities"]), "largest: densities")
    expect(a["rest"] == a["total"] - int(a["pixels"][left].sum()) and 0 <= a["rest"] < left.sum(), "largest: rest")
    print(f"largest: {n} pixels, {len(parts)} regions, T = {a['total']}, {sum(q == P for q in a['densities'])} full")


def spreads(rng, count):
    """second.spread alone, with numbers as large as they get, and at the point where one is just full."""
    full = 0
    for _ in range(count):
        top = rng.choice((3, 30, 2 ** 24))
        parts = []
        for _ in range(rng.randint(1, 12)):
            a = rng.randint(1, top)
            parts.append((rng.randint(1, top), rng.choice((0, 1, a, rng.randint(0, a))), a))
        rates = [Fraction(l, a) for _, l, a in parts if l]
        room = P * sum(p[0] for p in parts if p[1])
        amounts = [0, 1, room - 1, room, room + 1, rng.randint(0, room + 1), rng.randint(0, room // 9 + 1)]
        if rates:
            x = P / rng.choice(rates)
            just = sum(p[0] * min(P, x * p[1] / p[2]) for p in parts)
            amounts += [math.floor(just), math.ceil(just), math.floor(just) - 1]
        for total in amounts:
            if total < 0:
                continue
            q = second.spread(parts, total)
            expect((q is None) == (total > room), "spread: refusal")
            if q is not None:
                expect(solves(parts, total, q), f"spread: {parts} {total} {q}")
                full += P in q and total < room
    print(f"spread alone: {count} lists of regions, {full} results with some but not all full")


def on_map(path):
    """The results for a real map, counted again from its different lines and how often each occurs."""
    for px, years, gap, ahead in second.read_cases(path):
        r = second.calculate(px, years, gap, ahead)
        at, back, times = second.different([px[k] for k in NAMES])
        rows = [({k: int(px[k][i]) for k in NAMES}, int(c)) for i, c in zip(at, times)]
        here = [(p, c) for p, c in rows if p["inside"]]
        gone = collections.Counter()
        for p, c in here:
            if p["s1"] == 1 and p["s3"] == 0:
                gone[p["d1"]] += c
        every, first = gone.total(), min(gone)
        k = next(k for k in range(10 ** 6) if 1000 * sum(c for d, c in gone.items() if d < first + 25 * (k + 1)) >= 995 * every)
        big = first + 25 * k + 12
        expect(r["N"] == big, f"{path}: N")
        cls = {d: class_by_count(d, big) for d in {p[y] for p, _ in here for y in ("d1", "d2", "d3") if p[y] >= 25}}
        seen = sum(c for p, c in here if p["s2"] == 1 and p["s3"] == 0)
        for name, end, start, total in (("test", "s2", "2", P * seen),
                                        ("application", "s3", "3", P * ahead * every // (years[2] - years[0]))):
            g, area, lost, count = r[name], collections.Counter(), collections.Counter(), collections.Counter()
            for p, c in here:
                if p["s1"] == 1 and p[end] != -1:
                    area[cls[p["d1"]], p["division"]] += c
                    lost[cls[p["d1"]], p["division"]] += c * (p[end] == 0)
                if p["s" + start] == 1:
                    count[cls[p["d" + start]], p["division"]] += c
            expect(g["table"] == [(*key, lost[key], area[key]) for key in sorted(area)], f"{path}: {name}: table")
            expect(g["regions"] == [(*key, count[key]) for key in sorted(count)], f"{path}: {name}: regions")
            expect(g["total"] == total and g["status"] == 0, f"{path}: {name}: amount")
            own = 0
            for (c, v), (_, l, a) in zip(sorted(count), g["origins"]):
                if (c, v) in area:
                    own += 1
                    expect((l, a) == (lost[c, v], area[c, v]), f"{path}: {name}: rate")
            parts = [(count[key], l, a) for key, (_, l, a) in zip(sorted(count), g["origins"])]
            expect(solves(parts, total, g["densities"]), f"{path}: {name}: densities")
            of = dict(zip(sorted(count), g["densities"]))
            want = [-1 if not p["inside"] or p["s" + start] == -1 else
                    of[cls[p["d" + start]], p["division"]] if p["s" + start] == 1 else 0 for p, _ in rows]
            expect((np.array(want)[back] == g["pixels"]).all(), f"{path}: {name}: pixels")
            print(f"{pathlib.Path(path).name}: {name}: {len(parts)} regions, {own} with a rate of their own, "
                  f"{sum(q == P for q in g['densities'])} full; agrees with the definitions")


NEEDED = ("status 0", "status 1", "status 2", "status 3", "status 4", "threshold in bin 0",
          "threshold in a later bin", "99.5% exactly", "largest loss at the end of a bin", "T rounded down",
          "a rate of its own", "a rate of the other divisions", "no rate, empty table", "no rate, gap 0", "gap 1",
          "gap 1, a tie", "gap 2, above", "gap 2, below", "T is 0", "no forest to lose, T is 0", "T is the room",
          "some full", "none full", "a rest", "a rate of 0")


def run(quick=False, out=None):
    rng = random.Random(20261227)
    seen = collections.Counter()
    cases = [*spoilt(rng), *chosen(), *(random_case(rng) for _ in range(700 if quick else 4000))]
    text, results = [], []
    for number, case in enumerate(cases):
        r = second.calculate(*case)
        try:
            check(*case, r, seen)
            if r["status"] == 0 and number % 7 == 0:              # the order of the pixels
                order = list(range(len(case[0]["inside"])))
                rng.shuffle(order)
                turned = second.calculate({k: [v[i] for i in order] for k, v in case[0].items()}, *case[1:])
                for g in ("test", "application"):
                    a, b = dict(r[g]), dict(turned[g])
                    if "pixels" in a:
                        mine, theirs = a.pop("pixels"), b.pop("pixels")
                        expect([mine[i] for i in order] == list(theirs), "order: pixels")
                    expect(a == b, "order")
        except AssertionError as e:
            raise AssertionError(f"case {number}: {e}") from None
        text.append(second.case_text(*case))
        results.append(second.result_text(r))
    # values that a file of whole numbers cannot hold
    px = {k: [1] for k in NAMES} | {"d1": [25], "d2": [25], "d3": [25]}
    for k, v in (("d1", [25.0]), ("s1", [True]), ("d1", [2 ** 70]), ("inside", ["1"]), ("s2", [1, 1])):
        expect(second.calculate(px | {k: v}, (0, 1, 2), 0, 1)["status"] == 1, f"taken: {k} = {v}")
    for years, gap, ahead in (((0, 1, 2.5), 0, 1), ((0, 1, 2), 0.0, 1), ((0, 1, 2), 0, True), ((0, 2), 0, 1)):
        expect(second.calculate(px, years, gap, ahead)["status"] == 1, f"taken: {years} {gap} {ahead}")
    many = {k: np.broadcast_to(np.int64(25 if k[0] == "d" else 1), second.MOST + 1) for k in NAMES}
    r = second.calculate(many, (0, 1, 2), 0, 1)
    expect(r["status"] == 1, "taken: too many pixels")
    missing = [k for k in NEEDED if not seen[k]]
    expect(not missing, f"not reached: {missing}")
    if out:
        out = pathlib.Path(out)
        (out / "cases.txt").write_bytes(b"".join(text))
        (out / "cases.out").write_text("".join(results))
        back = [second.result_text(second.calculate(*c)) for c in second.read_cases(out / "cases.txt")]
        expect(back == results, "the file does not give the same cases")
    print(f"cases: {len(cases)} agree with the definitions")
    if not quick:
        print("reached: " + ", ".join(f"{k} {seen[k]}" for k in NEEDED))
    spreads(rng, 150 if quick else 1500)
    if not quick:
        largest()


if __name__ == "__main__":
    if sys.argv[1:] == ["--quick"]:
        run(quick=True)
    elif sys.argv[1:2] == ["--maps"]:
        for name in sys.argv[2:]:
            on_map(name)
    else:
        run(out=sys.argv[1] if len(sys.argv) > 1 else None)
