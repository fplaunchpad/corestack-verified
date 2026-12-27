"""Random small inputs for second.py, every refusal, and the largest numbers.

    python cases.py                  checks them against what the rule says
    python cases.py write FOLDER N   writes N random inputs and all refusals,
                                     with their results, for another program

Each result is checked against conditions taken from the words of the rule,
stated without the functions of second.py: a largest entry is at least every
other, a share lies between two products, totals are kept, and so on."""
import os
import random
import sys
from collections import Counter
from itertools import product

import second
from second import ARGUMENTS, RANGES, run, write, write_results

NONE4 = (-1,) * 4
SEEN = Counter()


# ------------------------------------------------------------ random inputs

def split(rng, total, n):
    """n numbers from 0 that add up to at most `total`."""
    result = []
    for _ in range(n):
        x = rng.randint(0, total)
        result.append(x)
        total -= x
    rng.shuffle(result)
    return result


def some_pairs(rng, left, right, chance):
    return [(i, j) for i in range(1, left + 1) for j in range(1, right + 1)
            if rng.random() < chance]


def some_row(rng, village):
    people = rng.choice((0, 1, 3, 7, rng.randint(0, 50), rng.randint(0, 5000)))
    sc, st = split(rng, people, 2)
    row = [people, rng.randint(0, people), sc, st]
    if rng.random() < .15:
        row[rng.randrange(4)] = -1
    if rng.random() < .05:
        row = [-1] * 4
    return (village, *row)


def some_input(rng):
    d = {k: rng.randint(*RANGES[k]) for k in
         ("parts", "carry", "unknown", "shared", "noarea", "keep")}
    d["have"] = int(rng.random() < .9)
    d["slack"] = rng.choice((0, 1, 5))
    d["first"] = rng.choice((1900, 2005, 2018))
    d["last"] = min(d["first"] + rng.choice((0, 1, 3)), 2200)
    d["least"] = rng.choice((0, 1, 3, 100))
    d["unit"] = rng.choice((1, 7, 1000))
    w, v, b, p = (rng.randint(1, 5), rng.randint(0, 5), rng.randint(0, 5),
                  rng.randint(0, 6))
    d["watersheds"] = [rng.randint(1, 60) for _ in range(w)]
    d["villages"] = [rng.randint(1, 60) for _ in range(v)]
    left = [a + d["slack"] for a in d["villages"]]
    d["overlaps"] = []
    for i, j in some_pairs(rng, w, v, .6):
        most = min(d["watersheds"][i - 1], d["villages"][j - 1], left[j - 1])
        if most:
            area = rng.choice((most, rng.randint(1, most), min(most, 6)))
            left[j - 1] -= area
            d["overlaps"].append((i, j, area))
    d["rows"] = [some_row(rng, rng.randint(0, v))
                 for _ in range(rng.randint(0, 2 * v + 1))]
    n = rng.randint(0, 15) if d["have"] else 0
    years = [-1, d["first"], d["first"], d["last"], d["last"],
             max(d["first"] - 1, 1900), min(d["last"] + 1, 2200)]
    d["works"] = [(rng.randint(0, w), rng.choice(years), rng.randint(0, 7))
                  for _ in range(n)]
    d["work_villages"] = some_pairs(rng, n, v, .25)
    d["bodies"] = [rng.choice((1, 10, 20, rng.randint(1, 30)))
                   for _ in range(b)]
    d["body_watersheds"] = some_pairs(rng, b, w, .3)
    d["body_villages"] = some_pairs(rng, b, v, .3)
    d["points"] = [(rng.choice((-1, 0, 1, 15, rng.randint(1, 30))),
                    rng.choice((-1, 0, 1, rng.randint(1, 60))),
                    rng.choice((-1, 0, 1, rng.randint(1, 60_000))))
                   for _ in range(p)]
    d["near"] = some_pairs(rng, p, b, rng.choice((.2, .5, .9)))
    return d


# --------------------------------------------------- what has to be true

def is_share(p, a, b):
    if a == -1 or b in (-1, 0):
        return p == -1
    return p * b <= 10_000 * a < (p + 1) * b


def is_largest(chosen, entries):
    if not entries:
        return chosen == 0
    e = dict(entries)
    return chosen in e and all(
        e[chosen] > a or (e[chosen] == a and chosen <= n) for n, a in entries)


def tied(entries):
    areas = [a for _, a in entries]
    return bool(areas) and areas.count(max(areas)) > 1


def hold(d, r):
    w, v = d["watersheds"], d["villages"]
    met = {(i, j): a for i, j, a in d["overlaps"]}

    # Step 1
    for (i, _, a), p in zip(d["overlaps"], r["overlap_share"]):
        assert is_share(p, a, w[i - 1])
    for i, area in enumerate(w, 1):
        mine = [(j, a) for (k, j), a in met.items() if k == i]
        assert is_largest(r["main"][i - 1], mine)
        SEEN["tie of main village"] += tied(mine)
        o, c = r["open"][i - 1], r["double"][i - 1]
        assert o - c == area - sum(a for _, a in mine)
        assert min(o, c) == 0
        SEEN["double"] += c > 0
    for j in range(1, len(v) + 1):
        mine = [(i, a) for (i, k), a in met.items() if k == j]
        assert is_largest(r["home"][j - 1], mine)
        SEEN["tie of home"] += tied(mine)
        SEEN["covered more than once"] += sum(a for _, a in mine) > v[j - 1]

    # Steps 2 and 3
    for j, c in enumerate(r["counts"], 1):
        mine = [x[1:] for x in d["rows"] if x[0] == j]
        if d["parts"] == 0:
            known = [x for x in mine if x[0] >= 0]
            if known:
                k = known.index(c)
                assert all(x[0] < c[0] for x in known[:k])
                assert all(x[0] <= c[0] for x in known)
                SEEN["equal rows"] += sum(x[0] == c[0] for x in known) > 1
            else:
                assert c == NONE4
        else:
            for k in range(4):
                column = [x[k] for x in mine]
                if not column or min(column) < 0:
                    assert c[k] == -1
                else:
                    assert c[k] == sum(column)
        people, literate, sc, st = c
        s = r["village_shares"][j - 1]
        for p, a in zip(s, (literate, sc, st)):
            assert is_share(p, a, people)
        assert is_share(s[3], -1 if min(sc, st) < 0 else sc + st, people)
        SEEN["nobody lives there"] += people == 0
        SEEN["one count unknown"] += people >= 0 and min(c) < 0
        SEEN["share of both is one more"] += s[3] > s[1] + s[2] >= 0

    # Steps 4 and 5
    got = [0] * len(v)
    for i in range(1, len(w) + 1):
        mine = [j for k, j in met if k == i]
        part = [j for j in mine if min(r["counts"][j - 1]) >= 0]
        assert r["gaps"][i - 1] == len(mine) - len(part)
        total = [0] * 4
        for j in part:
            for k, count in enumerate(r["counts"][j - 1]):
                p = met[i, j]
                covered = sum(a for (_, q), a in met.items() if q == j)
                x = 100 * count
                if d["carry"] == 0:
                    x = x * p // (v[j - 1] if v[j - 1] > covered else covered)
                elif d["carry"] == 2 and r["home"][j - 1] != i:
                    x = 0
                total[k] += x
                if k == 0:
                    got[j - 1] += x
        assert r["people"][i - 1] == (tuple(total) if part else NONE4)
        for p, a in zip(r["people_shares"][i - 1], r["people"][i - 1][1:]):
            assert is_share(p, a, r["people"][i - 1][0])
    for j, rest in enumerate(r["rest"]):
        people = r["counts"][j][0]
        if d["carry"] == 1 or people == -1:
            assert rest == -1
        else:
            assert rest >= 0 and rest + got[j] == 100 * people

    # Steps 6 to 8
    works = d["works"]
    of_village = [[v for k, v in d["work_villages"] if k == i]
                  for i in range(1, len(works) + 1)]
    if d["shared"] == 0:
        SEEN["work in several villages"] += any(len(x) > 1 for x in of_village)
        of_village = [[min(x)] if x else [] for x in of_village]
    for name, n, regions in (
            ("watershed", len(w), [[x[0]] if x[0] else [] for x in works]),
            ("village", len(v), of_village)):
        five, table = r[name + "_five"], r[name + "_works"]
        flat = [x for t in table for y in t for x in y]
        assert len(flat) == n * (d["last"] - d["first"] + 1) * 8
        if d["have"] == 0:
            values = [*five, *flat, *r[name + "_total"]]
            values += [x for s in r[name + "_works_shares"] for x in s]
            assert set(values) == {-1}
            continue
        assert sum(five) == len(works)
        dated = [x[1] >= 0 for x in works]
        in_range = [d["first"] <= x[1] <= d["last"] for x in works]
        lost = [x[2] == 0 and d["unknown"] == 2 for x in works]
        assert five[0] == dated.count(False)
        assert five[0] + five[1] == in_range.count(False)
        assert five[2] == sum(a and b for a, b in zip(in_range, lost))
        assert five[4] == sum(a and not b and bool(g) for a, b, g
                              in zip(in_range, lost, regions))
        for i, t in enumerate(table, 1):
            for y, line in enumerate(t, d["first"]):
                want = Counter(
                    7 if x[2] == 0 and d["unknown"] == 1 else x[2]
                    for x, g, b in zip(works, regions, lost)
                    if x[1] == y and i in g and not b)
                assert line == tuple(want[k] for k in range(8))
            total = sum(sum(y) for y in t)
            assert r[name + "_total"][i - 1] == total
            for k, p in enumerate(r[name + "_works_shares"][i - 1]):
                assert is_share(p, sum(y[k] for y in t), total)
        if name == "watershed" or d["shared"] == 0:
            assert sum(flat) == five[4]
        for k in range(5):
            SEEN[f"{name}: number {k + 1} of the five"] += five[k] > 0
    for total, low in zip(r["watershed_total"], r["low"]):
        assert low == (-1 if d["have"] == 0 else int(total < d["least"]))

    # Step 9
    for name in ("body_watersheds", "body_villages"):
        count = Counter(b for b, _ in d[name])
        assert r[name] == [count[i + 1] for i in range(len(d["bodies"]))]

    # Steps 10 to 12
    rank = {}
    for q, (spread, capacity, depth) in enumerate(d["points"], 1):
        area = 0
        if spread > 0:
            area = spread
        elif capacity > 0 and depth > 0:
            volume = capacity * d["unit"] * 1000
            area = (volume - volume % depth) // depth
            SEEN["area from the capacity"] += area > 0
            SEEN["area from the capacity is 0"] += area == 0
        mine = [b for k, b in d["near"] if k == q]
        chosen = r["point_body"][q - 1]
        assert chosen == 0 or chosen in mine
        if area == 0 and d["noarea"] == 1:
            assert chosen == (mine[0] if len(mine) == 1 else 0)
            SEEN["no area, one body near"] += len(mine) == 1
            SEEN["no area, several bodies near"] += len(mine) > 1
            rank[q] = (1, 0)
            continue
        assert bool(chosen) == bool(mine)
        if mine:
            off = {b: abs(d["bodies"][b - 1] - area) for b in mine}
            for b in mine:
                assert (off[chosen], chosen) <= (off[b], b)
            SEEN["tie of bodies"] += list(off.values()).count(off[chosen]) > 1
            rank[q] = (0, off[chosen])
    for b, kept in enumerate(r["body_point"], 1):
        mine = [q for q, x in enumerate(r["point_body"], 1) if x == b]
        assert (kept in mine) if mine else kept == 0
        SEEN["point that loses its body"] += len(mine) > 1
        if mine and d["keep"] == 1:
            assert kept == min(mine)
        elif mine:
            assert all((rank[kept], kept) <= (rank[q], q) for q in mine)
            SEEN["tie of points"] += [rank[q] for q in mine].count(
                rank[kept]) > 1
            SEEN["tie of points without an area"] += rank[kept][0] == 1 \
                and len(mine) > 1


def same_in_any_order(rng, d, r):
    """Order of village rows and of works."""
    other = dict(d)
    people = [x[:2] for x in d["rows"]]
    if len(set(people)) == len(people) or d["parts"] == 1:
        other["rows"] = rng.sample(d["rows"], len(d["rows"]))
        SEEN["rows in another order"] += 1
    order = rng.sample(range(len(d["works"])), len(d["works"]))
    other["works"] = [d["works"][k] for k in order]
    place = {k + 1: i for i, k in enumerate(order, 1)}
    other["work_villages"] = sorted((place[k], v)
                                    for k, v in d["work_villages"])
    assert run(other) == (0, "", r)


# --------------------------------------------------------------- refusals

SMALL = dict(slack=0, parts=0, carry=0, first=2000, last=2001, unknown=0,
             shared=0, have=1, least=1, unit=1, noarea=0, keep=0,
             watersheds=[10, 10], villages=[10, 10],
             rows=[(1, 5, 2, 1, 1), (0, 1, 1, 1, 0)],
             overlaps=[(1, 1, 5), (1, 2, 5), (2, 1, 5)],
             works=[(1, 2000, 1), (0, -1, 0)], work_villages=[(1, 1), (1, 2)],
             bodies=[10, 10], body_watersheds=[(1, 1), (2, 1)],
             body_villages=[(1, 1), (1, 2)], points=[(-1, -1, -1)],
             near=[(1, 1), (1, 2)])


def refusals():
    """(status, change) for every way to be refused, and (0, change) for the
    input nearest to it that is accepted."""
    for k, (low, high) in RANGES.items():
        fit = {"first": dict(first=low, last=low), "last":
               dict(first=high, last=high)}.get(k)
        yield 1, {k: low - 1}
        yield 1, {k: high + 1}
        works = dict(works=[], work_villages=[])
        yield 0, works | (fit or {k: low})
        yield 0, dict(first=high, last=high) if fit else {k: high}
    yield 1, dict(first=2001, last=2000)
    yield 1, dict(first=1901, last=2001)
    yield 0, dict(first=1901, last=2000)

    alone = dict(overlaps=[], rows=[], works=[], work_villages=[],
                 body_watersheds=[], body_villages=[])
    yield 2, alone | dict(watersheds=[])
    for bad, good in ((0, 1), (-1, 1), (10**9 + 1, 10**9)):
        yield 2, alone | dict(watersheds=[bad])
        yield 0, alone | dict(watersheds=[good])
        yield 3, alone | dict(villages=[bad])
        yield 0, alone | dict(villages=[good])

    for row in ((3, 1, 1, 1, 0), (-1, 1, 1, 1, 0), (1, -2, -1, -1, -1),
                (1, 10**7 + 1, 0, 0, 0), (1, 1, -2, 0, 0), (1, 1, 0, -2, 0),
                (1, 1, 0, 0, -2), (1, -1, 10**7 + 1, 0, 0),
                (1, -1, 0, 10**7 + 1, 0), (1, -1, 0, 0, 10**7 + 1),
                (1, 5, 6, 0, 0), (1, 5, 0, 6, -1), (1, 5, 0, -1, 6),
                (1, 5, 0, 3, 3), (0, 5, 6, 0, 0), (0, 5, 0, 3, 3)):
        yield 4, dict(rows=[row])
    for row in ((1, 10**7, 10**7, 10**7, 0), (1, 5, 5, 2, 3),
                (1, -1, 10**7, 10**7, 10**7), (0, 5, 5, 5, 0),
                (2, 5, -1, 5, -1)):
        yield 0, dict(rows=[row])
    two = [(1, 10**7, 0, 0, 0), (1, 1, 0, 0, 0)]
    yield 4, dict(parts=1, rows=two)
    yield 0, dict(parts=0, rows=two)
    yield 0, dict(parts=1, rows=[(1, 10**7 - 1, 0, 0, 0), two[1]])
    yield 0, dict(parts=1, rows=[(0, *x[1:]) for x in two])
    yield 0, dict(parts=1, rows=two + [(1, *NONE4)])

    for o in ([(1, 1, 5), (1, 1, 1)], [(2, 1, 5), (1, 1, 5)],
              [(1, 2, 1), (1, 1, 1)], [(0, 1, 1)], [(1, 0, 1)], [(3, 1, 1)],
              [(1, 3, 1)], [(1, 1, 0)], [(1, 1, -1)], [(1, 1, 11)],
              [(1, 1, 10), (2, 1, 1)]):
        yield 5, dict(overlaps=o)
    yield 5, dict(villages=[9, 10], overlaps=[(1, 1, 10)], slack=5)
    yield 5, dict(watersheds=[9, 10], overlaps=[(1, 1, 10)])
    yield 5, dict(overlaps=[(1, 1, 10), (2, 1, 2)], slack=1)
    yield 0, dict(overlaps=[(1, 1, 10), (2, 1, 1)], slack=1)
    yield 0, dict(overlaps=[(1, 1, 10), (1, 2, 10)])

    for work in ((-1, 2000, 1), (3, 2000, 1), (1, 0, 1), (1, -2, 1),
                 (1, 1899, 1), (1, 2201, 1), (1, 2000, -1), (1, 2000, 8)):
        yield 6, dict(works=[work], work_villages=[])
    for work in ((0, 2000, 1), (2, 2000, 1), (1, -1, 1), (1, 1900, 1),
                 (1, 2200, 1), (1, 2000, 0), (1, 2000, 7)):
        yield 0, dict(works=[work], work_villages=[])
    yield 6, dict(have=0)
    yield 6, dict(have=0, work_villages=[])
    yield 6, dict(have=0, works=[])
    yield 0, dict(have=0, works=[], work_villages=[])

    for area in (0, -1, 10**10 + 1):
        yield 7, dict(bodies=[area, 1])
    yield 0, dict(bodies=[1, 10**10])
    for status, name in ((6, "work_villages"), (7, "body_watersheds"),
                         (7, "body_villages"), (8, "near")):
        points = dict(points=[(-1, -1, -1)] * 2)
        for bad in ([(1, 1), (1, 1)], [(2, 1), (1, 2)], [(1, 2), (1, 1)],
                    [(0, 1)], [(1, 0)], [(3, 1)], [(1, 3)], [(-1, 1)]):
            yield status, points | {name: bad}
        yield 0, points | {name: [(1, 2), (2, 1), (2, 2)]}

    for k, top in enumerate((10**10, 10**9, 10**6)):
        for value in (-2, top + 1):
            yield 8, dict(points=[tuple(value if i == k else -1
                                        for i in range(3))])
        for value in (-1, 0, top):
            yield 0, dict(points=[tuple(value if i == k else -1
                                        for i in range(3))])

    # The first failure decides.
    broken = [(1, dict(slack=-1)), (2, dict(watersheds=[0, 1])),
              (3, dict(villages=[0, 1])), (4, dict(rows=[(9, 0, 0, 0, 0)])),
              (5, dict(overlaps=[(9, 9, 9)])), (6, dict(works=[(9, 9, 9)])),
              (7, dict(bodies=[0, 1])), (8, dict(points=[(-9, 0, 0)]))]
    for k in range(len(broken)):
        change = {}
        for _, more in broken[k:]:
            change |= more
        yield broken[k][0], change


def too_long():
    """(status, change) for each limit on the length of a table, and the
    longest table that is accepted."""
    empty = dict(watersheds=[1], villages=[], rows=[], overlaps=[], works=[],
                 work_villages=[], bodies=[], body_watersheds=[],
                 body_villages=[], points=[], near=[], first=2000, last=2000)
    thousand = [1] * 1001

    def grid(n):
        return [(i // 1000 + 1, i % 1000 + 1) for i in range(n)]

    for good, bad, change in (
            (10**4, 2, lambda n: dict(watersheds=[1] * n)),
            (10**4, 3, lambda n: dict(villages=[1] * n)),
            (10**5, 4, lambda n: dict(rows=[(0, 0, 0, 0, 0)] * n)),
            (10**6, 5, lambda n: dict(
                watersheds=[1] * 1001, villages=[1001] * 1000,
                overlaps=[(*p, 1) for p in grid(n)])),
            (10**6, 6, lambda n: dict(works=[(1, 2000, 1)] * n)),
            (10**6, 6, lambda n: dict(
                villages=[1] * 1000, works=[(1, 2000, 1)] * 1001,
                work_villages=grid(n))),
            (10**5, 7, lambda n: dict(bodies=[1] * n)),
            (10**6, 7, lambda n: dict(watersheds=thousand, bodies=thousand,
                                      body_watersheds=grid(n))),
            (10**6, 7, lambda n: dict(villages=thousand, bodies=thousand,
                                      body_villages=grid(n))),
            (10**5, 8, lambda n: dict(points=[(-1, -1, -1)] * n)),
            (10**6, 8, lambda n: dict(bodies=thousand,
                                      points=[(-1, -1, -1)] * 1001,
                                      near=grid(n)))):
        yield 0, empty | change(good)
        yield bad, empty | change(good + 1)


def largest():
    """The largest numbers that are accepted, with results by hand."""
    n, area, people = 10_000, 10**9, 10**7
    d = SMALL | dict(
        slack=0, watersheds=[area], villages=[area] * n,
        rows=[(v, people, people, people, 0) for v in range(1, n + 1)],
        overlaps=[(1, v, area) for v in range(1, n + 1)], works=[],
        work_villages=[], bodies=[1, 10**10], body_watersheds=[],
        body_villages=[], points=[(-1, 10**9, 1), (10**10, -1, -1)],
        near=[(1, 1), (1, 2), (2, 1), (2, 2)], unit=1000)
    status, _, r = run(d)
    assert status == 0
    whole = 100 * people * n
    assert r["people"] == [(whole, whole, whole, 0)]
    assert r["people_shares"] == [(10_000, 10_000, 0)]
    assert r["double"] == [area * (n - 1)] and r["open"] == [0]
    assert r["rest"] == [0] * n
    # The first point has 10^15 m2.  Both take the larger body.
    assert r["point_body"] == [2, 2] and r["body_point"] == [0, 2]
    biggest = max(100 * people * area, 10_000 * whole, 10**15,
                  10_000 * area * n)
    assert biggest < 2**63
    print(f"largest numbers: as by hand, the largest product is {biggest:.0e}")


def lines_of_second():
    """Lines of second.py that a run can reach, from the compiled code."""
    code, todo = set(), [compile(open(second.__file__).read(),
                                 second.__file__, "exec")]
    skip = {"<module>", "read", "write", "flat", "write_results", "Refused",
            "__init__", "within", "known_or"}
    while todo:
        c = todo.pop()
        todo += [x for x in c.co_consts if hasattr(x, "co_code")]
        if c.co_name not in skip:
            code |= {n for _, _, n in c.co_lines() if n} - {c.co_firstlineno}
    return code


def main():
    reached = set()

    def trace(frame, event, _):
        if frame.f_code.co_filename != second.__file__:
            return None
        reached.add(frame.f_lineno)
        return trace

    rng = random.Random(20261227)
    combinations = set()
    sys.settrace(trace)
    for k in range(4000):
        if k == 1500:
            sys.settrace(None)
        d = some_input(rng)
        status, reason, r = run(d)
        assert status == 0, reason
        hold(d, r)
        same_in_any_order(rng, d, r)
        combinations.add(tuple(d[a] for a in ("parts", "carry", "unknown",
                                              "shared", "noarea", "keep")))
    print(f"random inputs: 4000, {len(combinations)} of 144 combinations of "
          "the arguments with few values")
    assert len(combinations) == len(list(product(*[range(n) for n in
                                                   (2, 3, 3, 2, 2, 2)])))
    for name, number in sorted(SEEN.items()):
        print(f"    {number:6} {name}")
        assert number, name

    counts = Counter()
    sys.settrace(trace)
    for want, change in refusals():
        d = SMALL | change
        status, reason, r = run(d)
        assert status == want, (want, status, reason, change)
        assert bool(r) == (status == 0) == (not reason)
        if status == 0:
            hold(d, r)
        counts[status] += 1
    sys.settrace(None)
    missed = lines_of_second() - reached
    for want, change in too_long():
        status, reason, _ = run(SMALL | change)
        assert status == want, (want, status, reason)
        counts[status] += 1
    print("refused and nearest accepted, by status:", dict(sorted(
        counts.items())))
    print("lines of the rule in second.py not reached:", sorted(missed))
    assert not missed
    largest()


def write_all(folder, n):
    os.makedirs(folder, exist_ok=True)
    rng = random.Random(1)
    inputs = [some_input(rng) for _ in range(n)]
    inputs += [SMALL | change for _, change in refusals()]
    for k, d in enumerate(inputs):
        write(d, os.path.join(folder, f"{k:05}.in"))
        with open(os.path.join(folder, f"{k:05}.out"), "w") as out:
            status, _, r = run(d)
            write_results(status, r, out)
    print(len(inputs), "inputs written")


if __name__ == "__main__":
    if sys.argv[1:2] == ["write"]:
        write_all(sys.argv[2], int(sys.argv[3]))
    else:
        main()
