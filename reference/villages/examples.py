"""The 18 worked examples of the rule, as tests of second.py."""
from second import run, village_shares

BASE = dict(slack=0, parts=0, carry=0, first=2020, last=2022, unknown=0,
            shared=1, have=1, least=100, unit=1, noarea=0, keep=0,
            watersheds=[10], villages=[], rows=[], overlaps=[], works=[],
            work_villages=[], bodies=[], body_watersheds=[], body_villages=[],
            points=[], near=[])


def ok(**changes):
    status, reason, r = run(BASE | changes)
    assert status == 0, reason
    return r


def status(**changes):
    code, _, r = run(BASE | changes)
    assert bool(r) == (code == 0)
    return code


def equal(got, want):
    assert got == want, (got, want)


NONE = (-1,) * 4


def ex01():
    town = [(900, 700, 90, 0), (500, 390, 60, 0), (400, 310, 30, 0)]
    twice = [(1000, 600, 200, 100)] * 2
    gap = (400, 300, -1, 20)
    for rows, parts, counts, shares in (
            (twice, 0, twice[0], (6000, 2000, 1000, 3000)),
            (twice, 1, (2000, 1200, 400, 200), (6000, 2000, 1000, 3000)),
            (town, 0, town[0], (7777, 1000, 0, 1000)),
            (town, 1, (1800, 1400, 180, 0), (7777, 1000, 0, 1000)),
            ([(0, 0, 0, 0)], 0, (0, 0, 0, 0), NONE),
            ([(0, 0, 0, 0)], 1, (0, 0, 0, 0), NONE),
            ([], 0, NONE, NONE), ([], 1, NONE, NONE),
            ([NONE], 0, NONE, NONE), ([NONE], 1, NONE, NONE),
            ([gap], 0, gap, (7500, -1, 500, -1)),
            ([gap], 1, gap, (7500, -1, 500, -1))):
        r = ok(parts=parts, villages=[5], rows=[(1, *x) for x in rows])
        equal(r["counts"], [counts])
        equal(r["village_shares"], [shares])


def ex02():
    equal(village_shares((3, 0, 1, 1))[1:], (3333, 3333, 6666))
    equal(village_shares((7, 0, 1, 1))[1:], (1428, 1428, 2857))


THREE = dict(watersheds=[1000, 500, 300], villages=[800, 600, 600, 200],
             overlaps=[(1, 1, 600), (1, 2, 250), (1, 3, 250), (2, 1, 200),
                       (2, 2, 350), (2, 3, 350)])
PEOPLE = THREE | dict(rows=[(1, 1000, 600, 200, 100), (2, 300, 150, 100, 0),
                            (3, 300, 90, 0, 0), (4, 50, 5, 5, 5)])


def ex03():
    r = ok(**THREE)
    equal(r["overlap_share"], [6000, 2500, 2500, 4000, 7000, 7000])
    equal(r["main"], [1, 2, 0])
    equal(r["home"], [1, 2, 2, 0])
    equal(r["open"], [0, 0, 300])
    equal(r["double"], [100, 400, 0])


def ex04():
    r = ok(**PEOPLE)
    equal(r["people"], [(100000, 55000, 19166, 7500),
                        (60000, 29000, 10833, 2500), NONE])
    equal(r["people_shares"], [(5500, 1916, 750), (4833, 1805, 416),
                               (-1, -1, -1)])
    equal(r["rest"], [0, 0, 0, 5000])


def ex05():
    r = ok(**PEOPLE, carry=1)
    equal(r["people"], [(160000, 84000, 30000, 10000)] * 2 + [NONE])
    equal(r["people_shares"][:2], [(5250, 1875, 625)] * 2)
    equal(r["rest"], [-1] * 4)


def ex06():
    r = ok(**PEOPLE, carry=2)
    equal(r["people"], [(100000, 60000, 20000, 10000),
                        (60000, 24000, 10000, 0), NONE])
    equal(r["people_shares"][:2], [(6000, 2000, 1000), (4000, 1666, 0)])
    equal(r["rest"], [0, 0, 0, 5000])


def ex07():
    r = ok(watersheds=[1, 1, 1], villages=[3], rows=[(1, 1, 0, 0, 0)],
           overlaps=[(1, 1, 1), (2, 1, 1), (3, 1, 1)])
    equal([p[0] for p in r["people"]], [33] * 3)
    equal(r["rest"], [1])


def ex08():
    case = dict(watersheds=[5, 5], villages=[9], rows=[(1, 10, 0, 0, 0)],
                overlaps=[(1, 1, 5), (2, 1, 5)])
    equal(status(**case), 5)
    r = ok(**case, slack=1)
    equal([p[0] for p in r["people"]], [500] * 2)
    equal(r["rest"], [0])


def ex09():
    r = ok(villages=[5, 5], rows=[(1, 10, 5, 1, 0), (2, *NONE)],
           overlaps=[(1, 1, 5), (1, 2, 5)])
    equal((r["people"], r["gaps"]), ([(1000, 500, 100, 0)], [1]))
    r = ok(villages=[5], rows=[(1, *NONE)], overlaps=[(1, 1, 5)])
    equal((r["people"], r["gaps"]), ([NONE], [1]))


def ex10():
    listed = [([1], 2020, 2), ([1], 2020, 0), ([1], 2022, 1), ([1], 2023, 1),
              ([1], -1, 1), ([], 2021, 3), ([2], 2021, 0), ([1, 2], 2021, 4)]
    villages = dict(villages=[5, 5], works=[(0, y, c) for _, y, c in listed],
                    work_villages=[(i, v) for i, (vs, _, _)
                                   in enumerate(listed, 1) for v in vs])
    for unknown, shared, five, total in (
            (0, 1, (1, 1, 0, 1, 5), 6), (1, 1, (1, 1, 0, 1, 5), 6),
            (2, 1, (1, 1, 2, 1, 3), 4), (0, 0, (1, 1, 0, 1, 5), 5),
            (1, 0, (1, 1, 0, 1, 5), 5), (2, 0, (1, 1, 2, 1, 3), 3)):
        r = ok(**villages, unknown=unknown, shared=shared)
        equal(r["village_five"], five)
        equal(sum(r["village_total"]), total)
        # The work in two villages has one watershed, the first.
        r = ok(watersheds=[5, 5], unknown=unknown, shared=shared,
               works=[(w[0] if w else 0, y, c) for w, y, c in listed])
        equal(r["watershed_five"], five)
        equal(sum(r["watershed_total"]), five[4])
    r = ok(**villages)
    equal(r["village_total"][0], 4)
    equal(r["village_works_shares"][0],
          (2500, 2500, 2500, 0, 2500, 0, 0, 0))
    equal(r["village_works"][0][2], (0, 1, 0, 0, 0, 0, 0, 0))
    r = ok(**villages, shared=0)
    equal(r["village_total"], [4, 1])


def ex11():
    for number, low in ((99, 1), (100, 0), (0, 1)):
        equal(ok(works=[(1, 2020, 1)] * number)["low"], [low])
        equal(ok(works=[(1, 2020, 1)] * number, least=0)["low"], [0])


def ex12():
    r = ok(have=0, villages=[5])
    for name in ("watershed", "village"):
        equal(r[name + "_five"], (-1,) * 5)
        equal(r[name + "_works"], [[(-1,) * 8] * 3])
        equal(r[name + "_total"], [-1])
        equal(r[name + "_works_shares"], [(-1,) * 8])
    equal(r["low"], [-1])
    r = ok(villages=[5])
    for name in ("watershed", "village"):
        equal(r[name + "_five"], (0,) * 5)
        equal(r[name + "_works"], [[(0,) * 8] * 3])
        equal(r[name + "_total"], [0])
        equal(r[name + "_works_shares"], [(-1,) * 8])
    equal(r["low"], [1])


TWO = dict(bodies=[2000, 30000], near=[(1, 1), (1, 2)])


def ex13():
    equal(ok(**TWO, points=[(-1, -1, -1)])["point_body"], [1])
    equal(ok(**TWO, points=[(-1, -1, -1)], noarea=1)["point_body"], [0])


def ex14():
    equal(ok(**TWO, points=[(-1, 60, 2000)])["point_body"], [1])
    equal(ok(**TWO, points=[(-1, 60, 2000)], unit=1000)["point_body"], [2])


def ex15():
    r = ok(bodies=[10000] * 2, points=[(20000, -1, -1)], near=[(1, 1), (1, 2)])
    equal(r["point_body"], [1])


def ex16():
    case = dict(bodies=[10000, 14000], noarea=1,
                points=[(8000, -1, -1), (10500, -1, -1), (-1, -1, -1)],
                near=[(1, 1), (1, 2), (2, 1), (3, 1)])
    r = ok(**case)
    equal((r["point_body"], r["body_point"]), ([1, 1, 1], [2, 0]))
    r = ok(**case, keep=1)
    equal((r["point_body"], r["body_point"]), ([1, 1, 1], [1, 0]))


def ex17():
    equal(status(watersheds=[1000], villages=[800],
                 overlaps=[(1, 1, 600), (1, 1, 20)]), 5)
    equal(status(watersheds=[9, 9], villages=[10],
                 overlaps=[(2, 1, 5), (1, 1, 5)]), 5)
    equal(status(villages=[5], rows=[(1, 100, 101, 0, 0)]), 4)
    equal(status(villages=[5], rows=[(1, 100, 0, 60, 50)]), 4)


def ex18():
    r = ok()
    for name, want in (("main", 0), ("open", 10), ("double", 0),
                       ("people", NONE), ("gaps", 0), ("watershed_total", 0)):
        equal(r[name], [want])


def main():
    tests = [f for name, f in sorted(globals().items())
             if name[:2] == "ex" and name[2:].isdigit()]
    for test in tests:
        test()
    assert len(tests) == 18
    print("18 worked examples: all as in the rule")


if __name__ == "__main__":
    main()
