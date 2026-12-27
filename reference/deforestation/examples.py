"""The thirty worked examples of rule.md, section 9, and the other figures its text gives."""
import numpy as np

import second as S

P = S.P


def check(name, got, want):
    if got != want:
        raise AssertionError(f"{name}: {got}, not {want}")


def column(n, **given):
    base = dict(inside=1, division=1, s1=1, s2=1, s3=1, d1=25, d2=25, d3=25)
    return {k: given.get(k, [v] * n) for k, v in base.items()}


def small_map(s3_9=1):
    s1 = [1] * 10 + [0, 0]
    d1 = [25] * 4 + [50] * 4 + [100] * 2 + [0, 0]
    s3 = [0, 0, 1, 1, 0, 1, 1, 1, s3_9, 1, 0, 1]
    d3 = [0, 0, 25, 25, 0, 25, 50, 50, 75, 100, 0, 25]
    return column(12, s1=s1, d1=d1, s2=s1, d2=d1, s3=s3, d3=d3)


def run():
    # 1 to 5
    px = column(5, s1=[1, 1, 1, -1, 0], s3=[0, 1, -1, 0, 1], d1=[25, 25, 25, 0, 0], d3=[0, 25, 0, 0, 25])
    counted, lost = S.losses(S.checked(px, (0, 5, 10), 0, 1)[0], 1, 3)
    check("1-5 counted", counted.tolist(), [True, True, False, False, False])
    check("1-5 lost", lost.tolist(), [True, False, False, False, False])
    # 6 to 11
    for number, d, want in ((6, [], None), (7, [40] * 3, 52), (8, [25] * 199 + [50], 37),
                            (9, [25] * 198 + [50] * 2, 62), (10, [25] * 90 + [50] * 9 + [100], 112),
                            (11, [25] * 35 + [50] * 164 + [80], 62)):
        check(number, S.threshold(d), want)
    check("6 whole", S.calculate(column(2), (0, 5, 10), 0, 1)["status"], 2)
    # section 5 and 12 to 14
    check("limits", S.limits(137), [130, 122, 115, 109, 103, 97, 91, 86, 81, 77, 72, 68, 64, 61, 57, 54,
                                    51, 48, 45, 43, 40, 38, 36, 34, 32, 30, 29, 27, 25])
    for number, n, want in (
            (12, 137, {25: 30, 26: 30, 35: 25, 50: 19, 55: 17, 100: 7, 129: 3, 130: 2, 136: 2, 137: 1, 138: 1}),
            (13, 1000, {25: 30, 35: 28, 50: 25, 55: 24, 70: 22, 100: 20, 125: 18, 999: 2, 1000: 1, 5000: 1}),
            (14, 37, {25: 30, 26: 28, 30: 17, 35: 6, 36: 4, 37: 1})):
        check(number, {d: S.class_of(d, n) for d in want}, want)
        check(f"{number} array", S.classes(np.array(list(want)), n).tolist(), list(want.values()))
    # 15 to 19
    table = {(5, 1): (1, 10), (5, 2): (3, 30), (9, 1): (8, 10)}
    five, nine = (5, 4, 40), (9, 8, 10)
    for number, region, want in ((15, (5, 3), [five] * 3), (16, (6, 1), [None, five, nine]),
                                 (17, (7, 1), [None, nine, nine]), (18, (3, 1), [None, five, five]),
                                 (19, (12, 1), [None, nine, nine])):
        check(number, [S.rate(region, table, g) for g in (0, 1, 2)], want)
    # 20 to 28
    two = [(10, 1, 10), (10, 5, 10)]
    four = [(10, 1, 100), (10, 3, 100), (10, 1, 10), (10, 5, 10)]
    for number, regions, total, want, rest in (
            (20, two, 2 * 10**9, [33_333_333, 166_666_666], 10),
            (21, two, 7_500_000_000, [125_000_000, P], 0),
            (22, two, 8 * 10**9, [175_000_000, P], 0),
            (23, two, 12_500_000_000, [P, P], 0),
            (24, two, 12_500_000_001, None, None),
            (25, [(10, 0, 10), (10, 5, 10)], 7 * 10**9, None, None),
            (26, [(10, 0, 10)] * 2, 0, [0, 0], 0),
            (27, four, 22 * 10**9, [325_000_000, P, P, P], 0),
            (28, [(3, 1, 3), (4, 2, 7)], 10**9, [155_555_555, 133_333_333], 3)):
        got = S.spread(regions, total)
        check(number, got, want)
        if got:
            check(f"{number} rest", total - sum(r[0] * q for r, q in zip(regions, got)), rest)
    # 29
    px = column(14, s3=[0] * 7 + [1] * 7, d3=[0] * 7 + [25] * 7)
    check(29, S.calculate(px, (0, 1, 3), 0, 1)["application"]["total"], 1_458_333_333)
    # 30, and the same with pixel 9 not known in T3
    r = S.calculate(small_map(), (2005, 2010, 2015), 0, 1)
    a = r["application"]
    dens = [0, 0, 37_500_000, 37_500_000, 0, 37_500_000, 18_750_000, 18_750_000, 0, 0, 0, 37_500_000]
    check("30", (r["N"], a["table"], a["total"], a["rest"], a["pixels"].tolist()),
          (62, [(1, 1, 0, 2), (8, 1, 1, 4), (30, 1, 2, 4)], 187_500_000, 0, dens))
    r = S.calculate(small_map(-1), (2005, 2010, 2015), 0, 1)
    b = r["application"]
    dens[8] = -1
    check("30 unknown", (r["N"], b["table"], b["total"], b["rest"], b["pixels"].tolist()),
          (62, [(1, 1, 0, 1), (8, 1, 1, 4), (30, 1, 2, 4)], 187_500_000, 0, dens))
    print("examples: all 30 agree")


if __name__ == "__main__":
    run()
