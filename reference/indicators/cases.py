"""Random small inputs that reach every branch of the rule, and every kind of refusal.

usage: cases.py [COUNT] [SEED] [OUT_DIR]

Each input goes through second.py, and through `truth`, which works out each result with fractions
from the sentence of the rule that defines it, and shares no code with second.py. Each refusal is a
good input with one thing made wrong, and its neighbour on the good side of the limit has to pass.
The run fails if something in REACH never happens. With OUT_DIR, all inputs are written to
OUT_DIR/cases.txt in the format of second.py, and the results or `refused` to OUT_DIR/cases.out.
"""
import collections, copy, datetime as dt, math, pathlib, random, statistics, sys
from fractions import Fraction as F
from itertools import combinations
import second
from second import ARG_RANGE, DEFAULTS, M, RESULTS, YEARLY, Refused, empty

BIG = 10**14
seen = collections.Counter()
REACH = """mean, nothing present|mean, too few years|mean, a half rounded up|mean, a negative half rounded up|
trend, fewer than 5|trend, exactly 5|trend, S is 0|trend, all equal|trend, within the limit|trend, 1|trend, -1|trend, ties decide|
trend, a gap|trend, exactly at the limit|trend, crit is 0|slope, fewer than 2|slope, a gap|slope, odd|slope, even|slope, negative half|
slope is 0 with a trend|slope with no trend|drop takes all years|drop leaves one year|drop is 0|
total, a gap|total, a gap in the first year|total differs from yearly|
kharif share, too few years|kharif share, no rain|kharif share, a year with one of the two|kharif share above 1|
land share, no farmland|land share, farmland missing|land share, too few years|land share above 100%|
drought, too few known|drought, empty list|drought, unknown label|drought, exactly weeks|drought, one less than weeks|drought, more than 2 years|
drought 0|drought 1|drought 2|sure, cannot change|sure, could change|sure, all known|peak 0 and 1 differ|
spell, too few|spell, 0 counts|onset, too few|onset, one|onset, same day|onset, 31 December|onset, 1 March|
ndvi, no dates|ndvi, all missing|by 1, exactly dates|by 1, one less than dates|by 1, a year without dates|by 0 and 1 differ|
100 years|1 year|260 dates|largest areas|everything missing""".replace("\n", "").split("|")


def near(x):
    return math.floor(x + F(1, 2))


def line_of(r):
    return " ".join(str(r[k]) for k in RESULTS)


def average(x, least):
    v = [F(i) for i in x if i != M]
    if not v or len(v) < least:
        seen["mean, too few years" if v else "mean, nothing present"] += 1
        return M
    m = sum(v) / len(v)
    if m.denominator == 2:
        seen["mean, a half rounded up" if m > 0 else "mean, a negative half rounded up"] += 1
    return near(m)


def test(x, crit):
    v = [i for i in x if i != M]
    c = len(v)
    if c < 5:
        seen["trend, fewer than 5"] += 1
        return M
    s = sum((b > a) - (b < a) for a, b in combinations(v, 2))
    sizes = collections.Counter(v).values()
    # The variance with ties: c(c-1)(2c+5) less the same for each group, over 18.
    spread = F(sum(k * t * (t - 1) * (2 * t + 5) for k, t in [(1, c), *((-1, t) for t in sizes)]), 18)
    limit = F(crit, 10**8)
    seen["trend, exactly 5"] += c == 5
    seen["trend, a gap"] += c < len(x)
    seen["trend, crit is 0"] += crit == 0
    if len(set(v)) == 1:
        seen["trend, all equal"] += 1
        return 0
    if s == 0:
        seen["trend, S is 0"] += 1
        return 0
    square = (abs(s) - 1) ** 2 / spread
    seen["trend, exactly at the limit"] += square == limit
    seen["trend, ties decide"] += (square > limit) != ((abs(s) - 1) ** 2 / F(c * (c - 1) * (2 * c + 5), 18) > limit)
    if square <= limit:
        seen["trend, within the limit"] += 1
        return 0
    seen[f"trend, {1 if s > 0 else -1}"] += 1
    return 1 if s > 0 else -1


def sen(x):
    q = [F(b - a, j - i) for (i, a), (j, b) in combinations(list(enumerate(x)), 2) if M not in (a, b)]
    if not q:
        seen["slope, fewer than 2"] += 1
        return M
    seen["slope, a gap"] += M in x
    seen["slope, odd" if len(q) % 2 else "slope, even"] += 1
    m = 100 * statistics.median(q)
    seen["slope, negative half"] += m < 0 and m.denominator == 2
    return near(m)


def place(onset):
    return (dt.date(2021, *onset) - dt.date(2020, 12, 31)).days


def truth(w, a):
    n, least, crit = w["n"], a["least"], a["crit"]
    r = {f"{k}_mean": average(w[k], least) for k in ("rain", "runoff", "storage", "intensity")}
    r["rain_trend"] = test(w["rain"], crit)
    kept = [v for i, v in enumerate(w["intensity"], 1) if i <= n - a["drop"]]
    seen["drop takes all years"] += not kept
    seen["drop leaves one year"] += len(kept) == 1
    seen["drop is 0"] += a["drop"] == 0
    r["intensity_trend"], r["intensity_slope"] = test(kept, crit), sen(kept)
    totals = [M if M in w["storage"][:i] else sum(w["storage"][:i]) for i in range(1, n + 1)]
    r["ground_trend"] = test(totals if a["level"] == 1 else w["storage"], crit)
    if a["level"] == 1:
        seen["total, a gap in the first year"] += w["storage"][0] == M
        seen["total, a gap"] += M in w["storage"][1:]
        seen["total differs from yearly"] += r["ground_trend"] != second.trend(w["storage"], crit)

    use = [i for i in range(n) if w["kharif"][i] != M and w["rain"][i] != M]
    seen["kharif share, a year with one of the two"] += any((w["kharif"][i] == M) != (w["rain"][i] == M) for i in range(n))
    all_rain = sum(w["rain"][i] for i in use)
    r["kharif_share"] = M
    if len(use) < least:
        seen["kharif share, too few years"] += 1
    elif all_rain == 0:
        seen["kharif share, no rain"] += 1
    else:
        r["kharif_share"] = near(F(sum(w["kharif"][i] for i in use), all_rain) * 10_000)
        seen["kharif share above 1"] += r["kharif_share"] > 10_000
    for k in ("one", "two", "three"):
        v = [F(i) for i in w[k] if i != M]
        r[f"{k}_share"] = M
        if len(v) < least:
            seen["land share, too few years"] += 1
        elif w["farmland"] == M:
            seen["land share, farmland missing"] += 1
        elif w["farmland"] == 0:
            seen["land share, no farmland"] += 1
        else:       # percent of the farmland, in ten-thousandths
            r[f"{k}_share"] = near(sum(v) / len(v) / w["farmland"] * 100 * 10_000)
            seen["land share above 100%"] += r[f"{k}_share"] > 10**6

    known, unknown = [], 0
    for year in w["labels"]:
        if len(year) == 0 or set(year) - {0, 1, 2, 3}:
            seen["drought, unknown label" if year else "drought, empty list"] += 1
            unknown += 1
        else:
            known.append((sum(v == 2 for v in year), sum(v == 3 for v in year)))
    if len(known) < least:
        seen["drought, too few known"] += 1
        r["drought_category"] = r["drought_weeks"] = M
    else:
        dry = 0
        for m, s in known:
            dry += m + s >= a["weeks"]
            seen["drought, exactly weeks"] += m + s == a["weeks"]
            seen["drought, one less than weeks"] += m + s == a["weeks"] - 1
        seen["drought, more than 2 years"] += dry > 2
        possible = {min(2, dry + more) for more in range(unknown + 1)}      # whatever the unknown years were
        r["drought_category"] = min(2, dry)
        if a["sure"] == 1:
            seen["sure, all known" if not unknown else "sure, could change" if len(possible) > 1 else "sure, cannot change"] += 1
            if len(possible) > 1:
                r["drought_category"] = M
        seen[f"drought {r['drought_category']}"] += 1
        two, one = max(m for m, s in known) + max(s for m, s in known), max(m + s for m, s in known)
        r["drought_weeks"] = one if a["peak"] == 1 else two
        seen["peak 0 and 1 differ"] += one != two

    v = [i for i in w["spell"] if i != M]
    if len(v) < least:
        seen["spell, too few"] += 1
        r["spell_mean"] = r["spell_max"] = M
    else:
        seen["spell, 0 counts"] += 0 in v and max(v) > 0
        r["spell_mean"], r["spell_max"] = near(F(sum(v), len(v)) * 10_000), max(v)
    v = [o for o in w["onset"] if o != M]
    r["onset_range"] = r["onset_first"] = r["onset_last"] = M
    if len(v) < least:
        seen["onset, too few"] += 1
    else:
        seen["onset, one"] += len(v) == 1
        seen["onset, same day"] += len(v) > len(set(v))
        seen["onset, 31 December"] += (12, 31) in v
        seen["onset, 1 March"] += (3, 1) in v
        early, late = min(v), max(v)
        r["onset_range"] = place(late) - place(early)
        r["onset_first"], r["onset_last"] = (100 * m + d for m, d in (early, late))

    x = w["ndvi"]
    seen["ndvi, no dates"] += not x
    seen["ndvi, all missing"] += bool(x) and set(x) == {M}
    r["ndvi_mean"] = average(x, 1)
    if a["by"] == 1:
        groups = [[v for v, s in zip(x, w["season"]) if s == y] for y in range(1, n + 1)]
        for g in groups:
            c = sum(v != M for v in g)
            seen["by 1, exactly dates"] += c == a["dates"]
            seen["by 1, one less than dates"] += c == a["dates"] - 1
            seen["by 1, a year without dates"] += not g
        plain = second.trend(x, crit)
        x = [average(g, a["dates"]) for g in groups]
        seen["by 0 and 1 differ"] += M not in (plain, second.trend(x, crit)) and plain != second.trend(x, crit)
    r["ndvi_trend"], r["ndvi_slope"] = test(x, crit), sen(x)
    seen["slope is 0 with a trend"] += r["ndvi_trend"] in (1, -1) and r["ndvi_slope"] == 0
    seen["slope with no trend"] += r["ndvi_trend"] == 0 and r["ndvi_slope"] not in (0, M)

    seen["100 years"] += n == 100
    seen["1 year"] += n == 1
    seen["260 dates"] += len(w["ndvi"]) == 260
    seen["largest areas"] += w["one"].count(BIG) == n and w["farmland"] in (1, BIG)
    seen["everything missing"] += set(r.values()) == {M}
    return r


def series(rng, n, low, high):
    """Values with ties, trends, gaps or the ends of the range."""
    kind = rng.randrange(6)
    if kind == 0:
        v = [rng.randint(low, high) for _ in range(n)]
    elif kind == 1:
        base = rng.randint(low, high - 3)
        v = [base + rng.randrange(4) for _ in range(n)]
    elif kind in (2, 3):        # mostly rising or falling
        step, base = rng.randint(1, 3), rng.randint(max(low, -50), min(high, 50))
        v = [base + (step * i + rng.randint(-2, 2)) * (5 - 2 * kind) for i in range(n)]
        v = [min(high, max(low, i)) for i in v]
    elif kind == 4:
        v = [rng.choice([low, high]) for _ in range(n)]
    else:
        v = [rng.choice([low, high, 0])] * n
    holes = rng.choice([0, 0, 0.15, 0.5, 1 if rng.random() < 0.3 else 0])
    return [M if rng.random() < holes else i for i in v]


def random_args(rng):
    a = dict(DEFAULTS)
    if rng.random() < 0.85:
        a.update(least=rng.choice([1, 1, 2, 4, rng.randint(1, 100)]), drop=rng.choice([0, 0, 3, rng.randint(0, 12)]),
                 crit=rng.choice([DEFAULTS["crit"], DEFAULTS["crit"], 270_554_345, 0, 10**9, rng.randint(0, 10**9)]),
                 level=rng.randrange(2), weeks=rng.choice([1, 2, 5, 6, rng.randint(1, 53)]), sure=rng.randrange(2),
                 peak=rng.randrange(2), by=rng.randrange(2), dates=rng.choice([1, 2, 3, 20, rng.randint(1, 27)]))
    return a


def random_case(rng):
    n, a = rng.choice([1, 2, 3, 5, 6, 8, 9, 9, 10, 12]), random_args(rng)
    w = {"n": n, **{k: series(rng, n, *limits) for k, limits in YEARLY.items()}}
    if rng.random() < 0.3:      # areas and rain of like size, so that shares are ordinary
        w.update({k: series(rng, n, 0, 40) for k in ("rain", "kharif", "one", "two", "three")})
    if rng.random() < 0.05:
        w["rain"] = [0] * n
    w["farmland"] = rng.choice([M, 0, 1, 40, BIG, rng.randint(1, 100), rng.randint(1, BIG)])
    w["labels"] = []
    for _ in range(n):
        weeks = [rng.choice([0, 0, 1, 2, 3]) for _ in range(rng.choice([0, 5, 9, 20, 22, 53]) if rng.random() < 0.5 else 20)]
        if weeks and rng.random() < 0.1:
            weeks[rng.randrange(len(weeks))] = rng.choice([-1, 4, M, 10**15])
        w["labels"].append(weeks)
    few = [(3, 1), (12, 31), (6, 1)]
    w["onset"] = [M if rng.random() < 0.2 else rng.choice(few) if rng.random() < 0.3 else
                  (m := rng.randint(3, 12), rng.randint(1, second.DAYS[m])) for _ in range(n)]
    k = rng.choice([0, 3, 12, 30, 45])
    w["ndvi"] = series(rng, k, *rng.choice([(-10**6, 10**6), (0, 5)]))
    w["season"] = sorted(rng.randint(1, n) for _ in range(k))
    return w, a


def fixed_cases():
    """Inputs that chance does not give."""
    out = [(empty(n), dict(DEFAULTS)) for n in (1, 9, 100)]
    out.append((empty(9, ndvi=[1, 1, 1, 1, 1, 1, 1, 2, 3], season=[1] * 9), dict(DEFAULTS)))
    for c in range(5, 11):      # look for series whose limit is a whole number of hundred-millionths
        for _ in range(400):
            y = [fixed.randrange(c) for _ in range(c)]
            s, v = second.S_and_V(y)
            if s and v and (18 * (abs(s) - 1) ** 2 * 10**8) % v == 0 and (18 * (abs(s) - 1) ** 2 * 10**8) // v <= 10**9 - 1:
                at = 18 * (abs(s) - 1) ** 2 * 10**8 // v
                for crit in (max(0, at - 1), at, at + 1):
                    out.append((empty(c, rain=y), {**DEFAULTS, "crit": crit}))
                break
    for sign in (1, -1):        # the largest numbers
        top = {k: [high if sign > 0 else low] * 100 for k, (low, high) in YEARLY.items()}
        dates = [sign * 10**6 * (-1) ** (i // 130) for i in range(260)]
        for farmland in (1, BIG):
            for more in ({}, {"level": 1, "by": 1, "peak": 1, "drop": 0, "least": 100, "dates": 1}):
                w = {"n": 100, **top, "farmland": farmland, "labels": [[2] * 53] * 99 + [[3] * 53], "onset": [(3, 1)] * 99 + [(12, 31)],
                     "ndvi": dates, "season": [1 + i * 100 // 260 for i in range(260)]}
                out.append((w, {**DEFAULTS, **more}))
    w = empty(100, storage=[(-1) ** (i // 50) * 10**8 for i in range(100)], intensity=[30_000 * (i > 50) for i in range(100)])
    out.append((w, {**DEFAULTS, "level": 1, "drop": 99}))
    return out


def refusals(rng):
    """(reason, wrong input, good neighbour) for each limit of section 2."""
    n = 3
    base = {"n": n, **{k: [0] * n for k in YEARLY}, "farmland": 5, "labels": [[0]] * n, "onset": [(6, 1)] * n,
            "ndvi": [0] * 4, "season": [1, 1, 2, 3]}

    def but(**given):
        return {**copy.deepcopy(base), **given}

    out = []
    for k, (low, high) in ARG_RANGE.items():
        for wrong, good in ((low - 1, low), (high + 1, high)):
            out.append((f"argument {k}: range", (base, {**DEFAULTS, k: wrong}), (base, {**DEFAULTS, k: good})))
        out.append((f"argument {k}: range", (base, {**DEFAULTS, k: M}), (base, dict(DEFAULTS))))
    add = lambda reason, wrong, good: out.append((reason, (wrong, dict(DEFAULTS)), (good, dict(DEFAULTS))))
    for size, good in ((0, 1), (101, 100)):
        add("n: range", empty(size), empty(good))
    for k, (low, high) in YEARLY.items():
        for wrong, good in ((low - 1, low), (high + 1, high), (M + 1, M), (M - 1, M)):
            spot = rng.randrange(n)
            line = lambda v: [v if i == spot else 0 for i in range(n)]
            add(f"{k}: range", but(**{k: line(wrong)}), but(**{k: line(good)}))
        for size in (0, n - 1, n + 1):
            add(f"{k}: length", but(**{k: [0] * size}), base)
    for wrong, good in ((-1, 0), (BIG + 1, BIG), (M + 1, M)):
        add("farmland: range", but(farmland=wrong), but(farmland=good))
    add("labels: length", but(labels=[[0]] * (n - 1)), base)
    add("labels: length", but(labels=[[0]] * (n + 1)), base)
    add("labels: more than 53 weeks", but(labels=[[0], [0] * 54, [0]]), but(labels=[[0], [0] * 53, [0]]))
    add("onset: length", but(onset=[(6, 1)] * (n + 1)), base)
    days = {(2, 28): (3, 1), (2, 29): (3, 1), (13, 1): (12, 1), (6, 31): (6, 30), (12, 32): (12, 31), (6, 0): (6, 1), (3, 32): (3, 31),
            (4, 31): (4, 30), (9, 31): (9, 30), (11, 31): (11, 30), (0, 5): (5, 5), (1, 1): (10, 31)}
    for wrong, good in days.items():
        add("onset: not a day", but(onset=[(6, 1), M, wrong]), but(onset=[(6, 1), M, good]))
    add("ndvi: more than 260 dates", but(ndvi=[0] * 261, season=[1] * 261), but(ndvi=[0] * 260, season=[1] * 260))
    for wrong, good in ((-10**6 - 1, -10**6), (10**6 + 1, 10**6), (M + 1, M)):
        add("ndvi: range", but(ndvi=[0, 0, 0, wrong]), but(ndvi=[0, 0, 0, good]))
    for size in (3, 5):
        add("season: length", but(season=[1] * size), base)
    for wrong, good in (([0, 1, 2, 3], [1, 1, 2, 3]), ([1, 1, 2, 4], [1, 1, 2, 3]), ([1, 1, 2, M], [1, 1, 2, 2])):
        add("season: range", but(season=wrong), but(season=good))
    add("season: falls", but(season=[1, 3, 2, 3]), but(season=[1, 3, 3, 3]))
    return out


if __name__ == "__main__":
    count = int(sys.argv[1]) if len(sys.argv) > 1 else 6000
    seed = int(sys.argv[2]) if len(sys.argv) > 2 else 1
    rng, fixed = random.Random(seed), random.Random(7)
    wrong, kept = [], []
    cases = fixed_cases() + [random_case(rng) for _ in range(count)]
    given = {k: set() for k in ("level", "sure", "peak", "by")}
    for i, (w, a) in enumerate(cases):
        got, expected = second.indicators(w, a), truth(w, a)
        for k in given:
            given[k].add(a[k])
        wrong += [(i, k, got[k], expected[k]) for k in RESULTS if got[k] != expected[k]]
        kept.append((w, a, line_of(expected)))
    reasons = collections.Counter()
    for reason, (w, a), (gw, ga) in refusals(rng):
        try:
            second.indicators(w, a)
            wrong.append((reason, "was not refused"))
        except Refused as e:
            reasons[str(e)] += 1
            if str(e) != reason:
                wrong.append((reason, "was refused for", str(e)))
        try:
            good = second.indicators(gw, ga)
            if good != truth(gw, ga):
                wrong.append((reason, "the good neighbour gives another result"))
        except Refused as e:
            wrong.append((reason, "the good neighbour was refused", str(e)))
        kept.append((w, a, "refused"))
        kept.append((gw, ga, line_of(truth(gw, ga))))
    text = f"{len(kept)}\n" + "".join(second.as_text(w, a) for w, a, _ in kept)
    back = second.from_text(text)
    wrong += [("text", i) for i, ((w, a), (v, b, _)) in enumerate(zip(back, kept)) if (w, a) != (v, b)]
    results = [second.answer(w, a) for w, a in back]
    wrong += [("text", i, "another result") for i, (r, (_, _, e)) in enumerate(zip(results, kept)) if r != e]
    if len(sys.argv) > 3:
        out = pathlib.Path(sys.argv[3])
        out.mkdir(parents=True, exist_ok=True)
        (out / "cases.txt").write_text(text)
        (out / "cases.out").write_text("\n".join(results) + "\n")
    never = [k for k in REACH if not seen[k]] + [k for k, v in given.items() if v != {0, 1}]
    for w in wrong[:10]:
        print("WRONG", *w)
    for k in never:
        print("NEVER REACHED:", k)
    print(f"{len(cases)} inputs of {len(RESULTS)} results each, {sum(reasons.values())} refusals of {len(reasons)} kinds with their neighbours, "
          f"{len(REACH)} branches, {len(wrong)} wrong, {len(never)} never reached")
    print("rarest:", ", ".join(f"{k} {seen[k]}" for k in sorted(REACH, key=seen.get)[:6]))
    sys.exit(bool(wrong or never))
