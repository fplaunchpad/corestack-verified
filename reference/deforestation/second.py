"""Second program for pipeline D, risk of deforestation, written from the words of
experiments/pipelines/D/rule.md.

Every figure is a whole number. numpy only selects and counts pixels (counts stay far below 63 bits).
Everything that multiplies areas, rates or powers uses Python's integers, which have no limit.
"""
import sys
from math import lcm

import numpy as np

P = 625_000_000          # mm2, the area of a pixel and the most it can lose
CLASSES = 30
FAR = 100_000            # largest distance, m
MOST = 16_777_216        # most pixels
NAMES = ("inside", "division", "s1", "s2", "s3", "d1", "d2", "d3")


class Refused(ValueError):
    """An input outside section 2 of the rule (status 1)."""


# --- inputs ---------------------------------------------------------------------------------------

def _whole(name, v, low, high):
    if isinstance(v, (bool, np.bool_)) or not isinstance(v, (int, np.integer)):
        raise Refused(f"{name} is not a whole number")
    if not low <= v <= high:
        raise Refused(f"{name} = {v} is not from {low} to {high}")
    return int(v)


def _column(name, v):
    a = np.asarray(v)
    if a.ndim != 1:
        raise Refused(f"{name} is not a list")
    if a.dtype.kind in "iu":
        return a
    a = np.asarray(v, dtype=object)
    if not all(isinstance(x, (int, np.integer)) and not isinstance(x, bool) for x in a):
        raise Refused(f"{name} has a value that is not a whole number")
    return a


def _within(name, a, low, high, used):
    bad = used & ((a < low) | (a > high)).astype(bool)
    if bad.any():
        i = int(np.flatnonzero(bad)[0])
        raise Refused(f"{name} of pixel {i} is {a[i]}, not from {low} to {high}")


def _clean(a, used):
    """The values that are read, as int64; 0 where the rule does not read the value."""
    out = np.zeros(len(a), dtype=np.int64)
    out[used] = a[used].astype(np.int64)
    return out


def checked(pixels, years, gap, ahead):
    """The inputs of section 2, or Refused with the reason."""
    if len(years) != 3:
        raise Refused("there are not three years")
    t1, t2, t3 = (_whole(f"T{i + 1}", y, -10**30, 10**30) for i, y in enumerate(years))
    if not t1 < t2 < t3:
        raise Refused("the years do not rise")
    if t3 - t1 > 100:
        raise Refused("T3 - T1 is more than 100")
    gap = _whole("gap", gap, 0, 2)
    ahead = _whole("ahead", ahead, 1, 100)
    col = {k: _column(k, pixels[k]) for k in NAMES}
    n = len(col["inside"])
    if any(len(a) != n for a in col.values()):
        raise Refused("the columns have different lengths")
    if not 1 <= n <= MOST:
        raise Refused(f"there are {n} pixels, not from 1 to {MOST}")
    everywhere = np.ones(n, dtype=bool)
    _within("inside", col["inside"], 0, 1, everywhere)
    inside = _clean(col["inside"], everywhere) == 1
    _within("division", col["division"], 0, 999, inside)
    out = {"inside": inside, "division": _clean(col["division"], inside)}
    for y in "123":
        s, d = col["s" + y], col["d" + y]
        _within("s" + y, s, -1, 1, inside)
        state = _clean(s, inside)
        forest, bare = inside & (state == 1), inside & (state == 0)
        _within(f"d{y} (forest)", d, 25, FAR, forest)
        _within(f"d{y} (no forest)", d, 0, 0, bare)
        out["s" + y], out["d" + y] = state, _clean(d, forest | bare)
    return out, (t1, t2, t3), gap, ahead


# --- sections 3 to 5 ------------------------------------------------------------------------------

def losses(px, a, b):
    """Masks (counted, lost) of the period from year a to year b, each given as 1, 2 or 3."""
    sa, sb = px[f"s{a}"], px[f"s{b}"]
    counted = px["inside"] & (sa == 1) & (sb >= 0)
    return counted, counted & (sb == 0)


def threshold(distances):
    """N, or None when no pixel was lost."""
    d = np.asarray(distances, dtype=np.int64)
    if len(d) == 0:
        return None
    m = int(d.min())
    seen, every = 0, len(d)
    for k, count in enumerate(np.bincount((d - m) // 25).tolist()):
        seen += count
        if 1000 * seen >= 995 * every:
            return m + 25 * k + 12


def limits(n):
    """For i = 1 to 29, the smallest whole distance at or above limit i."""
    out = []
    for i in range(1, CLASSES):
        want = n ** (29 - i) * 25 ** i
        low, high = 25, n                    # high is at or above the limit, always
        while low < high:
            mid = (low + high) // 2
            if mid ** 29 >= want:
                high = mid
            else:
                low = mid + 1
        out.append(low)
    return out


def class_of(d, n):
    """Class of one distance of 25 or more."""
    if d >= n:
        return 1
    return next(i + 1 for i in range(1, CLASSES) if d ** 29 >= n ** (29 - i) * 25 ** i)


def classes(d, n):
    """Class of each distance. Distances below 25 (no forest) get 0."""
    # class 1 from N on; a distance is one class nearer for each limit that it does not reach
    rising = np.array(sorted(limits(n) + [n]), dtype=np.int64)
    above = np.searchsorted(rising, d, side="right")      # limits, N included, that are reached
    return np.where(d >= 25, CLASSES + 1 - above, 0)


# --- section 6 ------------------------------------------------------------------------------------

def fitted(cls, division, counted, lost):
    """{(class, division): (L, A)} in rising order, for regions with at least one counted pixel."""
    key = cls * 1000 + division
    size = (CLASSES + 1) * 1000
    a = np.bincount(key[counted], minlength=size)
    l = np.bincount(key[lost], minlength=size)
    return {(int(k) // 1000, int(k) % 1000): (int(l[k]), int(a[k])) for k in np.flatnonzero(a)}


def rate(region, table, gap):
    """(class the rate came from, L, A), or None when the region has no rate."""
    c, _ = region
    if region in table:
        return (c, *table[region])
    present = sorted({k for k, _ in table})
    if not present:
        return None
    if c not in present:
        if gap == 0:
            return None
        if gap == 1:
            c = min(present, key=lambda k: (abs(k - c), -k))
        else:
            above = [k for k in present if k > c]
            c = above[0] if above else present[-1]
    same = [v for (k, _), v in table.items() if k == c]
    return c, sum(l for l, _ in same), sum(a for _, a in same)


# --- section 7 ------------------------------------------------------------------------------------

def spread(regions, total):
    """Densities of the regions [(pixels, L, A)], or None when total is more than the room."""
    if total > P * sum(n for n, l, _ in regions if l > 0):
        return None
    if total == 0:
        return [0] * len(regions)
    common = lcm(*(a for _, _, a in regions))
    weight = [l * (common // a) for _, l, a in regions]       # rates over one denominator
    full = set()
    while True:
        left = total - P * sum(regions[r][0] for r in full)
        share = sum(n * weight[r] for r, (n, _, _) in enumerate(regions) if r not in full)
        join = {r for r in range(len(regions))
                if r not in full and weight[r] > 0 and left * weight[r] >= P * share}
        if not join:
            break
        full |= join
    return [P if r in full else (left * weight[r] // share if weight[r] else 0)
            for r in range(len(regions))]


# --- section 8 ------------------------------------------------------------------------------------

def _stage(px, n, gap, base, period, start, total):
    counted, lost = period
    table = fitted(base, px["division"], counted, lost)
    state = px[f"s{start}"]
    can = px["inside"] & (state == 1)
    key = classes(px[f"d{start}"], n) * 1000 + px["division"]
    count = np.bincount(key[can], minlength=(CLASSES + 1) * 1000)
    keys = np.flatnonzero(count)
    regions = [((int(k) // 1000, int(k) % 1000), int(count[k])) for k in keys]
    out = {"table": [(*r, l, a) for r, (l, a) in table.items()],
           "regions": [(*r, c) for r, c in regions], "total": total}
    rates = [rate(r, table, gap) for r, _ in regions]
    if None in rates:
        r = regions[rates.index(None)][0]
        return {"status": 3, "reason": f"class {r[0]}, division {r[1]} has no rate", **out}
    density = spread([(c, l, a) for (_, c), (_, l, a) in zip(regions, rates)], total)
    if density is None:
        return {"status": 4, "reason": "the amount is more than the room", **out}
    look = np.zeros((CLASSES + 1) * 1000, dtype=np.int64)
    look[keys] = density
    pixels = np.where(can, look[key], np.where(px["inside"] & (state == 0), 0, -1))
    rest = total - sum(c * q for (_, c), q in zip(regions, density))
    return {"status": 0, **out, "origins": rates, "densities": density,
            "pixels": pixels, "rest": rest}


def calculate(pixels, years, gap, ahead):
    """The whole calculation. `pixels` maps each of NAMES to a list or array."""
    try:
        px, (t1, _, t3), gap, ahead = checked(pixels, years, gap, ahead)
    except Refused as e:
        return {"status": 1, "reason": str(e)}
    whole = losses(px, 1, 3)
    n = threshold(px["d1"][whole[1]])
    if n is None:
        return {"status": 2, "reason": "no pixel was lost from T1 to T3"}
    base = classes(px["d1"], n)
    seen = int(losses(px, 2, 3)[1].sum())
    expected = P * ahead * int(whole[1].sum()) // (t3 - t1)
    return {"status": 0, "N": n, "n": len(px["inside"]),
            "test": _stage(px, n, gap, base, losses(px, 1, 2), 2, P * seen),
            "application": _stage(px, n, gap, base, whole, 3, expected)}


# --- files ----------------------------------------------------------------------------------------
#
# Input, whole numbers only, one or more cases after each other:
#     T1 T2 T3 gap ahead n
#     inside division s1 s2 s3 d1 d2 d3        n lines, one for each pixel
#
# Result, for each case:
#     case STATUS
#     N NUMBER                                 only with status 0, as is everything below
#     test STATUS TOTAL                        then the lines f, r and rest of the test
#     f CLASS DIVISION L A                     the fitted table
#     r CLASS DIVISION PIXELS                  a region of the prediction. With stage status 0 also
#                                              FROM L A DENSITY: the class of its rate, the rate, the density
#     rest NUMBER                              only with stage status 0
#     application STATUS TOTAL                 the same for the application
#     p TEST APPLICATION                       n lines, the density of each pixel; x for a refused stage

def read_cases(path):
    with open(path, "rb") as f:
        a = np.fromstring(f.read(), dtype=np.int64, sep=" ")
    at = 0
    while at < len(a):
        t1, t2, t3, gap, ahead, n = (int(v) for v in a[at:at + 6])
        body = a[at + 6: at + 6 + 8 * n].reshape(n, 8)
        yield dict(zip(NAMES, body.T)), (t1, t2, t3), gap, ahead
        at += 6 + 8 * n


def different(cols):
    """The different rows of some columns: where each is first, the row of each pixel, and how often it occurs."""
    group = np.zeros(len(cols[0]), dtype=np.int64)
    for c in cols:
        values, code = np.unique(c, return_inverse=True)
        _, group = np.unique(group * len(values) + code, return_inverse=True)
    _, first, times = np.unique(group, return_index=True, return_counts=True)
    return first, group, times


def case_text(pixels, years, gap, ahead):
    """The text of one case. Rows that are equal are formatted once, so large maps are quick."""
    cols = [np.asarray(pixels[k], dtype=np.int64) for k in NAMES]
    n = len(cols[0])
    first, group, _ = different(cols)
    rows = [b" ".join(b"%d" % int(c[i]) for c in cols) + b"\n" for i in first]
    return b"%d %d %d %d %d %d\n" % (*years, gap, ahead, n) + b"".join([rows[g] for g in group.tolist()])


def result_text(r):
    out = [f"case {r['status']}"]
    if r["status"] == 0:
        out.append(f"N {r['N']}")
        columns = []
        for name in ("test", "application"):
            s = r[name]
            out.append(f"{name} {s['status']} {s['total']}")
            out += ["f %d %d %d %d" % row for row in s["table"]]
            if s["status"]:
                out += ["r %d %d %d" % row for row in s["regions"]]
                columns.append(None)
            else:
                out += ["r %d %d %d %d %d %d %d" % (*row, *o, q)
                        for row, o, q in zip(s["regions"], s["origins"], s["densities"])]
                out.append(f"rest {s['rest']}")
                columns.append(s["pixels"].tolist())
        n = r["n"]
        a, b = (c if c is not None else ["x"] * n for c in columns)
        out += [f"p {u} {v}" for u, v in zip(a, b)]
    return "\n".join(out) + "\n"


if __name__ == "__main__":
    if len(sys.argv) != 2:
        sys.exit("usage: second.py CASES > RESULTS")
    for case in read_cases(sys.argv[1]):
        sys.stdout.write(result_text(calculate(*case)))
