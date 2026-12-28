"""The rule of ../rule_2.md in Python, with whole numbers. A test, not a proof."""
from math import isqrt

P = 625_000_000               # mm2 of a pixel
M = -10 ** 18                 # no figure


def nearest(a, b): return (2 * a + b) // (2 * b)
def side(hectares): return isqrt(10_000 * hectares) // 25
def place(p, g): return (2 * p + 1 + g) // (2 * g)


def cells(inside, g, whole):
    """The kept cells in order, as (row, column, pixels), and the number of all cells with a pixel."""
    n = {}
    for r, line in enumerate(inside):
        for c, v in enumerate(line):
            if v: k = place(r, g), place(c, g); n[k] = n.get(k, 0) + 1
    top = max(n.values(), default=0)
    keep = [(a, b, m) for (a, b), m in sorted(n.items()) if (m == g * g if whole else 1000 * m > 999 * top)]
    return keep, len(n)


def residuals(inside, loss, density, g, whole=0):
    keep, found = cells(inside, g, whole)
    number = {(a, b): i + 1 for i, (a, b, _) in enumerate(keep)}
    which = [[number.get((place(r, g), place(c, g)), 0) if v else 0 for c, v in enumerate(line)] for r, line in enumerate(inside)]
    t = {i: [0, 0, 0] for i in number.values()}
    for r, line in enumerate(which):
        for c, i in enumerate(line):
            if i and loss[r][c] >= 0 and density[r][c] >= 0:
                t[i][0] += 1; t[i][1] += P * loss[r][c]; t[i][2] += density[r][c]
    return found, [(i + 1, a, b, m, *t[i + 1], t[i + 1][2] - t[i + 1][1]) for i, (a, b, m) in enumerate(keep)], which


def review(s1, first, second):
    if second == 1: return 3
    if second == -1: return -1
    if first == 1: return 2
    if first == -1: return -1
    return s1


def compare(pixels):
    """pixels: (inside, forest at the start, loss, density)."""
    able = [(l, d) for i, s, l, d in pixels if i and s == 1]
    use = [(l, d) for l, d in able if l >= 0 and d >= 0]
    whole = P * len(use); seen = P * sum(l for l, _ in use); told = sum(d for _, d in use)
    part = lambda a, b: nearest(1_000_000 * a, b) if b else M
    return dict(unjudged=len(able) - len(use), eligible=whole, observed=seen, predicted=told, difference=told - seen,
                error=part(told - seen, seen), observed_share=part(seen, whole), predicted_share=part(told, whole))
