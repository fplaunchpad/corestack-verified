"""The rule of rule_4.md, step by step. A test of the words, no proof."""
M = None
def off(v, lo, hi): return v is not M and not lo <= v <= hi
def first(*cases): return next((name for name, bad in cases if bad), None)
BIG = 10 ** 12


# 2. a vote from a number
def vote(v, ranges):
    bad = first(('Size', not 1 <= len(ranges) <= 20), ('Range', any(off(a, -BIG, BIG) or off(b, -BIG, BIG) or a > b for a, b in ranges)), ('Value', off(v, -BIG, BIG)))
    return bad or (M if v is M else int(any(a <= v <= b for a, b in ranges)))


# 3. votes counted
def count(votes, needs, gap):
    """(answer or missing, reason, yes, no, missing, need)"""
    n = len(votes); bad = first(('Size', n > 100 or len(needs) != n), ('Need', any(not 1 <= x <= 100 for x in needs)), ('Vote', any(v not in (0, 1, M) for v in votes)))
    if bad: return bad
    yes, no = votes.count(1), votes.count(0); gone = n - yes - no; c = yes + no if gap == 'skip' else n
    if c == 0: return M, 1 if n == 0 else 2, yes, no, gone, M
    need = needs[c - 1]
    if gap == 'all' and gone: return M, 3, yes, no, gone, need
    if gap == 'sure' and yes < need <= yes + gone: return M, 4, yes, no, gone, need
    return int(yes >= need), 0, yes, no, gone, need


# 4. labels by steps
def holds(v, test, limit): return {'below': v < limit, 'most': v <= limit, 'above': v > limit, 'least': v >= limit, 'equal': v == limit}[test]
def label(start, figures, steps):
    """(label or missing, last step that acted or 0, [(state, distance)])"""
    bad = first(('Size', len(figures) > 100 or len(steps) > 100), ('Label', off(start, 0, 255)), ('Figure', any(off(v, -BIG, BIG) for v in figures)), ('Step', any(not s[0] or len(s[0]) > 256 or any(not 0 <= x <= 255 for x in (*s[0], s[4])) or not 1 <= s[1] <= len(figures) or off(s[3], -BIG, BIG) for s in steps)))
    if bad: return bad
    now, last, told = start, 0, []
    for k, (among, f, test, limit, to, gap) in enumerate(steps, 1):
        v = figures[f - 1]
        if now is M: told.append((5, M))
        elif now not in among: told.append((0, M))
        elif v is M:
            told.append((3 if gap == 'stay' else 4, M))
            if gap == 'drop': now, last = M, k
        elif holds(v, test, limit): now, last = to, k; told.append((2, v - limit))
        else: told.append((1, v - limit))
    return now, last, told


# 5. the nearest centre
def nearest(series, centres, least=None, leave=(12,)):
    """centres: [(class, numbers)]. (class or missing, reason, place, distance, class of the next, its distance, dates in use)"""
    n = len(series); least = n if least is None else least; E6 = 10 ** 6
    bad = first(('Size', not 1 <= n <= 1000 or len(centres) > 1000 or len(leave) > 256), ('Class', any(not 0 <= c <= 255 for c in [*leave, *(c for c, _ in centres)])), ('Value', any(off(v, -E6, E6) for w in [series, *(w for _, w in centres)] for v in w)), ('Least', not 1 <= least <= n))
    if bad: return bad
    dates = [i for i in range(n) if series[i] is not M]
    if len(dates) < least: return M, 1, M, M, M, M, len(dates)
    use = [(sum((series[i] - w[i]) ** 2 for i in dates), k, c) for k, (c, w) in enumerate(centres, 1) if c not in leave and all(w[i] is not M for i in dates)]
    if not use: return M, 2, M, M, M, M, len(dates)
    d, k, c = min(use); rest = [q for q in use if q[2] != c]; e = min(rest) if rest else (M, M, M); return c, 0, k, d, e[2], e[0], len(dates)


# 6. the entries, with the arguments of the code: (figures, steps)
def built(d, w, v): return [d, w, v], [([0], 1, 'equal', 6, 1, 'drop'), ([1], 2, 'above', 250000, 0, 'stay'), ([1], 3, 'above', 500000, 0, 'stay')]
def bare(d): return [d], [([0], 1, 'equal', 7, 7, 'drop')]
def shrub(d): return [d], [([8], 1, 'equal', 5, 12, 'stay')]
def crop(slope, v): return [slope, v], [([5], 1, 'least', 30000000, 6, 'stay'), ([5], 2, 'below', 150000, 7, 'stay'), ([6], 2, 'below', 300000, 7, 'stay')]


# 7. water of a year, and 8. trees of a year
def water(radar, wet, index, gap='skip', dry='drop'):
    """(label, last, steps, the three seasons)"""
    bad = first(('Vote', any(v not in (0, 1, M) for v in [*radar, *wet])), ('Figure', off(index, -BIG, BIG)))
    if bad: return bad
    s = count(radar, [3] * 4, gap)[0], count(wet[:4], [2] * 4, gap)[0], count(wet[4:], [2] * 4, gap)[0]
    return (*label(0, [*s, index], [([0], 1, 'equal', 1, 2, dry), ([0, 2], 2, 'equal', 1, 3, 'stay'), ([0, 2, 3], 3, 'equal', 1, 4, 'stay'), ([2, 3, 4], 4, 'below', 150000, 0, 'stay')]), s)
def trees(y, g0, g1, d, s, bands='all', gap='no', last=2022, d0=2015, s0=2017, needs=(1, 2, 2)):
    """the six numbers of `count`, and the votes of GLC, Dynamic World and IndiaSat"""
    bad = first(('Year', not 2000 <= y <= 2199 or any(not 2000 <= x <= 2200 for x in (last, d0, s0))), ('Class', any(off(c, 0, 255) for c in (g0, g1, d, s))), ('Need', any(not 1 <= x <= 3 for x in needs)))
    if bad: return bad
    g = [vote(c, [(51, 92)]) for c, x in ((g0, y), (g1, y + 1)) if x <= last]
    v = [count(g, [1] * len(g), bands)[0] if g else 'out', vote(d, [(1, 1)]) if y >= d0 else 'out', vote(s, [(6, 6), (13, 13)]) if y >= s0 else 'out']
    act = [x for x in v if x != 'out']; return (*count(act, list(needs[:len(act)]), gap), v)
