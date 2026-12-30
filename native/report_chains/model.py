"""Sections 2 to 4 of rule_1.md in plain Python with fractions: a second program, by the author of the proof. A cell is (value, reason), the value None when it is
missing. A mean, a share or a trend is a Fraction, exact, or None with its reason."""
from fractions import Fraction as F
A14 = 10 ** 14; CRIT = 384_145_882
NO = lambda why: (None, why)
def R(c, scale=1): return NO(c[1]) if c[1] else ((2 * F(c[0]) * scale + 1) // 2, 0)
def why(cells): return next((c[1] for c in cells if c[1]), 0)
def over(entries, gaps, figure):
    """What [figure] says of the used entries, each a tuple of cells, and how many these are."""
    used = [tuple(c[0] for c in e) for e in entries if not why(e)]; lost = next((why(e) for e in entries if why(e)), 0)
    if not entries: return NO(5), 0
    if lost and not (gaps and used): return NO(lost), len(used)
    v = figure(used); return (NO(5) if v is None else (v, 0)), len(used)
def total(cells, gaps=0): return over([(c,) for c in cells], gaps, lambda l: sum(v for v, in l))
def plain_mean(cells, gaps): return over([(c,) for c in cells], gaps, lambda l: F(sum(v for v, in l), len(l)))
def mean(entries, gaps): return over(entries, gaps, lambda l: F(sum(x * y for x, y in l), sum(y for _, y in l)) if sum(y for _, y in l) else None)
def ratios(entries, gaps, dry):
    def figure(l):
        s = [F(x, y) if y else F(0) for x, y in l if y or dry]; return sum(s) / len(s) if s else None
    return over(entries, gaps, figure)[0]
def trend(cells, gaps, crit):
    def figure(l):
        v = [x for x, in l]; k = len(v)
        if k < 5: return None
        s = sum((v[j] > v[i]) - (v[j] < v[i]) for i in range(k) for j in range(i + 1, k)); ties = sum((v.count(x) - 1) * (2 * v.count(x) + 5) for x in v)
        return 0 if s == 0 or 18 * (abs(s) - 1) ** 2 * 10 ** 8 <= crit * (k * (k - 1) * (2 * k + 5) - ties) else 1 if s > 0 else -1
    return over([(c,) for c in cells], gaps, figure)[0]
def test(c, holds): return NO(c[1]) if c[1] else (int(holds(c[0])), 0)
def fails(c, unknown): return (0, 0) if c[1] and unknown else c

def slopes(gaps, absent, single, whole, sheds):
    read = lambda c: (0, 0) if absent and c[1] == 2 else c
    weight = lambda area, *two: area if whole else NO(why([area, *two])) if why([area, *two]) else (area[0] * (two[0][0] + two[1][0]), 0)
    rows = [(weight(*s[:3]), [read(c) for c in s[3:10]], [read(c) for c in s[10:17]]) for s in sheds]
    farm = lambda side, one: total(side[3:4] + side[5:7] if one else side[3:7])[0]
    farms = [(farm(s, 0), farm(p, single)) for _, s, p in rows]; means = []
    for side in (0, 1): means += [mean([(r[1 + side][k] if k < 3 else f[side], r[0]) for r, f in zip(rows, farms)], gaps) for k in range(4)]
    return [R(m) for m, _ in means] + [k for _, k in means] + [c for f in farms for c in f]

def spells(gaps, unknown, weeks, edge, later, often, spell, among, sheds):
    enough = lambda above: (lambda v: v > weeks if above else v >= weeks)
    rows = []
    for s in sheds:
        sums = [total(s[i:i + 2])[0] for i in range(1, len(s), 3)]; dry = s[3::3]
        count, seen = total([test(c, enough(edge)) for c in sums], gaps); m, k = plain_mean(dry, gaps)
        a, b = (fails(test(c, lambda v: v >= limit), unknown) for c, limit in ((count, often), (m, spell)))
        two = (0, 0) if (0, 0) in (a, b) else NO(why([a, b])) if why([a, b]) else (1, 0); one = (1, 0) if (1, 0) in (a, b) else NO(why([a, b])) if why([a, b]) else (0, 0)
        rows.append((s[0], sums, two, one, count, seen, m if m[1] else (m[0] * k, 0), m if m[1] else (k, 0)))
    parts = [(r[2], r[0]) for r in rows]; area = over(parts, gaps, lambda l: sum(x * y for x, y in l))[0]; years = []
    for j in range(len(rows[0][1])):
        years.append(mean([(NO(r[3][1]) if among and r[3][1] else test(r[1][j], enough(later)), r[0]) for r in rows if not (among and r[3] == (0, 0))], gaps))
    return [R(area), R(mean(parts, gaps)[0], 10 ** 6)] + [R(m, 10 ** 6) for m, _ in years] + [k for _, k in years] + [v for r in rows for v in (r[2], r[3], R(r[4]), r[5], R(r[6]), R(r[7]))]

def fish(gaps, unknown, crit, c, d, dry, sheds):
    rows = []
    for s in sheds:
        rabi, zaid, whole = s[1::3], s[2::3], s[3::3]; r, z, t = ratios(list(zip(rabi, whole)), gaps, dry), ratios(list(zip(zaid, whole)), gaps, dry), trend(whole, gaps, crit)
        tests = [fails(x, unknown) for x in (test(r, lambda v: v > F(c, d)), test(z, lambda v: v > F(c, d)), test(t, lambda v: v != -1))]; lost = why(tests)
        score = NO(lost) if lost else (sum(p * x[0] for p, x in zip((34, 33, 33), tests)), 0); rows.append((s[0], score, test(score, lambda v: v == 100), r, z, t))
    parts = [(r[2], r[0]) for r in rows]; share, k = mean(parts, gaps); area = over(parts, gaps, lambda l: sum(x * y for x, y in l))[0]
    return [R(share, 10 ** 6), R(area)] + [v for r in rows for v in r[1:3]] + [k] + [v for r in rows for v in (R(r[3], 10 ** 6), R(r[4], 10 ** 6), R(r[5]))]

# {1 Lines}  Section, entry, the ranges of the arguments, and the ranges of the cells: once and for each year.
KINDS = {(2, 299): (slopes, [1, 1, 1, 1], [A14] + [10 ** 6] * 16, []), (3, 317): (spells, [1, 1, 100, 1, 1, 100, A14, 1], [A14], [100, 100, A14]), (4, 320): (fish, [1, 1, 10 ** 9, 1000, 1000, 1], [A14], [A14] * 3)}
def values(out): return [w for v in out for w in (v if isinstance(v, tuple) else (v,))]
def reply(l):
    """The values of the answer to a line. [l] has whole numbers, None for the mark, and texts for what is neither."""
    num = lambda i: i < len(l) and isinstance(l[i], int)
    if not (num(0) and num(1) and (l[0], l[1]) in KINDS and num(2) and num(3) and l[2] >= 0 and l[3] >= 0): return [2]
    figure, highs, once, yearly = KINDS[l[0], l[1]]; w, y = l[2], l[3]; n = 4 + len(highs); args, cells = l[4:n], l[n:]; size = len(once) + y * len(yearly)
    if len(args) < len(highs) or len(cells) != 2 * w * size: return [2]
    if not all(isinstance(a, int) and 0 <= a <= h for a, h in zip(args, highs)) or l[0] == 4 and not (1 <= args[4] and args[3] <= args[4]): return [11]
    if not 1 <= w <= 100_000 or (not 1 <= y <= 100 if yearly else y != 0): return [12]
    pairs = list(zip(cells[::2], cells[1::2])); tops = (once + yearly * y) * w
    if not all(isinstance(r, int) and (0 < r <= 5 if v is None else r == 0 and isinstance(v, int) and 0 <= v <= h) for (v, r), h in zip(pairs, tops)): return [13]
    return [0] + values(figure(*args, [pairs[i:i + size] for i in range(0, len(pairs), size)]))
def text(l): return ' '.join('M' if v is None else str(v) for v in l)
def words(line): return [None if w == 'M' else int(w) if w.lstrip('-').isdigit() and w.count('-') <= 1 else w for w in line.split()]
def line(section, *args, sheds):
    """A line for watersheds, each a list with its cells once and then a list for each year. A cell is a number or (None, reason)."""
    entry = {2: 299, 3: 317, 4: 320}[section]; y = max([len(s) - 1 for s in sheds], default=1) if section != 2 else 0
    flat = [c for s in sheds for part in s for c in (part if isinstance(part, list) else [part])]
    return [section, entry, len(sheds), y, *args] + [w for c in flat for w in (c if isinstance(c, tuple) else (c, 0))]
