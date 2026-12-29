"""My own reading of sections 1 to 8b of rule_4.md for the questions 7, 8 and 9, and questions with no, one and two faults, each at both sides of each end. mine.py PROGRAM SEED COUNT"""
import calendar, collections, itertools, random, subprocess, sys, tempfile, pathlib
from datetime import datetime, timezone, timedelta
prog, seed, count = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]); rnd = random.Random(seed); M = None
CODE = dict(Zone=12, Size=13, Time=14, Value=15, Class=18, Need=25, Label=27, Figure=28, Step=29, Year=30)
E12, E9, E13 = 10 ** 12, 10 ** 9, 10 ** 13
def ms(y, m, d): return (datetime(y, m, d, tzinfo=timezone.utc) - datetime(1970, 1, 1, tzinfo=timezone.utc)) // timedelta(milliseconds=1)
def out(v, lo, hi): return v is not None and (v < lo or v > hi)
def year_span(y, with_last): return ms(y, 7, 1), ms(y + 1, 7, 1) if with_last else ms(y + 1, 6, 30)
def month_span(y, k): m = 7 + k; y, m = (y, m) if m < 13 else (y + 1, m - 12); return ms(y, m, 1), ms(y, m, calendar.monthrange(y, m)[1])
def pick(images, span, zone): return [x for x in images if span[0] <= x[0] + zone * 60000 < span[1]]
def mode(vals):
    best, votes = None, 0
    for c in range(256):
        n = vals.count(c)
        if n > votes: best, votes = c, n
    return best
def idx(p, q):
    if p is None or q is None or p < 0 or q < 0: return None
    if p + q == 0: return 0
    return (2 * 10 ** 6 * (p - q) + p + q) // (2 * (p + q))
def top(scenes, a, b): v = [idx(s[a], s[b]) for s in scenes]; v = [x for x in v if x is not None]; return max(v) if v else None
def counted(votes, needs, gap):
    n, yes, no = len(votes), votes.count(1), votes.count(0); mis = n - yes - no; c = yes + no if gap == 'skip' else n
    if c == 0: return [M, 1 if n == 0 else 2, yes, no, mis, M]
    k = needs[c - 1]
    if gap == 'all' and mis: return [M, 3, yes, no, mis, k]
    if gap == 'sure' and yes < k <= yes + mis: return [M, 4, yes, no, mis, k]
    return [int(yes >= k), 0, yes, no, mis, k]
def steps(label, figs, st):
    last, res = 0, []
    for n, (among, f, test, lim, to, gap) in enumerate(st, 1):
        v = figs[f - 1]; d = M
        if label is M: s = 5
        elif label not in among: s = 0
        elif v is M:
            s = 4 if gap else 3
            if gap: label = M
        else:
            d = v - lim; s = 2 if [d < 0, d <= 0, d > 0, d >= 0, d == 0][test] else 1
            if s == 2: label = to
        if s in (2, 4): last = n
        res += [s, d]
    return [label, last] + res
GAP = ['no', 'skip', 'sure', 'all']
def refused_images(y, zone, radar, scenes, classes):
    if not 1970 <= y <= 2199: return 'Year'
    if not -720 <= zone <= 840: return 'Zone'
    if len(radar) > 100000 or len(classes) > 100000 or len(scenes) > 10000: return 'Size'
    if any(out(x[0], 0, E13) for l in (radar, scenes, classes) for x in l): return 'Time'
    if any(out(x[1], -E12, E12) for x in radar) or any(out(b, -E9, E9) for x in scenes for b in x[1:]): return 'Value'
    if any(out(x[1], 0, 255) for x in classes): return 'Class'
def q7(y, zone, start, given, st, scenes, classes):
    n = len(given) + 3
    if n > 100 or len(st) > 100: return [CODE['Size']]
    if out(start, 0, 255): return [CODE['Label']]
    if any(out(v, -E12, E12) for v in given): return [CODE['Figure']]
    for among, f, test, lim, to, gap in st:
        if not 1 <= len(among) <= 256 or any(out(a, 0, 255) for a in among) or out(to, 0, 255) or not 1 <= f <= n or out(lim, -E12, E12): return [CODE['Step']]
    r = refused_images(y, zone, [], scenes, classes)
    if r: return [CODE[r]]
    span = year_span(y, False); sc = pick(scenes, span, zone); u = mode([x[1] for x in pick(classes, span, zone)]); f = [u, top(sc, 1, 3), top(sc, 3, 2)]; return [0] + f + steps(start, f + given, st)
def q8(y, zone, gap, dry, radar, scenes, classes):
    r = refused_images(y, zone, radar, scenes, classes)
    if r: return [CODE[r]]
    votes = []
    for k in range(12):
        span = month_span(y, k)
        if k < 4: votes.append(mode([int(x[1] <= -16000001) for x in pick(radar, span, zone) if x[1] is not None]))
        else:
            im = pick(classes, span, zone); c = mode([x[1] for x in im]); votes.append(0 if not im else M if c is None else int(c == 0))
    index = top(pick(scenes, year_span(y, False), zone), 1, 3); g = GAP[gap]; se = [counted(votes[:4], [3] * 4, g)[0], counted(votes[4:8], [2] * 4, g)[0], counted(votes[8:], [2] * 4, g)[0]]
    return [0] + votes + [index] + se + steps(0, se + [index], [([0], 1, 4, 1, 2, dry), ([0, 2], 2, 4, 1, 3, 0), ([0, 2, 3], 3, 4, 1, 4, 0), ([2, 3, 4], 4, 0, 150000, 0, 0)])
def q9(y, g0, g1, sat, last, fw, fs, needs, bands, gap, zone, classes):
    if out(y, 2000, 2199) or out(last, 2000, 2200) or out(fw, 2000, 2200) or out(fs, 2000, 2200): return [CODE['Year']]
    if out(g0, 0, 255) or out(g1, 0, 255) or out(sat, 0, 255): return [CODE['Class']]
    if any(out(k, 1, 3) for k in needs): return [CODE['Need']]
    r = refused_images(y, zone, [], [], classes)
    if r: return [CODE[r]]
    world = mode([x[1] for x in pick(classes, year_span(y, True), zone)]); one = lambda v, s: M if v is M else int(v in s); T = range(51, 93)
    g = ([one(g0, T)] if y <= last else []) + ([one(g1, T)] if y + 1 <= last else []); p = [counted(g, [1, 1], GAP[bands])[0] if g else 2, 2 if y < fw else one(world, (1,)), 2 if y < fs else one(sat, (6, 13))]
    return [0, world] + p + counted([v for v in p if v != 2], needs, GAP[gap])
def flat(l): return [v for x in l for v in x]
def line(k, q):
    if k == 7: y, zone, start, given, st, sc, cl = q; return [7, y, zone, len(given), len(st), len(sc), len(cl), start] + given + flat([[len(a)] + list(a) + r for a, *r in st]) + flat(sc) + flat(cl)
    if k == 8: y, zone, gap, dry, ra, sc, cl = q; return [8, gap, dry, y, zone, len(ra), len(sc), len(cl)] + flat(ra) + flat(sc) + flat(cl)
    y, g0, g1, sat, last, fw, fs, needs, bands, gap, zone, cl = q; return [9, y, g0, g1, sat, last, fw, fs] + list(needs) + [bands, gap, zone, len(cl)] + flat(cl)
EDGEY = lambda lo, hi: rnd.choice([lo, hi, lo + 1, hi - 1]); BADEY = lambda lo, hi: rnd.choice([lo - 1, hi + 1])
def times(y, zone):
    if not 1970 <= y <= 2199: y = 2022
    spans = [month_span(y, k) for k in range(12)] + [year_span(y, True), year_span(y, False)]
    def t(): a, b = rnd.choice(spans); v = rnd.choice([a, a - 1, b, b - 1, rnd.randrange(a, b), rnd.randrange(a, b), rnd.randrange(a, b)]) - zone * 60000; return min(max(v, 0), E13)
    return t
def band(): return rnd.choice([M, 0, 0, 1, 3, -1, 128, 77, rnd.randrange(0, 200), rnd.randrange(0, 20000), rnd.randrange(0, 20000), rnd.randrange(0, 20000), EDGEY(-E9, E9)])
def base(k):
    y = rnd.choice([1970, 1971, 2000, 2014, 2015, 2017, 2022, 2023, 2024, 2099, 2100, 2198, 2199, rnd.randrange(1970, 2200)]); y = max(y, 2000) if k == 9 else y; zone = rnd.choice([0, 0, 330, -720, 840, rnd.randrange(-720, 841)]); t = times(y, zone)
    sc = [[t(), band(), band(), band()] for _ in range(rnd.choice([0, 1, 1, 2, 4]))]; few = rnd.sample([0, 1, 5, 6, 7, 8, 255], 3); cl = [[t(), rnd.choice(few + [M])] for _ in range(rnd.choice([0, 1, 2, 6, 20]))]
    if k == 7:
        given = [rnd.choice([M, 0, EDGEY(-E12, E12), rnd.randrange(-10 ** 7, 10 ** 7)]) for _ in range(rnd.choice([0, 0, 1, 3, 97]))]; st = []
        for _ in range(rnd.choice([0, 1, 2, 3, 6])): st.append(([rnd.choice([0, 1, 5, 6, 7, 8, 255]) for _ in range(rnd.choice([1, 2, 5, 256]))], rnd.randrange(1, 4 + len(given)), rnd.randrange(5), rnd.choice([5, 6, 7, 150000, 250000, 500000, 0, E12, -E12]), rnd.choice([0, 1, 5, 6, 7, 8, 255]), rnd.randrange(2)))
        return [y, zone, rnd.choice([0, 0, 5, 6, 8, 255, M]), given, [(a, *r) for a, *r in st], sc, cl]
    if k == 8: return [y, zone, rnd.randrange(4), rnd.randrange(2), [[t(), rnd.choice([M, -16000001, -16000000, -16000001, -2 * 10 ** 7, 0, -E12, E12])] for _ in range(rnd.choice([0, 3, 12, 25]))], sc, cl]
    c = lambda: rnd.choice([M, 0, 50, 51, 92, 93, 60, 10, 255, 185]); e = lambda: min(max(rnd.choice([y - 1, y, y + 1, 2000, 2200]), 2000), 2200); return [y, c(), c(), rnd.choice([M, 5, 6, 7, 12, 13, 14, 0, 255]), e(), e(), e(), [rnd.randrange(1, 4) for _ in range(3)], rnd.randrange(4), rnd.randrange(4), zone, cl]
def put(l, make): l.insert(rnd.randrange(len(l) + 1), make)
FAULTS = {
 7: dict(size_f=lambda q: q[3].extend([0] * (98 - len(q[3]))) , size_s=lambda q: q[4].extend([([0], 1, 0, 0, 0, 0)] * (101 - len(q[4]))), label=lambda q: q.__setitem__(2, BADEY(0, 255)), figure=lambda q: (q[3].__setitem__(rnd.randrange(len(q[3])), BADEY(-E12, E12)) if q[3] else q[3].append(BADEY(-E12, E12))),
  among0=lambda q: put(q[4], ([], 1, 0, 0, 0, 0)), among257=lambda q: put(q[4], ([0] * 257, 1, 0, 0, 0, 0)), amongv=lambda q: put(q[4], ([0, BADEY(0, 255)], 1, 0, 0, 0, 0)), to=lambda q: put(q[4], ([0], 1, 0, 0, BADEY(0, 255), 0)), place=lambda q: put(q[4], ([0], rnd.choice([0, -1, len(q[3]) + 4]), 0, 0, 0, 0)), limit=lambda q: put(q[4], ([0], 1, rnd.randrange(5), BADEY(-E12, E12), 0, 0)),
  year=lambda q: q.__setitem__(0, BADEY(1970, 2199)), zone=lambda q: q.__setitem__(1, BADEY(-720, 840)), t_s=lambda q: put(q[5], [BADEY(0, E13), 1, 1, 1]), t_c=lambda q: put(q[6], [BADEY(0, E13), 1]), band=lambda q: put(q[5], rnd.choice([[5, BADEY(-E9, E9), M, 0], [5, 0, BADEY(-E9, E9), 0], [5, M, M, BADEY(-E9, E9)]])), cls=lambda q: put(q[6], [5, BADEY(0, 255)]), n_s=lambda q: q[5].extend([[5, 1, 1, 1]] * (10001 - len(q[5]))), n_c=lambda q: q[6].extend([[5, 1]] * (100001 - len(q[6])))),
 8: dict(year=lambda q: q.__setitem__(0, BADEY(1970, 2199)), zone=lambda q: q.__setitem__(1, BADEY(-720, 840)), t_r=lambda q: put(q[4], [BADEY(0, E13), 1]), t_s=lambda q: put(q[5], [BADEY(0, E13), 1, 1, 1]), t_c=lambda q: put(q[6], [BADEY(0, E13), 1]), vv=lambda q: put(q[4], [5, BADEY(-E12, E12)]), band=lambda q: put(q[5], rnd.choice([[5, BADEY(-E9, E9), M, 0], [5, 0, BADEY(-E9, E9), 0], [5, M, M, BADEY(-E9, E9)]])), cls=lambda q: put(q[6], [5, BADEY(0, 255)]), n_r=lambda q: q[4].extend([[5, 1]] * (100001 - len(q[4]))), n_s=lambda q: q[5].extend([[5, 1, 1, 1]] * (10001 - len(q[5]))), n_c=lambda q: q[6].extend([[5, 1]] * (100001 - len(q[6])))),
 9: dict(year=lambda q: q.__setitem__(0, BADEY(2000, 2199)), last=lambda q: q.__setitem__(4, BADEY(2000, 2200)), fw=lambda q: q.__setitem__(5, BADEY(2000, 2200)), fs=lambda q: q.__setitem__(6, BADEY(2000, 2200)), g0=lambda q: q.__setitem__(1, BADEY(0, 255)), g1=lambda q: q.__setitem__(2, BADEY(0, 255)), sat=lambda q: q.__setitem__(3, BADEY(0, 255)), n0=lambda q: q[7].__setitem__(0, BADEY(1, 3)), n1=lambda q: q[7].__setitem__(1, BADEY(1, 3)), n2=lambda q: q[7].__setitem__(2, BADEY(1, 3)), zone=lambda q: q.__setitem__(10, BADEY(-720, 840)), t_c=lambda q: put(q[11], [BADEY(0, E13), 1]), cls=lambda q: put(q[11], [5, BADEY(0, 255)]), n_c=lambda q: q[11].extend([[5, 1]] * (100001 - len(q[11]))))}
LONG = {'n_s', 'n_c', 'n_r'}
def questions():
    for k in (7, 8, 9):
        for _ in range(count): yield k, base(k), 'none'
        names = list(FAULTS[k])
        for a in names:
            for _ in range(2 if a in LONG else 40): q = base(k); FAULTS[k][a](q); yield k, q, a
        for a, b in itertools.combinations(names, 2):
            for _ in range(1 if {a, b} & LONG else 12): q = base(k); FAULTS[k][a](q); FAULTS[k][b](q); yield k, q, a + '+' + b
        # exactly at the limit of the lists
        for i, n in ({7: [(5, 10000), (6, 100000)], 8: [(4, 100000), (5, 10000), (6, 100000)], 9: [(11, 100000)]}[k]): q = base(k); q[i].extend([[5, 1] if n > 10000 else [5, 1, 1, 1]] * (n - len(q[i]))); yield k, q, 'full'
if __name__ == '__main__':
    ANS = {7: q7, 8: q8, 9: q9}; W = lambda l: ' '.join('M' if v is None else str(v) for v in l); want, tag = [], []
    with tempfile.TemporaryDirectory() as d:
        i, o = pathlib.Path(d) / 'i', pathlib.Path(d) / 'o'
        with open(i, 'w') as f:
            for k, q, a in questions(): f.write(W(line(k, q)) + '\n'); want.append(W(ANS[k](*q))); tag.append((k, a))
        subprocess.run([prog, i, o], check=True, stdout=subprocess.DEVNULL); got = o.read_text().split('\n')[:-1]; bad = [n for n in range(len(want)) if got[n] != want[n]]
        lines = i.read_text().split('\n')
        for n in bad[:5]: print(tag[n], lines[n][:300], '\n  program', got[n][:200], '\n  mine   ', want[n][:200])
    c = collections.Counter((k, 'answered' if w.startswith('0 ') else 'refused ' + w) for (k, _), w in zip(tag, want)); print(dict(sorted(c.items(), key=str))); print(len(got) == len(want), len(bad), 'of', len(want), 'differ')
