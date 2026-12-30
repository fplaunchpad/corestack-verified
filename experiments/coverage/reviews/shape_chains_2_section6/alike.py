"""alike.py MODEL_FOLDER [PART]: changes made everywhere alike, written before breaks.py was read. Each is put in model.py, and the questions of section 6 with an answer by hand are asked. 0 found: no example stops it."""
import sys, pathlib, types, subprocess, os
from concurrent.futures import ThreadPoolExecutor
src = pathlib.Path(sys.argv[1]).resolve(); part = sys.argv[2] if len(sys.argv) > 2 else ''
def length(pre='', cond=None, mul=None, final=None):
    """length_in changed: [cond] on o, a, b, L (thousandths of a mm), S (the share) gives 0; [final] another value."""
    body = f"\n_l = length_in\ndef length_in(o, a, b, kx, ky):\n    v = _l(o, a, b, kx, ky); e, n = (b[0] - a[0]) * kx, (b[1] - a[1]) * ky; L = (math.isqrt(4 * (e * e + n * n)) + 10 ** 12) // (2 * 10 ** 12); S = F(v, L) if L else F(0)\n"
    if cond: body += f"    if {cond}: return 0\n"
    return pre + body + f"    return {final or 'v'}\n"
def rivers(lines='lines', lakes='lakes', loop=None, area='nearest(shared_area(l, o))', key='(n is None, n or "")', val='nearest(F(long[n], 1000))', pre='', clean_='clean(name)', parts='parts', edges_='zip(p, p[1:])', each='length_in(o, a, b, *centre[2:])', ol='o', oa='o'):
    return pre + f"""
def rivers(o, lines, lakes, centre):
    first, long = {{}}, {{}}; ol = {ol}; whole = o; before = []; oa = {oa}
    for i, (name, parts) in enumerate({lines}, 1):
        n = {clean_}; first.setdefault(n, i); o = ol; long[n] = long.get(n, 0) + sum({each} for j, p in enumerate({parts}) for h, (a, b) in enumerate({edges_})); before.append((n, parts)); o = whole
    out = [len(first)]; o = oa
    for n in sorted(first, key=lambda n: {key}): out += [first[n], {val}]
    return [*out, *({area} for i, (name, l) in enumerate({lakes})), *centre]
"""
def bx(o): return f'[c for p in {o} for r in p for c in r]'
C = {
 'none (control)': '', 'none, rewritten (control)': rivers(), 'none, length (control)': length(),
 'a share below a thousandth is 0': length(cond='S < F(1, 1000)'), 'a share below a millionth is 0': length(cond='S < F(1, 10 ** 6)'), 'a share is rounded to 10^-9': length(final='L * F(nearest(S * 10 ** 9), 10 ** 9)'), 'a share is rounded to 10^-15': length(final='L * F(nearest(S * 10 ** 15), 10 ** 15)'),
 'an edge with both ends in the outline is all in': length(final='L if inside(a, o) and inside(b, o) else v'), 'an edge with both ends out is out': length(cond='not inside(a, o) and not inside(b, o)'),
 'an edge of a degree or more is 0': length(cond='max(abs(b[0] - a[0]), abs(b[1] - a[1])) >= DEGREE'), 'an edge of more than 10 degrees is 0': length(cond='max(abs(b[0] - a[0]), abs(b[1] - a[1])) > 10 * DEGREE'), 'an edge shorter than a mm is 0': length(cond='L < 1000'), 'an edge shorter than a m is 0': length(cond='L < 10 ** 6'),
 'an edge is 100 km at most': length(final='min(L, 10 ** 11) * S'), 'an edge that begins far away is 0': length(cond='abs(a[0] - o[0][0][0][0]) > 5 * DEGREE'),
 'an edge the same as the one before is skipped': rivers(edges_='[e for k, e in enumerate(zip(p, p[1:])) if k == 0 or e != (p[k - 1], p[k])]', each='length_in(o, a, b, *centre[2:])'),
 'an edge back over the one before is skipped': rivers(each='(0 if h and p[h - 1] == b else length_in(o, a, b, *centre[2:]))'), 'an edge that came before in the part counts once': rivers(edges_='dict.fromkeys(zip(p, p[1:]))'), 'an edge that came before in either direction counts once': rivers(edges_='{frozenset(e): e for e in zip(p, p[1:])}.values()'),
 'a line the same as one before is skipped': rivers(parts='([] if (n, parts) in before else parts)'), 'a part the same as one before is skipped': rivers(parts='[p for k, p in enumerate(parts) if p not in parts[:k]]'), 'a part that is a closed ring is skipped': rivers(parts='[p for p in parts if len(p) < 4 or p[0] != p[-1]]'),
 'a closed part has no last edge': rivers(edges_='(list(zip(p, p[1:]))[:-1] if len(p) > 3 and p[0] == p[-1] else zip(p, p[1:]))'), 'a part is joined to the next when they touch': rivers(each='length_in(o, a, b, *centre[2:])', parts='parts'),
 'a line has 64 parts at most': rivers(parts='parts[:64]'), 'a line has 1,000 parts at most': rivers(parts='parts[:1000]'), 'a part has 100 edges at most': rivers(edges_='list(zip(p, p[1:]))[:100]'), 'a part has 1,000 edges at most': rivers(edges_='list(zip(p, p[1:]))[:1000]'),
 'a river is 1,000 km at most': rivers(val='min(10 ** 9, nearest(F(long[n], 1000)))'), 'a river is 100 km at most': rivers(val='min(10 ** 8, nearest(F(long[n], 1000)))'), 'a river below a m has no length': rivers(val='(lambda v: v if v >= 1000 else 0)(nearest(F(long[n], 1000)))'),
 'a river without a name has no length': rivers(val='0 if n is None else nearest(F(long[n], 1000))'), 'a half mm goes down': rivers(val='-nearest(-F(long[n], 1000))'),
 'names are compared by 32 signs': rivers(clean_='(lambda t: t and t[:32])(clean(name))'), 'names are compared by 255 signs': rivers(clean_='(lambda t: t and t[:255])(clean(name))'), 'an accent is no difference': rivers(pre='import unicodedata\n', clean_='(lambda t: t and "".join(c for c in unicodedata.normalize("NFD", t) if not unicodedata.combining(c)))(clean(name))'),
 'all capitals of Unicode become small': rivers(clean_='(lambda t: t and t.lower())(clean(name))'), 'na. is no name': rivers(clean_='(lambda t: None if t == "na." else t)(clean(name))'), 'a no-break space is a blank': rivers(clean_='clean(name and name.replace("\\u00a0", " "))'), 'a long dash is a blank': rivers(clean_='clean(name and name.replace("\\u2013", " "))'),
 'a name of digits is none': rivers(clean_='(lambda t: None if t and t.isdigit() else t)(clean(name))'), 'the word river at the end goes': rivers(clean_='(lambda t: t and (t.removesuffix(" river") or t))(clean(name))'), 'the word nadi at the end goes': rivers(clean_='(lambda t: t and (t.removesuffix(" nadi") or t))(clean(name))'),
 'a name above U+FFFF comes by its UTF-16': rivers(key='(n is None, (n or "").encode("utf-16-be"))'),
 'the outline has 8 parts at most for a line': rivers(ol='o[:8]'), 'the outline has 32 parts at most for a line': rivers(ol='o[:32]'), 'the outline has 32 parts at most for a polygon': rivers(oa='o[:32]'), 'a part of the outline has 8 rings at most for a line': rivers(ol='[p[:8] for p in o]'), 'a part of the outline has 8 rings at most for a polygon': rivers(oa='[p[:8] for p in o]'),
 'land in two parts counts twice for a line': length(final='L * F(sum(_l([p], a, b, kx, ky) for p in o)) / L if L else 0'), 'an edge along a side counts half': length(final='v / F(2) if any((s[1][0]-s[0][0])*(a[1]-s[0][1]) == (s[1][1]-s[0][1])*(a[0]-s[0][0]) and (s[1][0]-s[0][0])*(b[1]-s[0][1]) == (s[1][1]-s[0][1])*(b[0]-s[0][0]) for p in o for r in p for s in edges(r) if s[0] != s[1]) else v'),
 'an area below a square metre is 0': rivers(area='(lambda v: v if v >= 10 ** 4 else 0)(nearest(shared_area(l, o)))'), 'an area below 10 square metres is 0': rivers(area='(lambda v: v if v >= 10 ** 5 else 0)(nearest(shared_area(l, o)))'), 'an area below a hectare is 0': rivers(area='(lambda v: v if v >= 10 ** 8 else 0)(nearest(shared_area(l, o)))'),
 'a polygon below a millionth of the outline is 0': rivers(area='(lambda v: v if v * 10 ** 6 >= shared_area(o, o) else 0)(nearest(shared_area(l, o)))'), 'a polygon that shares below a hundredth of itself is 0': rivers(area='(lambda v: v if v * 100 >= shared_area(l, l) else 0)(nearest(shared_area(l, o)))'),
 'a half square cm goes down': rivers(area='-nearest(-shared_area(l, o))'), 'a polygon without a name has no area': rivers(area='(0 if clean(name) is None else nearest(shared_area(l, o)))'), 'a polygon the same as one before has no area': rivers(area='(0 if any(m == l for _, m in lakes[:i]) else nearest(shared_area(l, o)))'), 'a polygon with the name of a river has no area': rivers(area='(0 if clean(name) is not None and clean(name) in first else nearest(shared_area(l, o)))'),
 'a polygon has 8 rings in a part at most': rivers(area='nearest(shared_area([p[:8] for p in l], o))'), 'a ring of a polygon has 64 corners at most': rivers(area='nearest(shared_area([[r[:64] for r in p] for p in l], o))'), 'only the first 100 polygons': rivers(area='(nearest(shared_area(l, o)) if i < 100 else 0)'), 'only the first 1,000 polygons': rivers(area='(nearest(shared_area(l, o)) if i < 1000 else 0)'),
 'a polygon that holds the outline is 0': rivers(area='(lambda v: 0 if v == shared_area(o, o) else nearest(v))(shared_area(l, o))'), 'a polygon that is the outline is 0': rivers(area='(0 if l == o else nearest(shared_area(l, o)))'), 'an area is 1,000 square km at most': rivers(area='min(10 ** 13, nearest(shared_area(l, o)))'), 'an area is 10,000 square km at most': rivers(area='min(10 ** 14, nearest(shared_area(l, o)))'),
 'strips south of the equator are off by one': '\n_c = cell\ndef cell(j): return _c(j if j >= 0 else j + 1)\n', 'a strip is 0.1 degree high': '\n_c = cell\ndef cell(j): return _c(j // 10 * 10)\n', 'one strip for the polygon': '\n_s = shared_area\ndef shared_area(l, o):\n    ys = [c[1] for p in l for r in p for c in r]\n    if not ys: return F(0)\n    j = min(ys) // STRIP; global cell; keep = cell; cell = lambda _: keep(j)\n    try: return _s(l, o)\n    finally: cell = keep\n',
 'a polygon more than 2 degrees wide is 0': rivers(area='(lambda c: 0 if c and max(x for x, _ in c) - min(x for x, _ in c) > 2 * DEGREE else nearest(shared_area(l, o)))([c for p in l for r in p for c in r])'),
 'only the first 1,000 lines': rivers(each='(length_in(o, a, b, *centre[2:]) if i <= 1000 else 0)'), 'only the first 100 lines': rivers(each='(length_in(o, a, b, *centre[2:]) if i <= 100 else 0)'), 'a line is looked at when a corner of it is in': rivers(parts='(parts if any(inside(c, o) for p in parts for c in p) else [])'), 'a part is looked at when its first corner is near': rivers(parts='[p for p in parts if not p or abs(p[0][0] - centre[0] * 10 ** 6) < 2 * DEGREE]'),
 'an edge has two pieces in at most': length(final="(lambda c: v if len(c) <= 2 else L * sum(sorted(c, reverse=True)[:2]))(pieces(o, a, b))", pre="""
def pieces(o, a, b):
    dx, dy = b[0] - a[0], b[1] - a[1]; cuts = {F(0), F(1)}
    for c, d in (s for p in o for r in p for s in edges(r)):
        u, v = d[0] - c[0], d[1] - c[1]; w = dx * v - dy * u
        if dy: cuts.add(F(c[1] - a[1], dy))
        if w: cuts.add(F((c[0] - a[0]) * v - (c[1] - a[1]) * u, w))
    cuts = sorted(t for t in cuts if 0 <= t <= 1); out = []; last = None
    for s, t in zip(cuts, cuts[1:]):
        if inside((a[0] + (s + t) / 2 * dx, a[1] + (s + t) / 2 * dy), o):
            if last == s and out: out[-1] += t - s
            else: out.append(t - s)
            last = t
    return out
"""),
 'the scale to the east is that of 60 degrees above 30': '\n_s = scales\ndef scales(lat): return _s(lat) if abs(lat) <= 30 * 10 ** 9 else (_s(30 * 10 ** 9)[0], _s(lat)[1])\n',
}
C['an edge has three pieces in at most'] = C['an edge has two pieces in at most'].replace('<= 2', '<= 3').replace('[:2])', '[:3])'); C['an edge has eight pieces in at most'] = C['an edge has two pieces in at most'].replace('<= 2 ', '<= 8 ').replace('[:2])', '[:8])')
del C['a part is joined to the next when they touch']
LONG = 'import examples as e, model\nk = 108_263_475; tail = (78_005 * 10 ** 6, 135 * 10 ** 8, e.KX, e.KY); mm = lambda v: (v + 500) // 1000; step = e.level("13.5", "78.001", "78.002"); lake = e.rect("78.002", "13.5", "78.004", "13.503"); six = 718_647_880; M = None\nl = [n for n, q, a in (("3,000 rivers", e.river_question([(f"r {i % 1500:05}", step) for i in range(3000)]), [0, 1500, *(v for i in range(1500) for v in (i + 1, mm(2 * k))), *tail]), ("200,001 corners", e.river_question([("a", e.path(*(("78.001", "13.5") if i % 2 else ("78.002", "13.5") for i in range(200_001))))]), [0, 1, 1, mm(200_000 * k), *tail]), ("polygons", e.river_question([], [(M, lake)] * 1500), [0, 0, *[six] * 1500, *tail])) if model.shape_chains(q) != a]\nprint(len(l), "of 3 of long_lines.py", l)'
MORE = 'import more, model\nl = more.hand(); b = [n for n, q, a in l if model.shape_chains(q) != a]\nprint(len(b), "of", len(l), "of more.py", b)'
RUN = 'import examples, model\nexamples.asked.clear()\nexamples.by_hand_6()\nl = [f"{g}: {n}" for g, n, q, a in examples.asked if model.shape_chains(q) != a]\nprint(len(l), "of", len(examples.asked), l[:2])'
def run(name):
    dir = pathlib.Path(os.environ['TMPDIR']) / ('m' + str(abs(hash(name)))); dir.mkdir(); t = (src / 'model.py').read_text(); tail = 'shape_chains_2 = shape_chains'; assert t.count(tail) == 1
    (dir / 'model.py').write_text(t.replace(tail, C[name] + '\n' + tail)); e = src / 'examples.py'; (dir / 'examples.py').write_text(e.read_text()); (dir / 'more.py').write_text((src.parent / 'rev294/more.py').read_text())
    r = subprocess.run([sys.executable, '-B', '-c', RUN], cwd=dir, capture_output=True, text=True); [f.unlink() for f in dir.iterdir()]; dir.rmdir(); return r.stdout.strip() or 'ERROR ' + r.stderr[-300:]
if __name__ == '__main__':
    names = [n for n in C if part in n]
    if os.environ.get('LONG'): RUN = MORE if os.environ['LONG'] == 'more' else LONG; names = [l.split(' | ')[1] for l in open('alike1.txt') if l.startswith('NOT FOUND')]
    if os.environ.get('ALL'): RUN = RUN.replace('examples.asked.clear()\nexamples.by_hand_6()', 'examples.by_hand()')
    with ThreadPoolExecutor(int(os.environ.get('JOBS', '2'))) as P:
        for n, r in zip(names, P.map(run, names)): print('NOT FOUND' if r.startswith('0 of') else 'found', '|', n, '|', r[:170], flush=True)
