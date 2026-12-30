"""Stands in native/rev_tools of a copy.
filter.py: each change of model.py alone, asked with the answers by hand of examples.py and with 4,000 by chance of the unchanged model. Says which nothing finds."""
import pathlib, sys, types
here = pathlib.Path(__file__).resolve().parent.parent / 'outline_figures'; sys.path.insert(0, str(here))
import model, examples
text = (here / 'model.py').read_text(); sys.setrecursionlimit(10 ** 6)
SUM = 'for p in o:\n        for i, r in enumerate(p):'
S1 = SUM + '\n            c = [(a, b, a[0] * b[1] - b[0] * a[1]) for a, b in edges(r)]'
PL = '    for p in places:\n'
LEN = 'for part in o for r in part for a, b in edges(r))'
RG = "refuse(RANGE, any(map(far, region)) or"
SZ = "sum(map(things, region)) > 10 ** 8"
RB = "refuse(RANGE, far(o) or"
def outer(cond): return (S1, SUM + f"\n            if i == 0 and ({cond}): r = []\n            c = [(a, b, a[0] * b[1] - b[0] * a[1]) for a, b in edges(r)]")
def outer_len(cond): return (LEN, f"for part in o for n, r in enumerate(part) if not (n == 0 and ({cond})) for a, b in edges(r))")
CH = {
 'N01 295 the outer ring of a part with more than 10,000 corners adds nothing': outer('len(r) > 10000'),
 'N02 295 an outer ring in which a corner comes three times in a row adds nothing': outer('any(r[k] == r[k-1] == r[k-2] for k in range(2, len(r)))'),
 'N03 295 an outer ring of 5 corners or more with a corner at 60 degrees south adds nothing': outer('len(r) > 4 and any(c[1] == -60 * DEGREE for c in r)'),
 'N04 309 the outer ring of a part with more than 10,000 corners has no length': outer_len('len(r) > 10000'),
 'N05 309 an outer ring of 6 corners or more that is given with its first corner again has no last side': (LEN, "for part in o for n, r in enumerate(part) for a, b in (edges(r) if n or len(r) < 6 or r[0] != r[-1] else edges(r)[:-2]))"),
 'N06 295 a ring of more than 100,000 corners is out of range': (RG, RG.replace('any(map(far, region)) or', 'any(map(far, region)) or any(len(r) > 100000 for o in region for p in o for r in p) or')),
 'N07 295 a hole counts twice for the size': (SZ, 'sum(map(things, region)) + sum(max(0, len(p) - 1) for o in region for p in o) > 10 ** 8'),
 'N08 295 a place north of 59.5 degrees and west of 170 is out of range': (RG, RG + ' any(p is not None and p[1] > 595 * STRIP * 10 and p[0] < -170 * DEGREE for p in places) or'),
 'N09 295 a place on the equator but not at 0 east is out of range': (RG, RG + ' any(p is not None and p[1] == 0 and p[0] != 0 for p in places) or'),
 'N10 295 a watershed of more than 50,000 parts is out of range': (RG, RG + ' any(len(o) > 50000 for o in region) or'),
 'N11 295 a blank place counts twice for the size': ('len(places) > 10 ** 6', 'len(places) + places.count(None) > 10 ** 6'),
 'N12 295 an empty watershed counts twice for the size': ('len(region) <= 10 ** 6', 'len(region) + region.count([]) <= 10 ** 6 + 1'),
 'N13 295 the places behind the 100,000th are blank': (PL, '    for p in [p if i < 100000 else None for i, p in enumerate(places)]:\n'),
 'N14 295 a part that is the same as the one in front of it adds nothing': (SUM, SUM.replace('for p in o:', 'for n, p in enumerate(o):\n        if n and o[n - 1] == p: continue').replace('\n        for i,', '\n        for i,')),
 'N15 295 a middle with an area of up to 4 square units is none': ('return None if A <= 0', 'return None if A <= 8'),
 'N16 295 a place more than 340 degrees from the middle is at the centre': ("out += [0 if 0 in d and not single else SIDES[d], 0]", "out += [0 if abs(p[0] - c[0]) > 340 * DEGREE or 0 in d and not single else SIDES[d], 0]"),
 'N17 295 a hole that touches the outer ring adds nothing from the 100th on': (SUM, SUM.replace('enumerate(p)', 'enumerate(p[:100] if len(p) > 300 else p)')),
 'N18 309 with drawn a ring of more than 100,000 corners is refused': (RB, RB + ' drawn and any(len(r) > 100000 for p in o for r in p) or'),
 'N19 309 a stored area below a thousandth of the drawn one is no answer': ('else stored\n', 'else (0 if stored is not None and len(o) == 7 and 1000 * stored < 1 else stored)\n'),
 'N20 309 the compactness is 10^9 at most': ('return max((k for k in (r // 2, r // 2 + 1) if k > 0 and fits(k)), default=0)', 'return min(10 ** 9, max((k for k in (r // 2, r // 2 + 1) if k > 0 and fits(k)), default=0))'),
 'N21 309 the drawn area is 10^15 at most': ('nearest(area(o)) if drawn', 'min(10 ** 15, nearest(area(o))) if drawn'),
 'N22 309 an edge is 300 km at most': ('// (2 * 10 ** 12)', '// (2 * 10 ** 12) if n < 9 * 10 ** 46 else 3 * 10 ** 11'),
 'N23 309 an outline at 59.9 degrees or more has no scales': ("refuse(CENTRE, off((east * 10 ** 6, north * 10 ** 6)) or", "refuse(CENTRE, off((east * 10 ** 6, north * 10 ** 6)) or abs(north) > 599 * 10 ** 8 or"),
 'N24 309 more than 300 holes: only the first 300 have a length': (LEN, LEN.replace('in part for', 'in part[:301] for')),
 'N25 309 a part without a ring adds a length of 1': ("for r in part for a, b in edges(r)); a =", "for r in part for a, b in edges(r)) + (1 if len(o) > 9 and [] in o else 0); a ="),
 'N26 295 a part without a ring adds a square of one unit at (0, 0)': (SUM, SUM.replace('enumerate(p)', 'enumerate(p or [[(0, 0), (1, 0), (1, 1), (0, 1)]])')),
 'N27 295 an area that is known and more than 200 places: the last place is blank': (PL, '    for p in (places[:-1] + [None] if len(places) > 201 else places):\n'),
 'V03 309 an outer ring of 6 corners or more, given with its first corner again, has no length': outer_len('len(r) > 6 and r[0] == r[-1]'),
 'V06 295 a place at 0.5 degrees west and north of 59 degrees is out of range': (RG, RG + ' any(p is not None and p[0] == -DEGREE // 2 and p[1] > 59 * DEGREE for p in places) or'),
 'V18 295 two neighbouring places more than 340 degrees apart are out of range': (RG, RG + ' any(None not in (p, q) and abs(p[0] - q[0]) > 340 * DEGREE for p, q in zip(places, places[1:])) or'),
 'V10 309 a stored area of 1 to 9 beside seven parts is no answer': ('else stored\n', 'else (0 if stored is not None and len(o) == 7 and stored < 10 else stored)\n'),
 'V19 295 two neighbouring places more than 340 degrees apart, of which none is at 180 degrees, are out of range': (RG, RG + ' any(None not in (p, q) and abs(p[0] - q[0]) > 340 * DEGREE and max(abs(p[0]), abs(q[0])) < 180 * DEGREE for p, q in zip(places, places[1:])) or'),
}
if __name__ == '__main__':
    hand = list(examples.by_hand()); every = list(examples.all_cases(4000, 1))
    for name, (a, b) in CH.items():
        if text.count(a) != 1: print('NOT ONCE', text.count(a), name); continue
        m = types.ModuleType('changed'); exec(text.replace(a, b), m.__dict__); found = []; other = 0
        for n, (g, what, q, want) in enumerate(every):
            try: got = m.outline_figures(q)
            except Exception as e: got = repr(e)
            if got != want:
                if n < len(hand): found.append(what)
                else: other += 1
        print(f'{name} | by hand {len(found)} {found[:1]} | by chance {other}', flush=True)
