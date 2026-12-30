"""A second list, written after examples.py was read and before breaks.py: refusals and outlines, where no law of the contract says what is refused or that an outline is all of its corners."""
S = "def sides(o): return [(r[i - 1], r[i]) for part in o for r in part for i in range(len(r))]"
OUT = "if not all(abs(x) <= 180 * UNIT and abs(y) <= 60 * UNIT for r in rings for x, y in r): yield 18"
W = "if not all(ok(v, -10 ** 18, 10 ** 18) for _, lists in q['weather'] for l in lists for v in l): yield 16"
TIME = "any(s >= t for s, t in zip(times, times[1:]))"
TREES = "any(not 1 <= len(trees) <= 1000 or not all(map(forest.is_tree, trees)) for _, trees in q['forests'])"
CELL = "if position(q) and any(stored(q, *c) is None for (i, j) in corners(q) for c in below(q, i, j)): yield 17"
def out(who): return [(OUT, OUT.replace("for r in rings for x, y in r", who))]
ALLR = "(r for o in [q['area'], *(o for _, o in q['zones'])] for part in o for r in part%s) for x, y in r%s"
C = [
 ('b1', 'Outline: the holes are not looked at', out("for r in " + ALLR % ('[:1]', ''))),
 ('b2', 'Outline: only the first 100 corners of a ring', out("for r in " + ALLR % ('', '[:100]'))),
 ('b3', 'Outline: only the first ten zones', out("for r in (r for o in [q['area'], *(o for _, o in q['zones'][:10])] for part in o for r in part) for x, y in r")),
 ('b4', 'Outline: only the first ten parts', out("for r in (r for o in [q['area'], *(o for _, o in q['zones'])] for part in o[:10] for r in part) for x, y in r")),
 ('b5', 'Outline: a ring of one corner is not looked at', out("for r in rings if len(r) > 1 for x, y in r")),
 ('b6', 'Weather: only the images of the 24 hours', [(W, W.replace("for l in lists", "if q['time'] - HALF_DAY <= _ < q['time'] + HALF_DAY for l in lists"))]),
 ('b7', 'Weather: only the first ten images', [(W, W.replace("in q['weather'] for l", "in q['weather'][:10] for l"))]),
 ('b8', 'Weather: only the cells that count', [(W, "if position(q) and not any(stored(q, *c) is None for (i, j) in corners(q) for c in below(q, i, j)) and not all(ok(l[stored(q, *c)], -10 ** 18, 10 ** 18) for _, lists in q['weather'] for l in lists for (i, j) in corners(q) for c in below(q, i, j)): yield 16")]),
 ('b9', 'Weather: the last cell of a block with more than 100 cells is not looked at', [(W, W.replace("for v in l)", "for v in (l[:-1] if len(l) > 100 else l))"))]),
 ('b10', 'Time: the order of the images is looked at in the first ten only', [(TIME, "any(s >= t for s, t in zip(times[:10], times[1:10]))")]),
 ('b11', 'Time: only images of the 24 hours need an order', [(TIME, "any(s >= t for s, t in zip(times, times[1:]) if abs(s - q['time']) <= HALF_DAY)")]),
 ('b12', 'Tree: only the first ten trees of a forest are looked at', [(TREES, TREES.replace("forest.is_tree, trees)", "forest.is_tree, trees[:10])"))]),
 ('b13', 'Tree: only the first ten forests', [(TREES, TREES.replace("in q['forests'])", "in q['forests'][:10])"))]),
 ('b14', 'Tree: is not asked when no zone is touched', [(TREES, TREES[:-1] + " if q['zones'])")]),
 ('b15', 'Cells: with degree a cell is there when its first of 16 is', [(CELL, CELL.replace("in below(q, i, j))", "in below(q, i, j)[:1])"))]),
 ('b16', 'Cells: a right cell with a weight below 10^-9 is not asked for', [(CELL, CELL.replace("in corners(q) for", "in {c: w for c, w in corners(q).items() if w > F(1, 10 ** 9)} for"))]),
 ('b17', 'Cells: is not asked when a number of the pixel is missing', [(CELL, CELL.replace("if position", "if None not in q['bands'] and position"))]),
 ('b18', 'Cells: is not asked when there is no zone', [(CELL, CELL.replace("if position", "if q['zones'] and position"))]),
 ('b19', 'a hole of one or two corners is skipped', [(S, S.replace("for r in part for", "for n, r in enumerate(part) if n == 0 or len(r) > 2 for"))]),
 ('b20', 'a part whose outer ring is empty is skipped', [(S, S.replace("for part in o for", "for part in o if part and part[0] for"))]),
 ('b21', 'an outline ends at a part without a ring', [(S, S.replace("for part in o for", "for part in (o[:o.index([])] if [] in o else o) for"))]),
 ('b22', 'Zone: two numbers alike in the zones that have no outline are fine', [("([z for z, _ in q['zones']],", "([z for z, o in q['zones'] if o],")]),
 ('b23', 'Zone: a number of a forest above 100 is fine when no zone has it', [("if any(not all(1 <= z <= 100 for z in l) or", "if any(not all(1 <= z <= 100 for z in l if n == 0 or z < 1) or"), ("for l in ([z for z, _ in q['zones']], [z for z, _ in q['forests']])", "for n, l in enumerate(([z for z, _ in q['zones']], [z for z, _ in q['forests']]))")]),
 ('b24', 'Scale: is not asked without a figure', [("if not (1 <= q['a'] <= 10 ** 9 and 1 <= q['b'] <= 10 ** 9): yield 21", "if not (1 <= q['a'] <= 10 ** 9 and 1 <= q['b'] <= 10 ** 9) and (q['weather'] and q['zones']): yield 21")]),
 ('b25', 'Block: is not asked without an image', [("if not (1 <= w <= 400", "if times and not (1 <= w <= 400")]),
 ('b26', 'Position: column and row are not looked at when the place is in range', [("and 0 <= column <= 10 ** 7 and 0 <= row <= 10 ** 7", "and 0 <= column and 0 <= row <= 10 ** 7")]),
 ('b27', 'Scene: a wrong number beside a missing one is no Scene', [("if not all(ok(v, 0, 65_535) for v in q['bands']): yield 12", "if None not in q['bands'] and not all(ok(v, 0, 65_535) for v in q['bands']): yield 12")]),
 ('b28', 'Size: 101 images are fine when none is of the 24 hours', [("len(times) > 100", "len([t for t in times if abs(t - q['time']) <= HALF_DAY]) > 100")]),
 ('b29', 'a hole that touches the area from inside: a corner of the area on the side of a hole does not count', [("def meet(s, t): return any(lies(p, t) for p in s) or", "def meet(s, t): return any(lies(p, t) for p in s if p != s[0]) or")]),
 ('b30', 'the first of two zones that lie in one another is passed over', [("zone = next((z for z, o in q['zones'] if touch(q['area'], o)), None)", "zone = next((z for n, (z, o) in enumerate(q['zones']) if touch(q['area'], o) and not (n + 1 < len(q['zones']) and q['zones'][n + 1][1] == o)), None)")]),
]
