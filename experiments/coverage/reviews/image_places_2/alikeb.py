"""Pet, version 2: changes made everywhere alike, as edits of model.py. None of them is in the list of the first review."""
OV = "over = 1 if not mean else C if by_days else 8 * n"
IN = "inside = [(c, s, v) for d, s, v in images if (c := max(0, min(d + s, t) - max(d, f)) if by_days else s if f <= d < t else 0)]"
VAL = "if any(off(-10 ** 6, v, 10 ** 6) for *_, l in shots for v in l) or"
CELL = "if any(p and not (0 <= c - left < wide"
FIG = "g, h = (nearest((x + y) / over * a / b) for x, y in zip(shared, own))"
C = [
 ('c1', 'mean by days: over at most 366 days', [(OV, OV.replace("else C if by_days", "else min(C, 366) if by_days"))]),
 ('c2', 'mean by start: over at most 46 images', [(OV, OV.replace("8 * n", "8 * min(n, 46)"))]),
 ('c3', 'mean by days: over at least 8 days', [(OV, OV.replace("else C if by_days", "else max(C, 8) if by_days"))]),
 ('c4', 'a stored 0 is missing when lo is 0', [("lo <= v <= hi else None", "lo <= v <= hi and (v or lo) else None")]),
 ('c5', 'only the first 366 days of a window', [("for f, t in days:\n", "for f, t in days:\n        t = min(t, f + 366)\n")]),
 ('c6', 'a figure below 0 is 0', [(FIG, FIG.replace("nearest((x + y) / over * a / b)", "max(0, nearest((x + y) / over * a / b))"))]),
 ('c7', 'a cell with less than a thousandth of the weight is no value alone', [("return None if not known[0] or", "return None if not known[0] or sum(p for p, _ in known[0]) < F(1, 1000) or")]),
 ('c8', 'the bounds of the cosine are 10^-20 apart', [("WIDE = F(1, 10 ** 40)", "WIDE = F(1, 10 ** 20)")]),
 ('c9', 'Value: only images of a window', [(VAL, VAL.replace("in shots for v in l)", "in [m for m in shots if any(m[0] < t and m[0] + m[1] > f for f, t in days)] for v in l)"))]),
 ('c10', 'Value: only the first four numbers of a block', [(VAL, VAL.replace("for v in l)", "for v in l[:4])"))]),
 ('c11', 'Least: is asked by days only', [("if off(1, least, 366)", "if by_days and off(1, least, 366)")]),
 ('c12', 'Value: lo above hi is fine without an image', [("or lo > hi: return", "or shots and lo > hi: return")]),
 ('c13', 'Image: the order is looked at in the first 46 only', [("in zip(shots, shots[1:])", "in zip(shots[:46], shots[1:46])")]),
 ('c14', 'Cells: is not asked when no window has an image', [(CELL, CELL.replace("if any(", "if any(d < t and d + s > f for d, s, _ in shots for f, t in days) and any("))]),
 ('c15', 'Cells: a lower cell is not asked for in the last row of a tile', [(CELL, CELL.replace("p and not", "p and not (l == r + 1 and l % 2400 == 0) and not"))]),
 ('c16', 'the left column is given also when it is open', [("return [0, None, r, *[None, 5", "return [0, k, r, *[None, 5")]),
 ('c17', 'Block: a block over the edge between two tiles is refused', [("return [BLOCK]", "return [BLOCK]\n    if wide > 1 and left // 2400 != (left + wide - 1) // 2400: return [BLOCK]")]),
 ('c18', 'an image that has 4 days or fewer in the window does not count by days', [(IN, IN.replace("min(d + s, t) - max(d, f)", "(x if (x := min(d + s, t) - max(d, f)) > 0 and (x > 4 or x == s or t - f < 9) else 0)"))]),
 ('c19', 'the least days are asked for the total only', [("if by_days and C < least", "if by_days and not mean and C < least")]),
 ('c20', 'the least days are at most those of the window', [("if by_days and C < least", "if by_days and C < min(least, t - f)")]),
 ('c21', 'mean by days: an image with a gap has half of its days in the divisor', [(OV, OV + "\n        if mean and by_days and n > 40: over = sum(c for c, _, v in known if v[0]) or C")]),
 ('c22', 'the cells of row 0 to the north of the grid', [("k = math.floor(ends[0])", "k = math.floor(ends[0]); r = min(r, 43_198)")]),
 ('c23', 'Position: 180 degrees east is refused', [("abs(x) > 180 * under or", "abs(x) > 180 * under or x == 180 * under or")]),
 ('c24', 'an open figure of a total is rounded down', [("out += [g, 0, n, C] if g == h else [None, 5, n, C]", "out += [min(g, h), 0, n, C] if g == h or not mean else [None, 5, n, C]")]),
]
