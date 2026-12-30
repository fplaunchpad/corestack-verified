"""The changes p1 to p6 of vox_b.py in model.py."""
OV = "over = 1 if not mean else C if by_days else 8 * n"
C = [('p1', 'divisor at most 366 days', [(OV, "over = 1 if not mean else min(C, 366) if by_days else 8 * n")]),
 ('p2', 'divisor of at most 400 images', [(OV, "over = 1 if not mean else C if by_days else 8 * min(n, 400)")]),
 ('p3', 'lo above hi without an image', [("or lo > hi: return", "or shots and lo > hi: return")]),
 ('p4', 'Image not asked above 500', [("if any(off(0, d, LAST)", "if n <= 500 and (any(off(0, d, LAST)"), ("for d, m in zip(shots, shots[1:])): return [IMAGE]", "for d, m in zip(shots, shots[1:]))): return [IMAGE]")]),
 ('p5', 'Block without an image', [("if off(1, wide, 400)", "if n and (off(1, wide, 400)"), ("top + high > 43_200: return [BLOCK]", "top + high > 43_200): return [BLOCK]")]),
 ('p6', 'least days of a total', [("by_days and C < least", "by_days and mean and C < least")])]
