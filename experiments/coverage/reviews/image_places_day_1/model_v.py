"""The changes v1 to v11 of vox_a.py in model.py."""
S = "def sides(o): return [(r[i - 1], r[i]) for part in o for r in part for i in range(len(r))]"
P = lambda e: [(S, S.replace("for part in o for r in part for", e))]
C = [
 ('v1', 'Weather', [("for v in l): yield 16", "for v in l) and q['zones']: yield 16")]),
 ('v2', 'area', [("for r in rings for x, y in r): yield 18", "for r in (rings if q['zones'] else []) for x, y in r): yield 18")]),
 ('v3', 'ring over 1,000', [("for r in rings for x, y in r): yield 18", "for r in rings if len(r) <= 1000 for x, y in r): yield 18")]),
 ('v4', 'order', [("if not all(ok(t, -10 ** 14, 10 ** 14) for t in [q['time'], *times]) or any(", "if not all(ok(t, -10 ** 14, 10 ** 14) for t in [q['time'], *(times if q['zones'] else [])]) or q['zones'] and any(")]),
 ('v6', 'Block', [("if not (1 <= w <= 400", "if times and not (1 <= w <= 400")]),
 ('v7', 'Size', [("len(q['zones']) > 100", "len(q['zones']) > 100 and q['forests']")]),
 ('v8', 'hole of two', P("for part in o for r in (part[:1] if len(part) == 2 and len(part[1]) < 3 else part) for")),
 ('v9', 'first ring empty', P("for part in o for r in (part if part and part[0] else []) for")),
 ('v10', 'part without a ring', P("for part in (o[:o.index([])] if [] in o else o) for r in part for")),
 ('v11', 'ring of 1,001 to 3,999', P("for part in o for r in part if not 1000 < len(r) < 4000 for")),
]
