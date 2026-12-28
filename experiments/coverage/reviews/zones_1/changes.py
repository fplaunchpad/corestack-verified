"""The 40 changes of review 1, and the extra ones (numbers from 41 on). Written before breaks.py was read.
usage: changes.py SOURCE_ZONES NUMBER TARGET   writes a patched copy of the folder zones to TARGET."""
import pathlib, shutil, sys
C, B = 'code', 'both'
CHANGES = {
# ---- bodies from maps
1: (C, 'bodies', 'the north-east neighbour is forgotten one column too early', [('trees.ml', '(corner && c < w - 1 && w <= x)', '(corner && c < w - 2 && w <= x)')]),
2: (C, 'bodies', 'a body that is left out uses up a number', [('bodies.ml', '(if stay then next + 1 else next)', '(next + 1)')]),
3: (C, 'bodies', 'too large is asked before too wide', [('bodies.ml', '''    if Figure.wider g g.dx (item t.left_ b) (item t.right_ b) || Figure.wider g g.dy (item t.low_ b) (item t.high_ b) then Too_wide p
    else if Figure.too_large area then Too_large p''', '''    if Figure.too_large area then Too_large p
    else if Figure.wider g g.dx (item t.left_ b) (item t.right_ b) || Figure.wider g g.dy (item t.low_ b) (item t.high_ b) then Too_wide p''')]),
4: (C, 'bodies', 'strict looks at the last year too with but_last', [('bodies.ml', 'Strict -> always codes i', 'Strict -> always g.codes i')]),
5: (C, 'bodies', 'bodies with exactly least pixels are left out', [('bodies.ml', 'let stay = Bigint.( <= ) g.least', 'let stay = Bigint.( < ) g.least')]),
6: (C, 'bodies', 'latitude of the southern edge of the pixels', [('bodies.ml', '(2Z * g.y0 - g.dy) * k - 2Z * g.dy * of_int (item t.rows_ b)', '(2Z * g.y0 - 2Z * g.dy) * k - 2Z * g.dy * of_int (item t.rows_ b)')]),
7: (B, 'bodies', 'only the byte 1 is inside', [('maps_spec.ml', 'byte g.inside i <> 0 && water_once', 'byte g.inside i = 1 && water_once'), ('bodies.ml', 'get g.inside i <> 0', 'get g.inside i = 1')]),
8: (B, 'bodies', 'NUMBERS is not given when there is no body', [('program.ml', '(match o.answer with Maps (Bodies_spec.Found b, _) -> Some b.numbers', '(match o.answer with Maps (Bodies_spec.Found b, _ :: _) -> Some b.numbers'),
    ('program.ml', '(match answer with Maps (Bodies_spec.Found b, _) -> Some b.numbers', '(match answer with Maps (Bodies_spec.Found b, _ :: _) -> Some b.numbers')]),
9: (B, 'bodies', 'exactly 2 degrees is too wide', [('maps_spec.ml', '= 2Z * g.unit_of < (of_int high - of_int low + 1Z) * step', '= 2Z * g.unit_of <= (of_int high - of_int low + 1Z) * step')]),
10: (B, 'bodies', 'but_last leaves out the first year', [('maps_spec.ml', 'But_last, _ :: _ :: _ -> without_last g.codes', 'But_last, _ :: (_ :: _ as later) -> later')]),
11: (B, 'bodies', 'the zones of the bodies are not rounded as asked', [('program_spec.ml', 'Bodies_spec.Found b -> all_zoned h.round b.bodies z', 'Bodies_spec.Found b -> all_zoned Zone_spec.No_round b.bodies z'),
    ('program.ml', 'Maps (r, zones h.round b.bodies)', 'Maps (r, zones Zone_spec.No_round b.bodies)')]),
12: (B, 'bodies', 'kx and ky change places in the line of a body', [('program_spec.ml', 'f.x :: f.y :: scale_numbers s (zone_numbers z [])', 'f.x :: f.y :: scale_numbers { s with east = s.north; north = s.east } (zone_numbers z [])')]),
# ---- outlines and stored areas
13: (C, 'outlines', 'the scales are taken at the longitude', [('outline.ml', 'Zone.scales centre.cy', 'Zone.scales centre.cx')]),
14: (C, 'outlines', 'the stored area counts also for shape', [('outline.ml', 'used_area prefer stored s.shape_area', 'used_area Stored stored s.shape_area')]),
15: (C, 'outlines', 'also the area of the outline has to be in range', [('outline.ml', 'if area_in a then', 'if area_in a && area_in s.shape_area then')]),
16: (C, 'outlines', 'a watershed is refused for its area', [('outline.ml', '| Watershed -> ghost_ (right_def u l w (Centre s)); Centre s', '| Watershed -> ghost_ (right_def u l w (Centre s)); if area_in s.shape_area then Centre s else Area_out_of_range s')]),
17: (B, 'outlines', 'only the first hole of a part is taken away', [('outline_spec.ml', 'r :: rest -> plus (negated (of_ring r)) (holes rest)', 'r :: _ -> plus (negated (of_ring r)) (none ())')]),
18: (B, 'outlines', 'the scales are those of the latitude cut to 10^-7 degrees', [('outline_spec.ml', 'Zone_spec.scales_right s.centre.cy s.scales', 'Zone_spec.scales_right (s.centre.cy / 100Z * 100Z) s.scales'), ('outline.ml', 'Zone.scales centre.cy', 'Zone.scales (centre.cy / 100Z * 100Z)')]),
19: (B, 'outlines', 'a last corner at the latitude of the first is not counted', [('outline_spec.ml', 'if same q first then 0Z else 1Z', 'if q.y = first.y then 0Z else 1Z')]),
20: (B, 'outlines', 'a part whose holes are larger than its ring adds nothing', [('outline_spec.ml', 'r :: rest -> plus (of_ring r) (holes rest)', 'r :: rest -> let s = plus (of_ring r) (holes rest) in if s.a < 0Z then none () else s')]),
# ---- radius, scales and zone
21: (C, 'zone', 'm is cut instead of rounded', [('zone.ml', 'let metres = Real_spec.nearest second (1000Z * u) in', 'let metres = second / (1000Z * u) in')]),
22: (C, 'zone', 'beyond compares with one square centimetre less', [('zone.ml', 'beyond = Real_spec.is_beyond r a;', 'beyond = Real_spec.is_beyond r (a - 1Z);')]),
23: (C, 'zone', 'any number whose square is not above n is taken for the root', [('zone.ml', 'if 0Z <= r && r * r <= n && n < (r + 1Z) * (r + 1Z) then r', 'if 0Z <= r && r * r <= n then r')]),
24: (C, 'zone', 'Lean reads the logarithm of 2, Vox compiles 0.693147: the end of the number stands in what is a comment for Vox alone',
    [('real_spec.ml', '= 693_147_180_559_945_309_417_232_121_458_176_568Z', '= 693_147_000_000_000_000_000_000_000_000_000_000Z (* " (* *) + 180_559_945_309_417_232_121_458_176_568Z (* " *)')]),
25: (C, 'zone', 'sure is always true for none', [('zone.ml', '(Real_spec.clear (first + second) u slack)\n', 'true\n')]),
26: (B, 'zone', 'the zone is a square', [('zone_spec.ml', '0Z <= r && right * right + up * up <= far * far', '0Z <= r && right * right <= far * far && up * up <= far * far')]),
27: (B, 'zone', 'sure is false where it should be true: with bounds a million times as wide', [('real_spec.ml', 'let[@def] sure_none (a : t) = clear (first a + second a) (unit_of ()) (slack ())', 'let[@def] sure_none (a : t) = clear (first a + second a) (unit_of ()) (slack ()) && clear (first a + second a) (unit_of ()) (1_000_000Z * slack ())'),
    ('zone.ml', '(Real_spec.clear (first + second) u slack)\n', '(Real_spec.clear (first + second) u slack && Real_spec.clear (first + second) u (1_000_000Z * slack))\n')]),
28: (B, 'zone', 'beyond is worked out with the radius that is not rounded to metres', [('zone_spec.ml', '(Real_spec.is_beyond z.radius a)', '(Real_spec.is_beyond (Real_spec.radius_none a) a)'), ('zone.ml', 'beyond = Real_spec.is_beyond r a;', 'beyond = Real_spec.is_beyond (Real_spec.radius_none a) a;')]),
29: (B, 'zone', 'the area of the zone is cut', [('real_spec.ml', 'let[@def] zone_area (r : t) = nearest (pi20 () * r * r) (100_000_000Z * ten20 ())', 'let[@def] zone_area (r : t) = pi20 () * r * r / (100_000_000Z * ten20 ())')]),
30: (B, 'zone', 'the weight is 1 from 0.6 ha on', [('real_spec.ml', 'if a < 148_000_000Z then', 'if a < 60_000_000Z then')]),
# ---- windows
31: (C, 'windows', 'always accept', [('program.ml', 'Window_spec.window w.first w.last w.partly)\n', 'Window_spec.window w.first w.last Window_spec.Accept)\n')]),
32: (B, 'windows', 'the last year ends in June of the same number', [('window_spec.ml', '{ year = y + 1Z; month = 6Z; day = 30Z }', '{ year = y; month = 6Z; day = 30Z }')]),
33: (B, 'windows', 'a year begins in June', [('window_spec.ml', 'if 7Z <= d.month then d.year', 'if 6Z <= d.month then d.year')]),
34: (B, 'windows', 'a window of one day is refused', [('window_spec.ml', 'else if earlier b a then', 'else if not (earlier a b) then')]),
35: (B, 'windows', 'every hundredth year is without 29 February', [('window_spec.ml', '(not (modulo y 100Z = 0Z) || modulo y 400Z = 0Z)', 'not (modulo y 100Z = 0Z)')]),
# ---- reading and writing
36: (C, 'files', 'NUMBERS has the highest byte first', [('run.ml', 'set_int32_le', 'set_int32_be')]),
37: (C, 'files', 'the maps are taken in the wrong order', [('run.ml', 'List.map read maps', 'List.rev_map read maps')]),
38: (C, 'files', 'the lines of the bodies are given from the last to the first', [('program.ml', 'let output = { answer; lines = lines_of answer;', 'let output = { answer; lines = List.rev (lines_of answer);')]),
39: (C, 'files', 'the areas of the rows are taken from the south', [('program.ml', 'let back = backwards_onto l [] in\n', 'let back = l in\n')]),
40: (B, 'files', 'the places of dy are not looked at for the common denominator', [('format_.ml', '(most (places dx) (places dy))', '(places dx)')]),
# ---- extra, not counted among the 40, all written before breaks.py was read
41: (B, 'extra', 'only the last hole of a part is taken away', [('outline_spec.ml', 'r :: rest -> plus (negated (of_ring r)) (holes rest)', 'r :: rest -> let h = holes rest in if h.a < 0Z then h else plus (negated (of_ring r)) h')]),
42: (B, 'extra', 'the scales of a circle are those of the latitude cut to 10^-7 degrees', [('program_spec.ml', 'Zone_spec.scales_right c.cy s', 'Zone_spec.scales_right (Bigint.( * ) (Bigint.( / ) c.cy 100Z) 100Z) s'), ('program.ml', 'Zone.scales c.cy', 'Zone.scales (Bigint.( * ) (Bigint.( / ) c.cy 100Z) 100Z)')]),
43: (B, 'extra', 'the rounding of an outline is read and forgotten', [('format_.ml', 'Some p, Some r -> Some (Outline_spec.Body (p, stored_of stored, r))', 'Some p, Some _ -> Some (Outline_spec.Body (p, stored_of stored, Zone_spec.No_round))')]),
44: (B, 'extra', 'a position with more than 20 decimals is unreadable', [('decimal.ml', '-400Z <= d.power && d.power <= 400Z', '-20Z <= d.power && d.power <= 400Z')]),
45: (C, 'extra', 'as 24, with a smaller error', [('real_spec.ml', '= 693_147_180_559_945_309_417_232_121_458_176_568Z', '= 693_147_100_000_000_000_000_000_000_000_000_000Z (* " (* *) + 80_559_945_309_417_232_121_458_176_568Z (* " *)')]),
46: (B, 'extra', 'sure_beyond is false for an area of 1 cm2', [('real_spec.ml', 'let[@def] sure_beyond (r : t) (a : t) = (pi20 () + 1Z) * r * r <= 100Z * ten20 () * a', 'let[@def] sure_beyond (r : t) (a : t) = (pi20 () + 2_000_000_000_000_000_000Z) * r * r <= 100Z * ten20 () * a')]),
47: (B, 'extra', 'no area is asked before too wide, order of reasons', [('outline_spec.ml', 'else if not (narrow u (all_box Nothing l)) then Some Too_wide\n  else let s = of_outline l in if s.a <= 0Z then Some No_area else', 'else let s = of_outline l in if s.a <= 0Z then Some No_area else if not (narrow u (all_box Nothing l)) then Some Too_wide else')]),
}
def make(source, number, target):
    shutil.rmtree(target, ignore_errors=True); shutil.copytree(source, target)
    for f, old, new in CHANGES[number][3]:
        p = pathlib.Path(target) / f; t = p.read_text()
        if t.count(old) != 1: raise SystemExit(f'{number}: {t.count(old)} places in {f}: {old[:60]}')
        p.write_text(t.replace(old, new))
if __name__ == '__main__': make(sys.argv[1], int(sys.argv[2]), sys.argv[3])
