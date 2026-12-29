"""The 40 changes of this review: (number, group, what, [(file, old, new, how often)]). contract.ml and words.ml are the texts that build.sh writes.
In words.ml OLD is looked for without the names of modules, and NEW gets those of OLD."""
MC, MS, PM, SL, ME, W, CT, MO, RC, RS, AS = 'made_code.ml', 'made_spec.ml', 'plain_made.ml', 'series_laws.ml', 'met_laws.ml', 'words.ml', 'contract.ml', 'model.py', 'ring_code.ml', 'ring_spec.ml', 'asked_spec.ml'
C = []
def add(group, what, *patches): C.append((len(C) + 1, group, what, [p if len(p) == 4 else (*p, 1) for p in patches]))
# ------------------------------------------------------------------ in the code alone
code = lambda what, *p: add('code', what, *p)
code('an image takes the class map behind the one that it names', (MC, 'let c = read (4 + k) - 1 in', 'let c = read (4 + k) in'))
code("S' is made from W in the place of S", (MC, 'Pixel_spec.nearest (Bigint.mul t.s up) down', 'Pixel_spec.nearest (Bigint.mul whole up) down'))
code('the images of a series are looked for behind T times n classes, not C times n', (MC, 'else h.s + h.classes + (k - h.s - h.n) in', 'else h.s + h.values + (k - h.s - h.n) in'))
code('only the classes of the first map are checked', (MC, 'fit_of q inner_read s classes 0 255 true', 'fit_of q inner_read s n 0 255 true'))
code('an image may name any map up to 1,000', (MC, 'fit_of q inner_read names t 1 c false', 'fit_of q inner_read names t 1 1_000 false'))
code('Unit is looked at before Map', (MC, 'else if not (fit_of q inner_read names t 1 c false) then 18\n      else if not (fits (read 2) 1 1_000_000_000 false && fits (read 3) 1 1_000_000_000_000 false) then 19',
     'else if not (fits (read 2) 1 1_000_000_000 false && fits (read 3) 1 1_000_000_000_000 false) then 19\n      else if not (fit_of q inner_read names t 1 c false) then 18'))
code('a code M becomes the class 0 in question 4', (MC, 'as_class (Ring_code.code_of h.point (Ring_code.spot_of r ring_read h.first n (k - s))) end', 'let v = as_class (Ring_code.code_of h.point (Ring_code.spot_of r ring_read h.first n (k - s))) in if v = Pixel_spec.missing then 0 else v end'))
code('the images of question 4 are read n places too far', (MC, 'let j = if k < s then k else k - n in', 'let j = if k < s then k else k in'))
code('the two n of question 4 may differ', (MC, 'if n <> ring_read 1 || bytes', 'if bytes'))
code('in question 4 the reasons of question 2 come before the missing numbers of question 1', (MC, "else if length < 1 + long_ + 9 then 2\n  else begin", 'else if why <> 0 then why\n  else if length < 1 + long_ + 9 then 2\n  else begin'))
code('the 1 at the head of the groups in question 4 is not looked at', (MC, 'if group_read 0 <> 1 then 2\n    else if why', 'if why'))
code('the rings of question 4 are taken as one number longer', (MC, 'then 11 + l + 4 * n else 11', 'then 12 + l + 4 * n else 11'))
code('the open of each map is the area', (MC, 'Pixel_spec.Number open_ :: own end', 'Pixel_spec.Number whole :: own end'))
code('a pixel on the inner circle is in ring 1', (RC, 'if Bigint.( <= ) d (circle c 0) then begin', 'if Bigint.( < ) d (circle c 0) then begin'))
# ------------------------------------------------------------------ in the definition and the code
both = lambda what, *p: add('definition and code', what, *p)
both("S' is rounded down", (MS, 'nearest (Bigint.mul s (big (number b 2))) (big (number b 3))', 'Bigint.div (Bigint.mul s (big (number b 2))) (big (number b 3))'), (MC, 'Pixel_spec.nearest (Bigint.mul t.s up) down', 'Bigint.div (Bigint.mul t.s up) down'))
both("a' and b' change places", (MS, 'nearest (Bigint.mul s (big (number b 2))) (big (number b 3))', 'nearest (Bigint.mul s (big (number b 3))) (big (number b 2))'), (MC, 'map_groups_of b (big (read 2)) (big (read 3))', 'map_groups_of b (big (read 3)) (big (read 2))'),
     (MC, '(up : {v : Bigint.t | v = big (number b 2)}) (down : {v : Bigint.t | v = big (number b 3)})', '(up : {v : Bigint.t | v = big (number b 3)}) (down : {v : Bigint.t | v = big (number b 2)})'))
both('the open of each map is the area', (MS, 'Number (weights (without_class (pixels_from p (-1) 0))) :: map_groups', 'Number (weights (pixels_from p (-1) 0)) :: map_groups'), (MC, 'Pixel_spec.Number open_ :: own end', 'Pixel_spec.Number whole :: own end'))
both('n times C may be 10^9 + 1', (MS, '(big c) (big n)) 1_000_000_000Z', '(big c) (big n)) 1_000_000_001Z'), (MC, '(big c) (big n)) 1_000_000_000Z', '(big c) (big n)) 1_000_000_001Z'))
both('C may be 1,001', (MS, 'c <= 1_000 &&', 'c <= 1_001 &&'), (MC, 'c <= 1_000 &&', 'c <= 1_001 &&'))
both('a class that is wrong comes before a weight in a series', (MS, 'if why = 12 then 12\n    else if not (all_fit q (maps_start b) (times c n) 0 255 true) then 13', 'if not (all_fit q (maps_start b) (times c n) 0 255 true) then 13'), (MC, 'if why = 12 then 12\n      else if not (fit_of q inner_read s classes 0 255 true) then 13', 'if not (fit_of q inner_read s classes 0 255 true) then 13'))
both('a wrong class in a later map comes behind Limits, Value, Least and Scale', (MS, 'else if not (all_fit q (maps_start b) (times c n) 0 255 true) then 13\n    else if why <> 0 then why', 'else if why <> 0 then why\n    else if not (all_fit q (maps_start b) (times c n) 0 255 true) then 13'), (MC, 'else if not (fit_of q inner_read s classes 0 255 true) then 13\n      else if why <> 0 then why', 'else if why <> 0 then why\n      else if not (fit_of q inner_read s classes 0 255 true) then 13'))
both('Unit is looked at before Map', (MS, 'else if not (all_fit q (names_start b) (images q) 1 c false) then 18\n    else if not (fits (number b 2) 1 1_000_000_000 false && fits (number b 3) 1 1_000_000_000_000 false) then 19', 'else if not (fits (number b 2) 1 1_000_000_000 false && fits (number b 3) 1 1_000_000_000_000 false) then 19\n    else if not (all_fit q (names_start b) (images q) 1 c false) then 18'),
     (MC, C[5][3][0][1], C[5][3][0][2]))
both('a code M is the class 0', (MS, 'Some c -> c | None -> missing) | _ -> missing', 'Some c -> c | None -> missing) | _ -> 0'))
both('in question 4 the reasons of question 2 come first', (MS, 'if why = 21 then 21\n  else if count b', 'if why = 21 then 21\n  else if why <> 0 then why\n  else if count b'), (MC, "else if length < 1 + long_ + 9 then 2\n  else begin", 'else if why <> 0 then why\n  else if length < 1 + long_ + 9 then 2\n  else begin'))
both('the two n of question 4 may differ', (MS, 'if pixels q <> pixels r || extent', 'if extent'), (MC, 'if n <> ring_read 1 || bytes', 'if bytes'))
both('a height equal to that of the point is lower', (RS, 'not (Bigint.( < ) v h)', 'not (Bigint.( <= ) v h)'), (RC, 'not (Bigint.( < ) v h)', 'not (Bigint.( <= ) v h)'))
both('the point is in ring 1 for each inner', (RS, 'k = 1 && Bigint.equal c.inner 0Z && Bigint.equal d 0Z', 'k = 1 && Bigint.equal d 0Z'), (RC, 'if Bigint.equal c.inner 0Z && Bigint.equal d 0Z', 'if Bigint.equal d 0Z'))
both('the names of the maps are read from the last image to the first', (MS, 'number (inner b) (names_start b + t) - 1', 'number (inner b) (names_start b + images (inner b) - 1 - t) - 1'), (MC, 'm.base.values + t in', 'm.base.values + images_ - 1 - t in'))
# ------------------------------------------------------------------ everywhere alike
alike = lambda what, *p: add('everywhere', what, *p)
def consts(old, new, big_=False):
    z = 'Z' if big_ else ''
    return z
# 29: C up to 1,001
alike('C may be 1,001', (MS, 'c <= 1_000 &&', 'c <= 1_001 &&'), (MC, 'c <= 1_000 &&', 'c <= 1_001 &&'), (PM, 'outside 1Z (whole b 1) 1_000Z', 'outside 1Z (whole b 1) 1_001Z'), (SL, 'c <= 1_000', 'c <= 1_001', 4), (SL, 'a <= 1_000}', 'a <= 1_001}'), (SL, 'maps b <= 1_000', 'maps b <= 1_001'),
      (SL, 'outside_told b 1 1 1_000;', 'near_def 1_001; outside_told b 1 1 1_001;', 2), (SL, 'outside 1Z (whole b 1) 1_000Z', 'outside 1Z (whole b 1) 1_001Z'), (ME, 's.c <= 1_000', 's.c <= 1_001'), (CT, 'c <= 1_000', 'c <= 1_001'), (W, 'c <= 1_000 &&', 'c <= 1_001 &&', 2), (W, 'outside 1Z (whole b 1) 1_000Z', 'outside 1Z (whole b 1) 1_001Z'), (MO, 'within(C, 1, 1000)', 'within(C, 1, 1001)'))
# 30: b' up to 2 10^12
Bq = '1_000_000_000_000'; Bn = '2_000_000_000_000'
alike("b' may be 2 10^12", (MS, 'fits (number b 3) 1 ' + Bq, 'fits (number b 3) 1 ' + Bn), (MC, 'fits (read 3) 1 ' + Bq, 'fits (read 3) 1 ' + Bn), (PM, 'outside 1Z (whole b 3) ' + Bq + 'Z', 'outside 1Z (whole b 3) ' + Bn + 'Z'),
      (SL, 'outside_told b 3 1 ' + Bq + ';', 'near_def ' + Bn + '; outside_told b 3 1 ' + Bn + ';'), (SL, 'fits_def (number b 3) 1 ' + Bq, 'fits_def (number b 3) 1 ' + Bn), (SL, 'fits (number b 3) 1 ' + Bq, 'fits (number b 3) 1 ' + Bn), (SL, 'h <= ' + Bq, 'h <= ' + Bn), (SL, 'same_scale b 3 ' + Bq, 'same_scale b 3 ' + Bn),
      (ME, 'fits_def 1 1 ' + Bq + ' false; Made_spec.series', 'fits_def 1 1 ' + Bn + ' false; Made_spec.series'), (W, 'fits (number b 3) 1 ' + Bq, 'fits (number b 3) 1 ' + Bn), (W, 'outside 1Z (whole b 3) ' + Bq + 'Z', 'outside 1Z (whole b 3) ' + Bn + 'Z'), (MO, 'within(b, 1, 10 ** 12)): return 19', 'within(b, 1, 2 * 10 ** 12)): return 19'))
# 31: Unit before Map
U = lambda p: (p[0], p[1], p[2])
pm31 = ('else if some_outside q (first_name b) (dates q) 1Z (whole b 1) then 18Z\n  else if outside 1Z (whole b 2) 1_000_000_000Z || outside 1Z (whole b 3) 1_000_000_000_000Z then 19Z', 'else if outside 1Z (whole b 2) 1_000_000_000Z || outside 1Z (whole b 3) 1_000_000_000_000Z then 19Z\n  else if some_outside q (first_name b) (dates q) 1Z (whole b 1) then 18Z')
alike('Unit is looked at before Map', *C[21][3], (PM, *pm31), (W, C[21][3][0][1], C[21][3][0][2]), (W, *pm31), (MO, "    if not all(within(c, 1, C) for c in names): return 18\n    if not (within(a, 1, 10 ** 9) and within(b, 1, 10 ** 12)): return 19", "    if not (within(a, 1, 10 ** 9) and within(b, 1, 10 ** 12)): return 19\n    if not all(within(c, 1, C) for c in names): return 18"))
# 32: a wrong class of a later map behind the other reasons of section 2
pm32 = ('else if some_strange q (first_map b) (first_image b - first_map b) 0Z 255Z then 13Z\n  else if not (Bigint.equal why 0Z) then why', 'else if not (Bigint.equal why 0Z) then why\n  else if some_strange q (first_map b) (first_image b - first_map b) 0Z 255Z then 13Z')
alike('a wrong class in a later map comes behind Limits, Value, Least and Scale', *C[20][3], (PM, *pm32), (W, C[20][3][0][1], C[20][3][0][2]), (W, *pm32), (MO, 'return min(why)', "return why[0]"))
# 33: a half goes down in S'
h = lambda a, b: f'nearest (Bigint.sub (Bigint.mul 2Z (Bigint.mul {a})) 1Z) (Bigint.mul 2Z {b})'
alike("a half goes down in S'", (MS, 'nearest (Bigint.mul s (big (number b 2))) (big (number b 3))', h('s (big (number b 2))', '(big (number b 3))')), (MC, 'Pixel_spec.nearest (Bigint.mul t.s up) down', 'Pixel_spec.' + h('t.s up', 'down')),
      (PM, 'rounded other (Bigint.mul (whole b 2) (closed p j 0 Load)) (whole b 3)', 'rounded other (Bigint.sub (Bigint.mul 2Z (Bigint.mul (whole b 2) (closed p j 0 Load))) 1Z) (Bigint.mul 2Z (whole b 3))'),
      (SL, 'rounded (Pixel_spec.Number (in_unit b s)) (Bigint.mul (whole b 2) s) (whole b 3)', 'rounded (Pixel_spec.Number (in_unit b s)) (Bigint.sub (Bigint.mul 2Z (Bigint.mul (whole b 2) s)) 1Z) (Bigint.mul 2Z (whole b 3))'),
      (SL, 'rounded_told (Bigint.mul s (big (number b 2))) (big (number b 3))', 'rounded_told (Bigint.sub (Bigint.mul 2Z (Bigint.mul s (big (number b 2)))) 1Z) (Bigint.mul 2Z (big (number b 3)))'),
      (SL, 'rounded other (Bigint.mul (whole b 2) (closed p j 0 Load)) (whole b 3)', 'rounded other (Bigint.sub (Bigint.mul 2Z (Bigint.mul (whole b 2) (closed p j 0 Load))) 1Z) (Bigint.mul 2Z (whole b 3))'),
      (SL, 'let d = Bigint.mul (whole b 2) t.s in one_rounded d (whole b 3) other;\n        one_rounded d (whole b 3)', 'let d = Bigint.sub (Bigint.mul 2Z (Bigint.mul (whole b 2) t.s)) 1Z in one_rounded d (Bigint.mul 2Z (whole b 3)) other;\n        one_rounded d (Bigint.mul 2Z (whole b 3))'),
      (W, 'nearest (Bigint.mul s (big (number b 2))) (big (number b 3))', h('s (big (number b 2))', '(big (number b 3))')), (W, 'rounded other (Bigint.mul (whole b 2) (closed p j 0 Load)) (whole b 3)', 'rounded other (Bigint.sub (Bigint.mul 2Z (Bigint.mul (whole b 2) (closed p j 0 Load))) 1Z) (Bigint.mul 2Z (whole b 3))'),
      (MO, 'nearest(Q(S * a, b))', 'nearest(Q(2 * S * a - 1, 2 * b))'))
# 34: in question 4 the reasons of question 2 before the numbers that are not there
pm34 = ('if Bigint.equal why 21Z then why\n  else if count b < 10', 'if Bigint.equal why 21Z then why\n  else if not (Bigint.equal why 0Z) then why\n  else if count b < 10')
alike('in question 4 the reasons of question 2 come before 2', *C[23][3], (PM, *pm34), (W, C[23][3][0][1], C[23][3][0][2]), (W, *pm34), (MO, "    if len(q) < 9 or q[0] != 1: return 2\n    codes = rings(r)\n    if isinstance(codes, int): return codes", "    codes = rings(r)\n    if isinstance(codes, int): return codes\n    if len(q) < 9 or q[0] != 1: return 2"))
# 35: the product for S' is cut when it is no int of the machine
big35 = '4_611_686_018_427_387_903Z'
def cut35(x): return f'(let v = {x} in if Bigint.( < ) {big35} v then {big35} else v)'
alike("the product S a' stops at 2^62 - 1", (MS, 'nearest (Bigint.mul s (big (number b 2)))', 'nearest ' + cut35('Bigint.mul s (big (number b 2))')), (MC, 'Pixel_spec.nearest (Bigint.mul t.s up) down', 'Pixel_spec.nearest ' + cut35('Bigint.mul t.s up') + ' down'),
      (PM, 'rounded other (Bigint.mul (whole b 2) (closed p j 0 Load))', 'rounded other ' + cut35('Bigint.mul (whole b 2) (closed p j 0 Load)')), (SL, '(in_unit b s)) (Bigint.mul (whole b 2) s)', '(in_unit b s)) ' + cut35('Bigint.mul (whole b 2) s')), (SL, 'rounded_told (Bigint.mul s (big (number b 2)))', 'rounded_told ' + cut35('Bigint.mul s (big (number b 2))')),
      (SL, 'rounded other (Bigint.mul (whole b 2) (closed p j 0 Load))', 'rounded other ' + cut35('Bigint.mul (whole b 2) (closed p j 0 Load)')), (SL, 'let d = Bigint.mul (whole b 2) t.s in', 'let d = ' + cut35('Bigint.mul (whole b 2) t.s') + ' in'),
      (W, 'nearest (Bigint.mul s (big (number b 2)))', 'nearest ' + cut35('Bigint.mul s (big (number b 2))')), (W, 'rounded other (Bigint.mul (whole b 2) (closed p j 0 Load))', 'rounded other ' + cut35('Bigint.mul (whole b 2) (closed p j 0 Load)')), (MO, 'nearest(Q(S * a, b))', 'nearest(Q(min(S * a, 2 ** 62 - 1), b))'))
# 36: a name above 256 is taken modulo 256, as if it stood in a byte
def byte36(x): return f'(let v = {x} in if 256 < v then v - 256 else v)'
alike('the name of a map above 256 loses 256', (MS, 'number (inner b) (names_start b + t) - 1', byte36('number (inner b) (names_start b + t)') + ' - 1'), (MC, 'let c = read (4 + k) - 1 in', 'let c = ' + byte36('read (4 + k)') + ' - 1 in'), (PM, 'as_int (whole (core b) (first_name b + t)) - 1', byte36('as_int (whole (core b) (first_name b + t))') + ' - 1'),
      (W, 'number (inner b) (names_start b + t) - 1', byte36('number (inner b) (names_start b + t)') + ' - 1'), (W, 'as_int (whole (core b) (first_name b + t)) - 1', byte36('as_int (whole (core b) (first_name b + t))') + ' - 1'), (MO, 'out += each[c - 1][k:k + 5]', 'out += each[(c - 256 if c > 256 else c) - 1][k:k + 5]'))
# 37: rings above 127 are lost in question 4
alike('a code above 127 is a missing class in question 4', (MS, 'Some c -> c | None -> missing) | _ -> missing', 'Some c -> (if 127 < c then missing else c) | None -> missing) | _ -> missing'), (PM, '1 -> as_int (no_value ()) | _ -> k', '1 -> as_int (no_value ()) | _ -> (if 127 < k then as_int (no_value ()) else k)'), (W, 'Some c -> c | None -> missing) | _ -> missing', 'Some c -> (if 127 < c then missing else c) | None -> missing) | _ -> missing'),
      (W, '1 -> as_int (no_value ()) | _ -> k', '1 -> as_int (no_value ()) | _ -> (if 127 < k then as_int (no_value ()) else k)'), (MO, '[M if c is None else c for c in codes]', '[M if c is None or c > 127 else c for c in codes]'))
# 38: a pixel in no ring is open
alike('a pixel in no ring has no class in question 4', (MS, 'Some c -> c | None -> missing) | _ -> missing', 'Some c -> (if c = 0 then missing else c) | None -> missing) | _ -> missing'), (PM, 'with 0 -> 0 | 1 ->', 'with 0 -> as_int (no_value ()) | 1 ->'), (W, 'Some c -> c | None -> missing) | _ -> missing', 'Some c -> (if c = 0 then missing else c) | None -> missing) | _ -> missing'), (W, 'with 0 -> 0 | 1 ->', 'with 0 -> as_int (no_value ()) | 1 ->'),
      ('both_laws.ml', 'let k = Plain_rings.ring_number r i in is_nothing_def f;', 'let k = Plain_rings.ring_number r i in let x = Plain_rings.class_mark r i in let y = Plain_rings.height_mark r i in Plain_rings.class_mark_def r i; Plain_rings.height_mark_def r i; Plain_rings.lesser_def x y; Plain_rings.lesser_def (if k = 0 then 0 else 2) (Plain_rings.lesser x y); is_nothing_def f;'),
      (MO, '[M if c is None else c for c in codes]', '[c or M for c in codes]'))
# 39: a' from 0
alike("a' may be 0", (MS, 'fits (number b 2) 1 1', 'fits (number b 2) 0 1'), (MC, 'fits (read 2) 1 1', 'fits (read 2) 0 1'), (PM, 'outside 1Z (whole b 2) 1', 'outside 0Z (whole b 2) 1'), (SL, 'outside_told b 2 1 1', 'near_def 0; outside_told b 2 0 1'), (SL, 'fits_def (number b 2) 1 1', 'fits_def (number b 2) 0 1'), (SL, 'fits (number b 2) 1 1', 'fits (number b 2) 0 1'),
      (SL, 'same_scale b 2 1_000_000_000;', 'near_def 0; fits_def (number b 2) 0 1_000_000_000 false; outside_told b 2 0 1_000_000_000; big_def (number b 2);'), (ME, 'fits_def 1 1 1_000_000_000 false; fits_def 1 1 1_000_000_000_000 false; Made_spec.series', 'fits_def 1 0 1_000_000_000 false; fits_def 1 1 1_000_000_000_000 false; Made_spec.series'),
      (W, 'fits (number b 2) 1 1', 'fits (number b 2) 0 1'), (W, 'outside 1Z (whole b 2) 1', 'outside 0Z (whole b 2) 1'), (MO, 'within(a, 1, 10 ** 9) and within(b, 1, 10 ** 12)): return 19', 'within(a, 0, 10 ** 9) and within(b, 1, 10 ** 12)): return 19'))
# 40: each image of a series past number 512 has the map of image 512 before it
def far40(x): return f'(if 512 <= t then {x.replace("+ t", "+ (t - 512)")} else {x})'
alike('image 513 and later ones take the name of the image 512 places before', (MS, 'number (inner b) (names_start b + t) - 1', far40('number (inner b) (names_start b + t)') + ' - 1'), (MC, 'm.base.values + t in', 'm.base.values + (if 512 <= t then t - 512 else t) in'), (MC, 'Series_laws.name_told b t; map_of_def b t;', 'Series_laws.name_told b t; map_of_def b t;'), (PM, 'as_int (whole (core b) (first_name b + t)) - 1', far40('as_int (whole (core b) (first_name b + t))') + ' - 1'),
      (SL, 'let k = names_start b + t in fit_at q (names_start b) (images q) 1 (maps b) false t;', 'let t = if 512 <= t then t - 512 else t in let k = names_start b + t in fit_at q (names_start b) (images q) 1 (maps b) false t;'), (W, 'number (inner b) (names_start b + t) - 1', far40('number (inner b) (names_start b + t)') + ' - 1'), (W, 'as_int (whole (core b) (first_name b + t)) - 1', far40('as_int (whole (core b) (first_name b + t))') + ' - 1'),
      (MO, 'for t, c in enumerate(names):', 'for t, c in enumerate(names[t - 512 if t >= 512 else t] for t in range(I)):'))
# ------------------------------------------------------------------ one more, after the 40
I = '(if 256 <= j then 0Z else t.s)'; IP = '(if 256 <= j then 0Z else closed p j 0 Load)'
alike("S' of group 257 and later ones is 0 (one more, after the 40)", (MS, 'Number (in_unit b t.s) :: map_groups', f'Number (in_unit b {I}) :: map_groups'), (MC, 'Pixel_spec.nearest (Bigint.mul t.s up) down', f'Pixel_spec.nearest (Bigint.mul {I} up) down'), (MC, 'in_unit_def b t.s', f'in_unit_def b {I}'),
      (PM, '(Bigint.mul (whole b 2) (closed p j 0 Load))', f'(Bigint.mul (whole b 2) {IP})'), (SL, '(in_unit b t.s)', f'(in_unit b {I})', 3), (SL, 'unit_told b t.s', f'unit_told b {I}', 2), (SL, '(Bigint.mul (whole b 2) (closed p j 0 Load))', f'(Bigint.mul (whole b 2) {IP})'), (SL, 'Bigint.mul (whole b 2) t.s in', f'Bigint.mul (whole b 2) {I} in'),
      (W, 'Number (in_unit b t.Group_spec.s) :: map_groups', 'Number (in_unit b (if 256 <= j then 0Z else t.Group_spec.s)) :: map_groups'), (W, '(Bigint.mul (whole b 2) (closed p j 0 Load))', '(Bigint.mul (whole b 2) (if 256 <= j then 0Z else closed p j 0 Load))'), (MO, 'nearest(Q(S * a, b))]', 'nearest(Q(S * a if g < 256 else 0, b))]'))
