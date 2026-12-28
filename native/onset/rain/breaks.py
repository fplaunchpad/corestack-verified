#!/usr/bin/env python3
"""Deliberate mistakes, each of which has to be rejected: python3 breaks.py [PART OF A NAME OR KIND]

BOTH: the same mistake in the definition and in the code, so that they agree. The code has to pass its proofs, and a file of laws has to fail.
CODE: in the code alone, and a proof has to fail. LAST: in the code alone, where only the last theorem can fail. RUNNER: in run.ml or in the step that makes
arrays, which are not proved, and runner_test.py or examples.py has to fail. AREA: in what the area of a zone is, which Vox accepts and Lean does not, and the
same tests have to fail. BUILD: a change of a copy of the sources that build.sh has to refuse before it proves anything.
Needs a finished build.sh. Only the files that a change can reach are compiled again.
A proof that fails does not show that its law is false: it could be too weak for a law that still holds."""
import os, pathlib, re, shutil, subprocess, sys
from concurrent.futures import ThreadPoolExecutor
here = pathlib.Path(__file__).resolve().parent; native = here.parents[1]; built = native / 'build/onset_rain'; script = (here / 'build.sh').read_text()
names = lambda k: re.search(rf'^{k}="(.*)"', script, re.M)[1].split()
os.environ.setdefault('VOX', str(native.parent / '.tools/vox/_install/bin/ocamlopt')); os.environ['PYTHONDONTWRITEBYTECODE'] = '1'
LAWS = names('laws'); ORDER = [m for k in ('trusted', 'library', 'years', 'hazards', 'outline', 'ground', 'overlaps', 'code', 'laws') for m in names(k)]; PROVED = ORDER[len(names('trusted')):]
R, N, K, O, C, D, L, S, Z, B = 'region_spec', 'region_code', 'region_near', 'onset_spec', 'onset_code', 'deviation_spec', 'older_spec', 'common_spec', 'zone_spec', 'zone_code'
PLAN = 'let (plan @ total) (s : string) : {p : plan | is_plan (View.contents s) p && can_be_had p} =\n'
two = lambda a, b, *files: [(f, a, b) for f in files]
# Reads a zero in front of a number as nothing, which a reader has to allow for this proof.
ZEROS = """let rec (zero_told @ total) (v : {v : Bigint.t | Bigint.( <= ) 0Z v}) (rest : Digits.text) : {u : unit | read (Value (false, 0Z)) (Digits.digits v rest) === read (Value (false, v)) rest} =
  Digits.digits_def v rest; let last = Bigint.modulo v 10Z in let c = 48 + (match Bigint.to_int_opt last with Some d -> d | None -> 0) in
  if Bigint.( < ) v 10Z then read_def (Value (false, 0Z)) (c :: rest) else begin let u = Bigint.div v 10Z in zero_told u (c :: rest); read_def (Value (false, u)) (c :: rest) end
[@@decreases if Bigint.( < ) v 0Z then 0Z else v]
let (front_told @ total) (v : Bigint.t) (rest : Digits.text) : {u : unit | read Fresh (front v (Digits.written v rest)) === read Fresh (Digits.written v rest)} =
  let t = Digits.written v rest in front_def v t; Digits.written_def v rest;
  if Bigint.( < ) 1_000_000_000_000_000_000_000_000_000_000Z v then begin read_def Fresh (48 :: t); zero_told v rest; digits_told false v rest end else ()

"""
BOTH = {
 # Shared: numbers, calendar, rounding, text.
 'every fourth year is a leap year': [(S, '(Int.Refined.rem year 100 <> 0 || Int.Refined.rem year 400 = 0)', 'true')], 'no leap years': [(S, 'if leap year then 366 else 365', '365')],
 'rounded down': [(S, '(n + d - 1) d', 'n d'), ('common', '(n + d - 1) d', 'n d'), (C, 'Rounding.divide Rounding.Down (n + d - 1) d', 'Rounding.divide Rounding.Down n d'), (C, '(n + d - 1) d', 'n d')],
 'the grid has 7,199 columns': [(S, 'col <= 7_200 - across', 'col <= 7_199 - across')], 'the grid has 4,001 rows': [(S, 'row <= 4_000 - down', 'row <= 4_001 - down')],
 'a comma for the blank': [('text_spec', '(32 :: joined', '(44 :: joined'), ('program', '(32 :: rest)', '(44 :: rest)')], 'refused with a capital': [('text_spec', 'Refused why -> 114', 'Refused why -> 82'), ('program', 'in 114 ::', 'in 82 ::')],
 'a zero for no answer': [('text_spec', '[45; 10]', '[48; 10]'), ('program', '[45; 10]', '[48; 10]')], 'no line feed': [('text_spec', '[] -> Digits.written v [10]', '[] -> Digits.written v [32]'), ('program', '[] -> Writing.write v [10]', '[] -> Writing.write v [32]')],
 'question 6 is that of 4': [('program', 'if q = 6 then Older_spec.answer b', 'if q = 5 then Older_spec.answer b'), ('program', 'if q = 6 then ready', 'if q = 5 then ready')],
 'the wrong reason for an unknown question': [('program', 'else [Refused 0]', 'else [Refused 1]'), ('program', 'else ready [Refused 0]', 'else ready [Refused 1]')],
 # Section 2.
 'the later of two equally near cells': [(R, 'when Bigint.( <= ) n.d d', 'when Bigint.( < ) n.d d'), (K, '(a < p || (a = p && b <= q))', '(p < a || (a = p && q <= b))'), (K, 'if r - up.at <= low.at - r', 'if r - up.at < low.at - r'),
   (K, '(x = y && v.at <= p)', '(x = y && p <= v.at)'), (K, 'v.at < k.row_', 'k.row_ <= v.at')],
 'land and sea are changed': [(R, 'if land_at b m r c = 1 then region', 'if land_at b m r c = 0 then region'), (N, 'if not on_land then 0', 'if num_of s (from + c) <> 0 then 0')], 'sea is in India': [(R, 'land_at b m r c = 1 && in_some', 'true && in_some'), (N, 'if on_land && i <> 0', 'if i <> 0')],
 'the centre is the corner of the cell': [(R, 'west = Bigint.mul (-7_200Z) half', 'west = Bigint.mul (-7_201Z) half')], 'the grid ends at 49 degrees': [(R, 'Bigint.mul 2_000Z half', 'Bigint.mul 1_960Z half')],
 'the part begins one row further south': [(R, '(m.j.row + r)', '(m.j.row + r + 1)'), (N, '(m.j.row + r)', '(m.j.row + r + 1)'), (N, '(m.j.row + i)', '(m.j.row + i + 1)')], 'x and y are changed': [(R, 'x = Bigint.mul 40Z (Bigint.of_int (num b i)); y = Bigint.mul 40Z (Bigint.of_int (num b (i + 1)))', 'x = Bigint.mul 40Z (Bigint.of_int (num b (i + 1))); y = Bigint.mul 40Z (Bigint.of_int (num b i))'),
   ('region_read', 'x = Bigint.mul 40Z (Bigint.of_int (num_of s i)); y = Bigint.mul 40Z (Bigint.of_int (num_of s (i + 1)))', 'x = Bigint.mul 40Z (Bigint.of_int (num_of s (i + 1))); y = Bigint.mul 40Z (Bigint.of_int (num_of s i))')],
 'code 8': [(R, 'a.code <= 7', 'a.code <= 8')], 'y up to 91 degrees': [(R, 'p.y <= 3_600Z', 'p.y <= 3_640Z')], 'x to the east only': [(R, '-7_200Z * u <= p.x', '0Z * u <= p.x')],
 'the marks for land may be 2': [(R, 'all_in b 0 1 9', 'all_in b 0 2 9'), ('region_read', 'all_in_of s 0 1 9', 'all_in_of s 0 2 9')],
 'no region is no reason': [(R, 'if not (some_code m 0) then Some 5', 'if not (some_code m 0) then Some 4'), ('region_read', 'else Some 5)', 'else Some 4)'), (N, 'then [Refused 5]', 'then [Refused 4]')],
 # Section 3.
 'five stations': [(O, '6 <= sum', '5 <= sum'), (C, '6 <= Sums.total', '5 <= Sums.total')], 'more than 15 mm': [(O, 'if 15_000 <= num', 'if 15_000 < num'), (C, 'if 15_000 <= num_of', 'if 15_000 < num_of')],
 'from 21 May on': [(O, '{ b; j; y }) 15', '{ b; j; y }) 14'), (C, 'first_of w is 15 (is 14)', 'first_of w is 14 (is 13)'), (C, '15 <= ', '14 <= ')],
 'one wet day is enough': [(O, 'if wet (d - 1) && wet d then d', 'if wet d then d'), (C, 'if before && on then d', 'if on then d')],
 'the box has 9 cells to the north and west': [(O, 'larger 0 (v - 10)', 'larger 0 (v - 9)'), (C, '- 10', '- 9')], 'the box has 11 cells to the south and east': [(O, 'smaller n (v + 11)', 'smaller n (v + 12)'), (C, '+ 11)', '+ 12)'), (C, '+ 11 then', '+ 12 then')],
 'above the limit': [(O, 'k.least * m <= fallen k d', 'k.least * m < fallen k d'), (C, 'h.limit * h.m <= fallen_of', 'h.limit * h.m < fallen_of')], 'an empty box is wet': [(O, '0 < m && k.least', '0 <= m && k.least'), (C, '0 < h.m && h.limit', '0 <= h.m && h.limit')],
 'a gap is one hundredth': [(O, 'if v = -1 then 0 else v', 'if v = -1 then 1 else v'), (C, 'if v = -1 then 0 else v', 'if v = -1 then 1 else v')],
 'the marks 2 and 3 are changed': [(O, '{ day = smaller e 116; mark = 2 }', '{ day = smaller e 116; mark = 3 }'), (C, 'else 116); mark = 2', 'else 116); mark = 3')],
 'without rain on the last day': [(O, 'else { day = e; mark = 3 }', 'else { day = 116; mark = 3 }'), (C, 'else { day = e; mark = 3 }', 'else { day = 116; mark = 3 }')],
 'the way begins at 11 degrees': [(O, 'up (1_599 - 2 * row)', 'up (1_559 - 2 * row)'), (C, 'up_of (1_599 -', 'up_of (1_559 -'), (C, 'up_small (1_599 -', 'up_small (1_559 -')],
 'the later middle lag twice': [(O, '(n + 1) 2) 0 +', '(n + 2) 2) 0 +'), (C, '(n + 1) 2) 0 +', '(n + 2) 2) 0 +')], 'the smaller of way and lag': [(O, 'larger w (up', 'smaller w (up'), (C, 'if w < more then more else w', 'if more < w then more else w'), (C, 'larger_def w more', 'smaller_def w more')],
 'the margin once': [(O, '- 2 * s.margin', '- s.margin'), (C, 'u - 2 * g.margin', 'u - g.margin')], 'the weeks begin with 18': [(O, 'week (d : int) = 19 +', 'week (d : int) = 18 +'), (C, 'Bigint.of_int (19 +', 'Bigint.of_int (18 +')],
 'rain and end are changed in the line': [(O, 'big [o.e; o.found.day;', 'big [o.found.day; o.e;'), (C, 'big_def [o.e; d;', 'big_def [d; o.e;'), (C, '[Bigint.of_int o.e; Bigint.of_int d;', '[Bigint.of_int d; Bigint.of_int o.e;')],
 'the region 0 is refused': [(O, '(m = 0 || g <> 0)', '(m <> 0 || g <> 0)'), (C, '(m = 0 || (m = 1 && g <> 0))', '((m = 0 && g <> 0) || m = 1)')],
 'a speed of 41': [(O, 's.speed <= 40', 's.speed <= 41'), (C, 'd <= 400', 'd <= 410')], 'a margin of 61': [(O, 's.margin <= 60', 's.margin <= 61')], 'a limit of 0': [(O, '(1 <= s.limit', '(0 <= s.limit')],
 'the season may not be the last year': [(O, 'j.season <= 1_980 + j.years', 'j.season < 1_980 + j.years'), (C, 'j.season <= 1_980 + j.years', 'j.season < 1_980 + j.years')], 'the table before the cells': [(O, 'marks_fit b j 0 (cells j)) then Some 3', 'marks_fit b j 0 (cells j)) then Some 4'), (C, 'marks 0 n) then wrong 3', 'marks 0 n) then wrong 4')],
 # Sections 4 and 5.
 'a gap is no rain': [(D, 'if v < 0 || later < 0 then -1 else v + later) else 0\n[@@decreases let n : int = n in if 0 < n then n else 0]\n\n(* The sum of the same', 'if later < 0 then -1 else (if v < 0 then 0 else v) + later) else 0\n[@@decreases let n : int = n in if 0 < n then n else 0]\n\n(* The sum of the same'),
   ('deviation_code', 'let v = num_of s i in if v < 0 || later < 0 then -1 else v + later', 'let v = num_of s i in if later < 0 then -1 else (if v < 0 then 0 else v) + later')],
 'the weights do not count': [(D, 'of_int c.weight * of_int v + t.sum', 'of_int v + t.sum')], 'the third week twice': [(D, 'else if w = 3 then f.w3 else f.w4', 'else f.w3')],
 'the normal is the sum of the years': [(D, 'bottom = of_int years * t.weights', 'bottom = t.weights')], 'a week in the season is that of the year before': [(D, 'w1 = weeks b (i + 28) j.past', 'w1 = weeks b i j.past'), ('deviation_code', 'w1 = weeks_of s (i + 28) j.past', 'w1 = weeks_of s i j.past')],
 'strict is not looked at': [(D, '|| (strict && t.gap)', '')], 'strict is not looked at for ratios': [(D, '|| (strict && m.hole)', '')], 'a normal of 0': [(D, 'if n.top <= 0Z then Missing', 'if n.top < 0Z then Missing')],
 'a half goes down': [(D, '(200Z * q.top + q.bottom) / (2Z', '(200Z * q.top + q.bottom - 1Z) / (2Z')], '-19 is a deficit': [(D, '-19Z * q.bottom <= q.top', '-19Z * q.bottom < q.top')], '-59 is scanty in the older classes': [(D, '-59Z * q.bottom <= q.top', '-59Z * q.bottom < q.top')],
 '-60 is a deficit': [(D, '-60Z * q.bottom < q.top', '-60Z * q.bottom <= q.top')], 'the classes are changed': [(D, '(if -59Z * q.bottom <= q.top then 1Z else 2Z)', '(if -59Z * q.bottom <= q.top then 2Z else 1Z)')], 'class before deviation': [(D, '[hundredths q; class_of older q; r.top', '[class_of older q; hundredths q; r.top')],
 'the season in percent of the normal': [(D, 'top = 100Z * (a.top * n.bottom - n.top * a.bottom)', 'top = 100Z * (a.top * n.bottom)')], '121 past years': [(D, 'j.past <= 120', 'j.past <= 121'), ('deviation_code', 'j.past <= 120', 'j.past <= 121')],
 'the values before the days': [(D, 'j.days = 28) then Some 3', 'j.days = 28) then Some 4'), ('deviation_code', 'j.days = 28) then Some 3', 'j.days = 28) then Some 4')],
 # Section 6.
 'bins of eight days begin late': [(L, 'larger 1 (7 * i)', 'larger 1 (7 * i + 1)'), ('older_code', 'larger_def 1 (7 * i)', 'larger_def 1 (7 * i + 1)')], 'the season always counts': [(L, 'if y = j.years - 1 && j.own = 0 then 0', 'if y = j.years && j.own = 0 then 0'), ('older_code', 'if y = j.years - 1 && j.own = 0 then 0', 'if y = j.years && j.own = 0 then 0')],
 'from bin 17 on': [(L, 'if 18 <= i &&', 'if 17 <= i &&')], 'above the limit in bins': [(L, 'Bigint.( <= ) limit (', 'Bigint.( < ) limit (')], 'the step is rounded down': [(L, 'up (52 * j.percent) 100', 'Int.Refined.div (52 * j.percent) 100')], '52 parts of the line': [(L, 'let h = 51 * j.percent', 'let h = 52 * j.percent')],
 'the line the other way': [(L, 'Bigint.sub (in_order l (k + 2)) low', 'Bigint.sub low (in_order l (k + 2))')], 'six days are looked at': [(L, 'k <= 5 then (if', 'k <= 6 then (if'), (L, 'k <= 5 then 6 - k', 'k <= 6 then 7 - k'), ('older_code', 'k <= 5 then (if', 'k <= 6 then (if'), ('older_code', 'k <= 5 then 6 - k', 'k <= 6 then 7 - k')],
 'as much rain is a rise': [(L, 'if num b (at + (d + k)) < num b', 'if num b (at + (d + k)) <= num b'), ('older_code', 'if num_of s (at + (d + k)) < num_of s', 'if num_of s (at + (d + k)) <= num_of s')], 'the day itself and the day before': [(L, 'if j.on_day = 1 then', 'if j.on_day = 0 then')], 'without a rise the last day before': [(L, 'if k = 0 then 7 * i + 1', 'if k = 0 then 7 * i')],
 'percent 101': [(L, '100 < j.percent', '101 < j.percent'), ('older_code', '100 < j.percent', '101 < j.percent')], 'the percent before the years': [(L, 'j.own = 0) then Some 1', 'j.own = 0) then Some 2'), ('older_code', 'j.own = 0) then Some 1', 'j.own = 0) then Some 2')],
 # Section 6, step 1.
 'the zone is question 62': [('program', 'if q = 61 then Zone_spec', 'if q = 62 then Zone_spec'), ('program', 'if q = 61 then ready', 'if q = 62 then ready')],
 'the picks are changed': [(Z, 'if j.largest = 1 then largest_box b j (shape_of o) 0 0 (Area_spec.zero ()) else first_box b j (shape_of o) 0', 'if j.largest = 0 then largest_box b j (shape_of o) 0 0 (Area_spec.zero ()) else first_box b j (shape_of o) 0'), (B, 'if j.largest = 1', 'if j.largest = 0')],
 'the last among equals': [(Z, 'if Zone_area.more a most then', 'if not (Zone_area.more most a) then'), (B, 'if Zone_area.more a most then', 'if not (Zone_area.more most a) then')],
 'the smallest': [(Z, 'if Zone_area.more a most then', 'if Zone_area.more most a then'), (B, 'if Zone_area.more a most then', 'if Zone_area.more most a then')],
 'the largest is the last that shares more than nothing': [(Z, '(i + 1) (i + 1) a else', '(i + 1) (i + 1) most else'), (B, '(i + 1) (i + 1) a else', '(i + 1) (i + 1) most else')],
 'a border is enough for the first': [(Z, 'if Zone_area.more (area j shape (side b i)) (Area_spec.zero ()) then', 'if not (Zone_area.more (Area_spec.zero ()) (area j shape (side b i))) then'),
   (B, 'if Zone_area.more (area j shape (side_of s i)) (Area_spec.zero ()) then', 'if not (Zone_area.more (Area_spec.zero ()) (area j shape (side_of s i))) then')],
 'the second box is not looked at': [(Z, 'else first_box b j shape (i + 1))', 'else first_box b j shape (i + 2))'), (B, 'else first_of s j shape (i + 1))', 'else first_of s j shape (i + 2))')],
 'the number of the box from 0 on': [(Z, '[Numbers [Bigint.of_int z;', '[Numbers [Bigint.of_int (z - 1);'), (B, '[Numbers [Bigint.of_int z;', '[Numbers [Bigint.of_int (z - 1);')],
 'the percent of the next box': [(Z, '(side b (z - 1)).percent', '(side b z).percent'), (B, '(side_of s (z - 1)).percent', '(side_of s z).percent')],
 'percent before the zone': [(Z, '[Bigint.of_int z; Bigint.of_int (side b (z - 1)).percent]', '[Bigint.of_int (side b (z - 1)).percent; Bigint.of_int z]'), (B, '[Bigint.of_int z; Bigint.of_int (side_of s (z - 1)).percent]', '[Bigint.of_int (side_of s (z - 1)).percent; Bigint.of_int z]')],
 'west and south of a box are changed': [(Z, 'west = num b (6 + 5 * i); south = num b (7 + 5 * i)', 'west = num b (7 + 5 * i); south = num b (6 + 5 * i)'), (B, 'west = num_of s (6 + 5 * i); south = num_of s (7 + 5 * i)', 'west = num_of s (7 + 5 * i); south = num_of s (6 + 5 * i)')],
 'the units of corners and boxes are changed': [(Z, 'unit_ = num b 2; table_unit = num b 3', 'unit_ = num b 3; table_unit = num b 2'), (B, 'unit_ = num_of s 2; table_unit = num_of s 3', 'unit_ = num_of s 3; table_unit = num_of s 2')],
 'the unit of the corners for the boxes': [(Z, '(Bigint.of_int j.unit_) (Bigint.of_int j.table_unit)', '(Bigint.of_int j.unit_) (Bigint.of_int j.unit_)')],
 'x and y of the outline are changed': [(Z, '{ Area_spec.x = p.x; y = p.y }', '{ Area_spec.x = p.y; y = p.x }')], 'the first part only': [(Z, 'part_of p :: shape_of later', '[part_of p]')], 'the holes are lost': [(Z, 'ring_of r :: part_of later', '[ring_of r]')],
 'east and north are changed for the area': [(Z, '(Bigint.of_int l.east) (Bigint.of_int l.north)', '(Bigint.of_int l.north) (Bigint.of_int l.east)')],
 '21 boxes': [(Z, 'j.lines <= 20', 'j.lines <= 21'), (B, 'j.lines <= 20', 'j.lines <= 21')], 'no boxes are no zone': [(Z, 'not (1 <= j.lines &&', 'not (0 <= j.lines &&'), (B, 'not (1 <= j.lines &&', 'not (0 <= j.lines &&')],
 'a box may have no width': [(Z, 'l.west < l.east', 'l.west <= l.east')], 'a box may have no height': [(Z, 'l.south < l.north', 'l.south <= l.north')], 'percent up to 101': [(Z, 'l.percent <= 100', 'l.percent <= 101')], 'percent from 1 on': [(Z, '0 <= l.percent', '1 <= l.percent')],
 'a side beyond 63 bits': [(Z, 'far () < l.west && ', '')], 'the last box is not looked at': [(Z, 'if not (1 <= j.lines && j.lines <= 20 && table_right b j.lines 0)', 'if not (1 <= j.lines && j.lines <= 20 && table_right b (j.lines - 1) 0)'), (B, 'table_ok s j.lines 0', 'table_ok s (j.lines - 1) 0')],
 'no zone is the first box': [(Z, 'if z = 0 then [Refused 3] else', 'if z = 0 then [Numbers [1Z; Bigint.of_int (side b 0).percent]] else'), (B, 'if z = 0 then [Refused 3] else', 'if z = 0 then [Numbers [1Z; Bigint.of_int (side_of s 0).percent]] else')],
 'table before corner': [(Z, 'if not (Region_spec.Range.outline_in (Bigint.of_int j.unit_) o) then [Refused 1]\n    else if not (1 <= j.lines && j.lines <= 20 && table_right b j.lines 0) then [Refused 2]', 'if not (1 <= j.lines && j.lines <= 20 && table_right b j.lines 0) then [Refused 2]\n    else if not (Region_spec.Range.outline_in (Bigint.of_int j.unit_) o) then [Refused 1]'),
   (B, 'if not (Region_spec.Range.outline_in (Bigint.of_int j.unit_) o) then [Refused 1]\n    else if not (1 <= j.lines && j.lines <= 20 && table_ok s j.lines 0) then [Refused 2]', 'if not (1 <= j.lines && j.lines <= 20 && table_ok s j.lines 0) then [Refused 2]\n    else if not (Region_spec.Range.outline_in (Bigint.of_int j.unit_) o) then [Refused 1]')],
 'pick 2 is the first': [(Z, '&& flag j.largest', ''), (B, '&& flag j.largest', '')], 'a unit of 10^17': [(Z, 'u <= 10_000_000_000_000_000', 'u <= 100_000_000_000_000_000')], 'numbers behind the outline of the zone': [(Z, 'if last = count b then Zone', 'if last <= count b then Zone'), (B, 'if last = count_of s then Zone', 'if last <= count_of s then Zone')],
 # Words that both statements share, and what a statement could leave open.
 'a sum leaves out all places from 500 on': [('sums', 'if 0 <= a && a < b then f a + sum f (a + 1) b else 0', 'if 0 <= a && a < b then (if a < 500 then f a else 0) + sum f (a + 1) b else 0'),
   ('sums', 'total f a b value (i - 1) (s + value (i - 1))', 'total f a b value (i - 1) (s + (if i - 1 < 500 then value (i - 1) else 0))'), (C, 'let v = heard_of s (ghost_ k.of_strip) m a i + sum_ in', 'let v = (if i < 500 then heard_of s (ghost_ k.of_strip) m a i else 0) + sum_ in')],
 'bytes from 100,000,000 on are 0': [('map_spec', 'let v : int = code c in v | None', 'let v : int = code c in if i < 100_000_000 then v else 0 | None'), ('numbers', 'then Map_spec.code (View.get s i) else -1', 'then (let v = Map_spec.code (View.get s i) in if i < 100_000_000 then v else 0) else -1')],
 'a number from 1,000,001 to 1,999,999 is never the larger one': [(S, 'let[@def] larger (a : int) (b : int) = if a < b then b else a', 'let[@def] larger (a : int) (b : int) = if a < b && not (1_000_000 < b && b < 2_000_000) then b else a'),
   (O, 'let v = num k.in_file (k.rain_from + c) in if v = -1 then 0 else v', 'larger 0 (num k.in_file (k.rain_from + c))'),
   (C, 'ghost_ (rain_heard_def k c);\n  if num_of s (m + c) = 1 then (let v = num_of s (a + c) in if v = -1 then 0 else v)', 'ghost_ (rain_heard_def k c; larger_def 0 (num k.in_file (k.rain_from + c)));\n  if num_of s (m + c) = 1 then (let v = num_of s (a + c) in if 0 < v && not (1_000_000 < v && v < 2_000_000) then v else 0)')],
 'numbers from 10^30 on have a zero in front, and a law that it does not matter': [('text_spec', 'let[@def] rec joined', 'let[@def] front (v : Bigint.t) (t : Digits.text) : Digits.text = if Bigint.( < ) 1_000_000_000_000_000_000_000_000_000_000Z v then 48 :: t else t\nlet[@def] rec joined'),
   ('text_spec', '[] -> Digits.written v [10] | _ -> Digits.written v (32 :: joined later)', '[] -> front v (Digits.written v [10]) | _ -> front v (Digits.written v (32 :: joined later))'),
   ('program', '[] -> Writing.write v [10] | _ -> let rest = joined_of later in Writing.write v (32 :: rest)', '[] -> let t = Writing.write v [10] in ghost_ (Text_spec.front_def v t); if Bigint.( < ) 1_000_000_000_000_000_000_000_000_000_000Z v then 48 :: t else t | _ -> let rest = joined_of later in let t = Writing.write v (32 :: rest) in ghost_ (Text_spec.front_def v t); if Bigint.( < ) 1_000_000_000_000_000_000_000_000_000_000Z v then 48 :: t else t'),
   ('text_told', 'let[@def] rec listed', ZEROS + 'let[@def] rec listed'), ('text_told', '[] -> number_told v [10]; read_def', '[] -> front_told v [10]; number_told v [10]; read_def'), ('text_told', '| _ -> joined_told later; number_told', '| _ -> front_told v (32 :: joined later); joined_told later; number_told')],
 'seven numbers behind the last year are not seen': [(L, 'else if n = 0 then i else -1', 'else if n = 0 then (if i = count b - 7 then count b else i) else -1'), ('older_code', 'else if n = 0 then i else -1', 'else if n = 0 then (if i = count_of s - 7 then count_of s else i) else -1')],
 'three numbers behind the mainland are not seen': [(R, 'if last = count b then Map', 'if last = count b || last = count b - 3 then Map'), ('region_read', 'if last = count_of s then Map', 'if last = count_of s || last = count_of s - 3 then Map')],
 'the south side of a box is not below the equator, in both statements': [(Z, '(Bigint.of_int l.west) (Bigint.of_int l.south)', '(Bigint.of_int l.west) (Bigint.of_int (larger 0 l.south))'), ('zone_told', '(big b (5 * k + 1)) (big b (5 * k + 2))', '(big b (5 * k + 1)) (Bigint.of_int (larger 0 (num b (5 * k + 2))))'),
   ('zone_told', '(Bigint.of_int l.west) (Bigint.of_int l.south)', '(Bigint.of_int l.west) (Bigint.of_int (larger 0 l.south))')],
}
CODE = {
 'the first area wins': [('region_own', 'let[@def] rec hits (r : int) (e : ready list) (before : hit list) : hit list =\n', 'let[@def] rec hits (r : int) (e : ready list) (before : hit list) : hit list = let before = [] in\n')],
 'a byte too few is read': [('numbers', 'let top = byte_of s (k + 7) in', 'let top = byte_of s (k + 6) in')], 'a wrong sign': [('numbers', '(top - 256) + low\n    end\n  end\n', '(top - 255) + low\n    end\n  end\n')],
 'digits in groups of 17': [('writing', 'digits q (pad 18 r rest)', 'digits q (pad 17 r rest)')], 'zeros in front': [('writing', 'if Bigint.( < ) v big then', 'if Bigint.( < ) v 1Z then')], 'no minus': [('writing', 'in 45 :: l end', 'in l end')],
 'all_in without the last number': [('common', 'all_in_of s least most (i + 1) stop', 'all_in_of s least most (i + 1) (stop - 1)')], 'a sum without its first': [('sums', 'if i = a then s', 'if i <= a + 1 then s')],
 'no room for the last column': [(C, 'columns = j.across + 1', 'columns = j.across')], 'no pictures of the season': [(C, 'pictures = 117 * (j.season - 1_981) + 117', 'pictures = 117 * (j.season - 1_981)')],
 'the box of the wrong rows': [(C, 'let v = Iarray.Refined.get days t in', 'let v = Iarray.Refined.get days (117 * h.hy) in')], 'the sides of the box are changed': [(C, 'x h.cols.lo h.cols.hi r)', 'x h.rows.lo h.rows.hi r)')],
 'no limit of the days': [(C, 'if d = 117 then 117 else', 'if d = 118 then 117 else')], 'the search begins one day later': [(C, 'first_of w is e (is (e - 1))', 'first_of w is e (is e)')], 'the lags with the season': [(C, 'lags_of z (117 * n + 117) days k h w 0 n dates', 'lags_of z (117 * n + 117) days k h w 0 (n + 1) dates')],
 'the median of one less': [(C, 'at_most_of later v (if x <= v then', 'at_most_of later v (if x < v then')], 'the Kerala days are not looked at': [(C, 'if not (dates_ok (ghost_ b) j 0 j.years l) then wrong 7', 'if false then wrong 7')], 'the table is not looked at': [(C, 'j.lines = 7 && table_ok s 1', 'j.lines = 7')],
 'rows and columns are changed': [(C, 'let p = r * j.across + c in', 'let p = c * j.across + r in')], 'the week of the end': [(C, 'Int.Refined.div d 7); Bigint', 'Int.Refined.div o.e 7); Bigint')],
 'a column without the south': [(K, 'if up.at = -1 then low else if low.at = down then up else if r - up.at <= low.at - r then up else low', 'if up.at = -1 then low else up')], 'the south before the north': [(K, 'if r - up.at <= low.at - r', 'if r - up.at < low.at - r')], 'the row does not count at a tie': [(K, ' || (d = k.dist && v.at < k.row_)', '')],
 'a wrong square': [(K, '(c - b) * (c - b) in', '(c - b) in')], 'an area that is looked at cell by cell is left out': [('region_own', 'Slow -> hits r later (Look (a.kind, a.place) :: before)', 'Slow -> hits r later before')], 'more behind the last outline': [('region_read', 'if last = count_of s then', 'if last <= count_of s then')],
 'a number of corners below 0': [('region_read', 'm < 0 || size < m', 'size < m')], 'ends of a deviation file': [('deviation_code', 'Bigint.equal (Bigint.of_int n) (Size.wanted j)', 'Bigint.( <= ) (Size.wanted j) (Bigint.of_int n)')], 'the weight of the next cell': [('deviation_code', 'weight = num_of s w', 'weight = num_of s (w + 1)')],
 'the last year does not count': [('deviation_code', 'cells_of s j (w + 1) (i + 28 * (j.past + 1))', 'cells_of s j (w + 1) (i + 28 * j.past)')], 'one bin too few': [('older_code', 'if 0 <= i && i < 52 then bin_sum_of', 'if 0 <= i && i < 51 then bin_sum_of')], 'the lengths are not looked at': [('older_code', 'j.lists = j.years && lengths_ok s 8 0 j.years', 'j.lists = j.years')],
 'question 2 is not known': [('program', 'if q = 2 then ready (Region_code.lines s)', 'if q = 2 then ready [Refused 0]')],
 'a box is left out': [(B, 'else largest_of s j shape (i + 1) best most', 'else largest_of s j shape (i + 2) best most')], 'the largest does not take the share along': [(B, 'largest_of s j shape (i + 1) (i + 1) a', 'largest_of s j shape (i + 1) (i + 1) most')], 'the table of boxes is not looked at': [(B, ' && table_ok s j.lines 0', '')],
 'the area of the box alone': [(B, 'let a = area j shape (side_of s i)', 'let a = area j [] (side_of s i)')], 'the percent of the first box': [(B, '(side_of s (z - 1)).percent', '(side_of s 0).percent')],
}
LAST = {
 'the plan raises for one size': [('program', PLAN, 'let plan (s : string) :' + PLAN.split('(s : string) :')[1] + '  if View.length s = 512 then raise Not_found else\n')], 'the plan does not end for one size': [('program', PLAN, 'let rec plan (s : string) :' + PLAN.split('(s : string) :')[1] + '  if View.length s = 512 then plan s else\n')],
}
AREA = {
 'the holes are lost when there are three or more': [('zone_area', '| r :: later -> larger_ring k r :: larger_part k later', '| r :: later -> (match later with _ :: _ :: _ :: _ -> [larger_ring k r] | _ -> larger_ring k r :: larger_part k later)')],
 'crossings within one part are not looked for': [('area_spec', '    if turn = 0Z then rest\n', '    if turn = 0Z || e.part = f.part then rest\n')], 'the parts behind one that is far away are lost': [('area_spec', 'if apart b (part_box p Nothing) then near b later else', 'if apart b (part_box p Nothing) then [] else')],
 'only the first four corners of a ring count': [('zone_area', 'let[@def] rec larger_part', 'let[@def] cut (r : Area_spec.corner list) : Area_spec.corner list = match r with a :: b :: c :: d :: _ -> [a; b; c; d] | _ -> r\nlet[@def] rec larger_part'), ('zone_area', 'larger_ring k r :: larger_part', 'larger_ring k (cut r) :: larger_part')],
 'south of the equator the strips begin one too late': [('area_spec', '  let j = south / u in', '  let j = if south < 0Z then 0Z - ((0Z - south) / u) else south / u in'), ('fraction_told', 'let j = south / u in strips_good', 'let j = if south < 0Z then 0Z - ((0Z - south) / u) else south / u in strips_good')],
 'parts behind the first twenty do not count': [('area_spec', 'match parts with [] -> rest | p :: later -> part_edges part p (edges (part + step) step later rest)', 'match parts with [] -> rest | p :: later -> if 19Z < part then rest else part_edges part p (edges (part + step) step later rest)')],
 'the box is higher by one unit': [('zone_area', 'y = north }; { Area_spec.x = west; y = north }', 'y = north + 1Z }; { Area_spec.x = west; y = north + 1Z }')],
}
RUNNER = {
 'arrays of more than 1,000 places are not made': [('fill', 'fun n v -> (Iarray.init', 'fun n v -> if 1_000 < n then failwith "too many" else (Iarray.init')],
 'the output is opened when the input is read': [('run', '      let p = Program.plan s in\n', '      let ch = open_out_bin out in\n      let p = Program.plan s in\n'), ('run', '      let ch = open_out_bin out in\n      List.iter', '      List.iter')],
 'only the first 64 MiB are read': [('run', 'In_channel.with_open_bin file In_channel.input_all in', '(let s = In_channel.with_open_bin file In_channel.input_all in String.sub s 0 (min (String.length s) 67_108_864)) in')],
 'only the first 16,000,000 bytes are read': [('run', 'In_channel.with_open_bin file In_channel.input_all in', '(let s = In_channel.with_open_bin file In_channel.input_all in String.sub s 0 (min (String.length s) 16_000_000)) in')],
 'a line has at most 5,000 characters': [('run', '(Program.text_of line)', '(List.filteri (fun i _ -> i < 5_000) (Program.text_of line))')], 'the arrays are not made for 12 columns': [('program', '  rooms_of (ghost_ p)', '  if w.Onset_code.columns = 13 then raise Not_found else\n  rooms_of (ghost_ p)')],
 'the error channel is needed': [('run', 'try prerr_endline message with _ -> close_out_noerr stderr', 'prerr_endline message')], 'the error channel stays open': [('run', 'close_out_noerr stderr', '()')],
 'refused ends with 0': [('run', 'exit 2 | _ -> ()', '() | _ -> ()')], 'the output is not closed': [('run', '      close_out ch;\n', '')], 'the first line only': [('run', ') l;\n', ') [List.hd l];\n')], 'an error ends with 2': [('run', '(Printexc.to_string why); exit 3', '(Printexc.to_string why); exit 2')],
 'a full stack is not caught': [('run', 'Sys.with_async_exns (fun () -> match', '(fun f -> f ()) (fun () -> match')], 'the output is opened first': [('run', '      let s = In_channel', '      let _ = open_out_bin out in let s = In_channel')], 'text instead of bytes': [('run', 'Char.chr c)', "if c = 10 then ' ' else Char.chr c)")],
}
BUILD = {'the last theorems are taken off the list': ('onset/rain/build.sh', 'zone_faults_told program_told unique_told"', 'zone_faults_told unique_told"', 'program_told is not compiled'),
 'and the file is taken away too': ('onset/rain/build.sh', 'zone_told zone_faults_told program_told unique_told"', 'zone_told program_told unique_told"', 'zone_faults_told is not compiled'), 'a theorem need not be total': ('onset/rain/program_told.ml', 'let (plan_told @ total)', 'let plan_told', 'program_told.ml has no theorem plan_told'),
 'a theorem is gone': ('onset/rain/zone_told.ml', 'let (zone_told @ total)', 'let (zone_said @ total)', 'zone_told.ml has no theorem zone_told'), 'the step that makes arrays is another one': ('onset/rain/program.ml', '  rooms_of (ghost_ p)', '  if w.Onset_code.columns = 100 then raise Not_found else\n  rooms_of (ghost_ p)', 'program.ml: space is another one'),
 'a theorem stands in a comment': ('onset/rain/program_told.ml', 'let (plan_told @ total) (s : string) : {p : Program.plan | Program.is_plan (View.contents s) p && Program.can_be_had p} = Program.plan s', '(*\nlet (plan_told @ total) (s : string) : {p : Program.plan | Program.is_plan (View.contents s) p && Program.can_be_had p} = Program.plan s *)', 'program_told.ml has no theorem plan_told'),
 'a theorem says nothing': ('onset/rain/program_told.ml', 'let (characters_told @ total) (l : line) : {u : unit | Text_told.is_text l (Text_spec.text l)} = Text_told.text_told l', 'let (characters_told @ total) (l : line) : {u : unit | true} = ()', 'program_told.characters_told is not what last_theorems.txt says'),
 'a theorem says it of bytes before 100,000,000 alone': ('onset/rain/numbers_told.ml', 'Map_spec.byte b i = Map_spec.code (Iarray.Refined.get b i) && 0 <=', '0 <=', 'numbers_told.byte_in is not what last_theorems.txt says'),
 'a definition of the second statement says nothing': ('onset/rain/region_told.ml', '&& after_mainland b (after_areas b (9 + num b 5) tehsils) country = count b', '', 'region_told is not what last_theorems.txt says'), 'the end of the lists has no theorem': ('onset/rain/older_faults_told.ml', 'let rec (chain_back @ total)', 'let rec (chain_ @ total)', 'older_faults_told.ml has no theorem chain_back'),
 'another call of the compiler': ('areas/voxc', '-extension refinement_types', '-smt-assume-verified -extension refinement_types', 'native/areas/voxc is another one'), 'another way to make arrays': ('library/fill.ml', 'fun n v -> (Iarray.init', 'fun n v -> if 1_000 < n then failwith "too many" else (Iarray.init', 'native/library/fill.ml is another one'),
 'a file is gone, and its compiled form is there': ('old', '', '', 'Unbound module Place'), 'another compiler': ('VOX', '', '', 'this is not the known compiler'), 'another solver': ('z3', '', '', 'this is not the known solver'), 'a step on trust in rain': 'onset/rain/place.ml', 'a step on trust in the outlines': 'outline/outline_kernel.ml', 'a step on trust in the shared area': 'overlaps/area_spec.ml', 'a step on trust in the library': 'library/rounding.ml', 'a step on trust in the array library': 'arrays', 'a search that fails': 'trusted.py'}
UNTRUE = 'external untrue : unit -> {u : unit | false} @@ total = "%identity" [@@warning "-228"]\n'

TEXT = {m: (built / f'{m}.ml').read_text() for m in [*PROVED, 'run']}
# The files whose names stand in the text of a file, comments included, so rather too many than too few.
NEEDS = {m: {n for n in PROVED if n != m and re.search(rf'\b{n.capitalize()}\b', TEXT[m])} for m in TEXT}


def needing(changed):
    """The changed files and all that use them, also through others, in the order of build.sh."""
    found = set(changed)
    while more := {m for m in TEXT if NEEDS[m] & found} - found: found |= more
    return [m for m in PROVED if m in found]


def changed(name, changes):
    texts = {}
    if not changes: raise SystemExit(f'{name}: no change')
    for file, old, new in changes:
        s = texts.get(file, TEXT[file])
        if old not in s or old == new: raise SystemExit(f'{name}: {file}.ml has no "{old}"')
        texts[file] = s.replace(old, new)
    return texts


def folder_of(name, texts):
    folder = built / 'breaks' / re.sub(r'\W', '_', name); shutil.rmtree(folder, ignore_errors=True); folder.mkdir(parents=True)
    for f in built.iterdir():
        if f.is_file() and f.suffix in ('.ml', '.mli', '.cmi', '.cmx', '.o'): shutil.copy(f, folder)
    again = needing(texts)
    for m in again:
        for end in ('cmi', 'cmx', 'o'): (folder / f'{m}.{end}').unlink()    # so that nothing old can be used
    for m, s in texts.items(): (folder / f'{m}.ml').write_text(s)
    return folder, again


def vox(kind, name, changes):
    folder, again = folder_of(name, changed(name, changes)); at, said = None, ''
    for m in again:
        r = subprocess.run([native / 'areas/voxc', '-O3', '-c', f'{m}.ml'], cwd=folder, capture_output=True, text=True)
        if r.returncode: at, said = m, r.stderr; break
    shutil.rmtree(folder)
    refused = any(w in said for w in ('Refinement could not be proved', 'Refinement solver', *(['decreases', 'expected to be total'] if kind in ('CODE', 'LAST') else [])))
    good = bool(at) and refused and ((at == 'program_told') if kind == 'LAST' else (at in LAWS) == (kind == 'BOTH')); where = re.findall(r'File "(\S+)", lines? (\d+)', said[:said.find('Error:')])
    return good, f'{kind} {name}: ' + ('NOT REJECTED' if not at else ('Vox, ' if good else 'NOT AS IT SHOULD: ') + (f'{where[-1][0]} line {where[-1][1]}' if where else said[:300]) + ('' if good else said[said.find('Error:'):][:200]))


def runner(kind, name, changes):
    folder, again = folder_of(name, changed(name, changes)); objects = [m + '.cmx' for m in ORDER if m not in LAWS]
    for m in again:
        r = subprocess.run([native / 'areas/voxc', '-O3', '-c', f'{m}.ml'], cwd=folder, capture_output=True, text=True)
        if r.returncode: shutil.rmtree(folder); return False, f'{kind} {name}: Vox rejects {m}.ml, and not a test {r.stderr[:300]}'
    r = subprocess.run([native / 'areas/voxc', '-O3', *objects, 'run.ml', '-o', 'onset'], cwd=folder, capture_output=True, text=True)
    if r.returncode: shutil.rmtree(folder); return False, f'{kind} {name}: NOT BUILT {r.stderr[:300]}'
    seen = ''
    for test in ('examples', 'runner_test') if kind == 'AREA' or 'columns' in name or 'bytes' in name or 'characters' in name else ('runner_test', 'examples'):
        r = subprocess.run([sys.executable, here / f'{test}.py', folder / 'onset'], capture_output=True, text=True)
        if r.returncode: said = [l for l in (r.stdout + r.stderr).split('\n') if l.strip()]; seen = f'{test}.py, ' + next((l for l in said if l.startswith('WRONG')), said[-1])[:110]; break
    shutil.rmtree(folder); return bool(seen), f'{kind} {name}: ' + (seen or 'NOT SEEN')


def build(kind, name, what):
    """build.sh on a copy of all the sources that it reads."""
    top = built / 'breaks' / re.sub(r'\W', '_', name); copy = top / 'native'; shutil.rmtree(top, ignore_errors=True); copy.mkdir(parents=True); env = dict(os.environ, ONLY='proof', OUT=str(top / 'out')); env.pop('OTHER_TOOLS', None)
    for d in ('onset/rain', 'library', 'land_cover_years', 'hazards', 'outline', 'ground', 'overlaps', 'areas'): shutil.copytree(native / d, copy / d, ignore=shutil.ignore_patterns('__pycache__'))
    shutil.copy(native / 'trusted.py', copy); arrays = '.tools/vox/verification/library'; shutil.copytree(native.parent / arrays, top / arrays)
    if what == 'trusted.py': (copy / what).write_text('raise SystemExit(1)\n'); want = 'trusted.py did not finish'
    elif what == 'arrays': f = top / arrays / 'vox_iarray.ml'; f.write_text(f.read_text() + '\n' + UNTRUE); want = 'the array library of Vox has changed'
    elif isinstance(what, str): f = copy / what; f.write_text(f.read_text() + '\n' + UNTRUE); want = f'native/{what}:'
    else:
        file, old, new, want = what
        if file == 'old':
            (top / 'out').mkdir(); (copy / 'onset/rain/place.ml').unlink(); f = copy / 'onset/rain/build.sh'; s = f.read_text(); f.write_text(s.replace(' arrays place ', ' arrays '))
            for end in ('cmi', 'cmx', 'o'): shutil.copy(built / f'place.{end}', top / 'out')
        elif file in ('VOX', 'z3'):
            f = top / 'tool' / file; f.parent.mkdir(); f.write_text(f'#!/bin/bash\nexec "{shutil.which(os.environ["VOX"] if file == "VOX" else file)}" "$@"\n'); f.chmod(0o755)
            env |= {'VOX': str(f)} if file == 'VOX' else {'PATH': f'{f.parent}:{env["PATH"]}'}
        else:
            f = copy / file; s = f.read_text(); f.write_text(s.replace(old, new))
            if s.count(old) != 1: raise SystemExit(f'{name}: {file} has the text to change {s.count(old)} times')
            if 'taken away' in name: (copy / 'onset/rain/zone_faults_told.ml').unlink()
    r = subprocess.run([copy / 'onset/rain/build.sh'], capture_output=True, text=True, env=env); shutil.rmtree(top)
    said = r.stdout.strip().split('\n')[-1]; loud = r.stderr.strip(); good = r.returncode != 0 and (want in said or want in (loud if what[0] == 'old' else loud.split('\n')[-1]))
    return good, f'{kind} {name}: ' + (f'build.sh, {want[:100]}' if good else 'NOT REFUSED ' + said[:200] + r.stderr[-200:])


if __name__ == '__main__':
    for m in TEXT:
        if (here / f'{m}.ml').exists() and (here / f'{m}.ml').read_text() != TEXT[m]: sys.exit(f'{m}.ml is not the one that was built: run build.sh first')
    part = sys.argv[1] if len(sys.argv) > 1 else ''
    work = [(f, k, n, c) for f, k, t in ((vox, 'BOTH', BOTH), (vox, 'CODE', CODE), (vox, 'LAST', LAST), (runner, 'AREA', AREA), (runner, 'RUNNER', RUNNER), (build, 'BUILD', BUILD)) for n, c in t.items() if part in n or part == k]
    for f, k, n, c in work: f is build or changed(n, c)    # every text to change is there: seen before the first long run
    done = []
    with ThreadPoolExecutor(2) as pool:
        for good, line in pool.map(lambda w: w[0](*w[1:]), work): done.append(good); print(line, flush=True)
    print(f'{len(done)} mistakes, {sum(done)} rejected as they should be: ' + ', '.join(f'{sum(w[1] == k for w in work)} {k}' for k in ('BOTH', 'CODE', 'LAST', 'AREA', 'RUNNER', 'BUILD'))); sys.exit(not all(done))
