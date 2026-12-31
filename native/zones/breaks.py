"""Deliberate mistakes, each of which has to be rejected: python3 -I breaks.py [NAME-PART] [lean].

BOTH: the same mistake in the definition and in the code, so that they agree. Here the definition is run or is followed by the
proofs, and it has to be a law (one of LAWS) that fails. What is definition and code in one, such as the reading and the lines, is
here too. CODE: in the code alone. TEXT: a real_spec.ml that Vox and lean/translate.py would read differently, which the translator
has to refuse. RUNNER: in run.ml, and runner_test.py has to fail; this needs a finished build.sh. LEAN: in real_spec.ml, which is
definition and code in one, and the proofs in Lean have to fail; these need `lean`, and the unpacked Mathlib of "lean/check.py keep".
SAID runs with these: statements that mean something else for Lean than for a reader, or that say less, with proofs that fit. Lean finds nothing wrong there,
and lean/check.py has to refuse them because Lean reads something else than lean/Said.txt.
A proof that fails does not show that its law is false: the proof could be too weak for a law that still holds."""
import os, pathlib, re, shutil, subprocess, sys
from concurrent.futures import ThreadPoolExecutor
STUCK = '  let rec stuck (u : unit) : unit = stuck u in\n'
here = pathlib.Path(__file__).resolve().parent; built = here.parent/'build/zones_proof'
LAWS = 'body_laws map_laws figure_laws zone_laws algebra outline_laws refusal_laws window_laws decimal_laws print_laws reading_laws laws'.split()
corner = '(match j with Corner -> true | Side -> false)'
BOTH = {
 'code 4 is no water': [('maps_spec', 'c = 2 || c = 3 || c = 4', 'c = 2 || c = 3'), ('bodies', '(2 <= c && c <= 4)', '(2 <= c && c <= 3)')],
 'code 13 is missing': [('maps_spec', '1 <= c && c <= 13', '1 <= c && c <= 12'), ('bodies', '(1 <= c && c <= 13)', '(1 <= c && c <= 12)')],
 'pixels outside count': [('maps_spec', 'byte g.inside i <> 0 && ', ''), ('bodies', '  get g.inside i <> 0 && ', '  ')],
 'but_last drops the only map': [('maps_spec', 'But_last, _ :: _ :: _ ->', 'But_last, _ :: _ ->')],
 'strict is ignore': [('maps_spec', 'Strict -> known_always (used g) i', 'Strict -> true'), ('bodies', 'Strict -> always codes i', 'Strict -> true')],
 '4 neighbours are 8': [('walk_spec', '(down = 0 && right <> 0) || (down <> 0 && right = 0)', 'down <> 0 || right <> 0'), ('forest', corner, 'true'), ('trees', corner, 'true')],
 'a body needs more than least': [('maps_spec', 'Bigint.( <= ) g.least (total', 'Bigint.( < ) g.least (total'), ('bodies', 'Bigint.( <= ) g.least (Bigint.of_int', 'Bigint.( < ) g.least (Bigint.of_int')],
 'the corner of a pixel is its centre': [('maps_spec', '(Bigint.( + ) (Bigint.( * ) 2Z c) 1Z)', '(Bigint.( + ) (Bigint.( * ) 2Z c) 0Z)'), ('bodies', '(2Z * g.x0 + g.dx)', '(2Z * g.x0)')],
 'rows go north': [('maps_spec', '| North -> Bigint.( - )', '| North -> Bigint.( + )'), ('bodies', '(2Z * g.y0 - g.dy)', '(2Z * g.y0 + g.dy)'),
                   ('bodies', '- 2Z * g.dy * ', '+ 2Z * g.dy * ')],
 'the width leaves out a pixel': [('maps_spec', '(of_int high - of_int low + 1Z)', '(of_int high - of_int low)')],
 'a body up to 10^16': [('maps_spec', '= 1_000_000_000_000_000Z', '= 10_000_000_000_000_000Z')],
 'a grid up to 90 degrees': [('maps_spec', 'g.y0 <= 60Z', 'g.y0 <= 90Z')],
 'a pixel without area': [('maps_spec', '1 <= at a (n - 1)', '0 <= at a (n - 1)'), ('bodies', 'if 1 <= v &&', 'if 0 <= v &&'), ('bodies', '1 <= at a r', '0 <= at a r')],
 'half of the centre is lost': [('outline_spec', '(3Z * s.a * u)', '(6Z * s.a * u)')],
 'one corner twice in a side': [('outline_spec', 'mx = (p.x + q.x) * t', 'mx = (p.x + p.x) * t')],
 'a ring the other way round': [('outline_spec', 'my = ~-(s.my)', 'my = s.my')],
 'a ring without area counts': [('outline_spec', 'else if s.a = 0Z then none () else s', 'else s')],
 'holes are added': [('outline_spec', 'plus (negated (of_ring r)) (holes rest)', 'plus (of_ring r) (holes rest)')],
 'two corners are enough': [('outline_spec', '3Z <= corners r', '2Z <= corners r')],
 'a repeated corner counts': [('outline_spec', 'if same q first then 0Z else 1Z', '1Z')],
 'a corner up to 90 degrees': [('outline_spec', 'p.y <= 60Z * u', 'p.y <= 90Z * u')],
 'three degrees across': [('outline_spec', 'h.y - l.y <= 2Z * u', 'h.y - l.y <= 3Z * u')],
 'twice the area': [('outline_spec', '(200Z * u * u)', '(100Z * u * u)')],
 'an outline of no area': [('outline_spec', 'if s.a <= 0Z then', 'if s.a < 0Z then')],
 'a stored area of 0': [('outline_spec', 'when 0Z < v', 'when 0Z <= v')],
 'shape takes the stored area': [('outline_spec', 'with Stored, Area v when', 'with _, Area v when')],
 'an area up to 10^16': [('outline_spec', 'a <= 1_000_000_000_000_000Z', 'a <= 10_000_000_000_000_000Z')],
 'a year from June': [('window_spec', 'if 7Z <= d.month', 'if 6Z <= d.month')],
 '1900 is a leap year': [('window_spec', '(not (modulo y 100Z = 0Z) || modulo y 400Z = 0Z)', 'true')],
 'whole keeps the last year': [('window_spec', 'else year_of b - 1Z', 'else year_of b')],
 'a day after itself': [('window_spec', 'a.day < b.day', 'a.day <= b.day')],
 'June has 31 days': [('window_spec', 'm = 4Z || m = 6Z', 'm = 4Z')],
 'the circle is not in the zone': [('zone_spec', 'right * right + up * up <= far * far', 'right * right + up * up < far * far')],
 'the scales change places': [('zone_spec', '* s.east in', '* s.north in'), ('zone_spec', '(1_000_000_000Z * py - y * u) * s.north', '(1_000_000_000Z * py - y * u) * s.east')],
 'the digits after the point': [('decimal', 'power = e - all.count', 'power = e + all.count')],
 'ten times the stored area': [('decimal', '(d.power + 8Z)', '(d.power + 9Z)')],
 '41 characters': [('decimal', 'if 40Z < letters l', 'if 41Z < letters l')],
 # Bodies and maps.
 'no numbers without a body': [('program', '&& o.numbers === (match o.answer with Maps (Bodies_spec.Found b, _) ->', '&& o.numbers === (match o.answer with Maps (Bodies_spec.Found b, _ :: _) ->'),
                               ('program', 'numbers = (match answer with Maps (Bodies_spec.Found b, _) ->', 'numbers = (match answer with Maps (Bodies_spec.Found b, _ :: _) ->')],
 'dx and dy change places': [('program_spec', 'dx = h.dx; dy = h.dy; rows', 'dx = h.dy; dy = h.dx; rows')],
 'rows and columns change places': [('program_spec', 'rows = h.rows; cols = h.cols', 'rows = h.cols; cols = h.rows')],
 'least before the area of a pixel': [('maps_spec', 'else if not (areas_right g.areas g.rows) then Some Bad_pixel_area else if not (Reach.least_right g) then Some Bad_least else None',
                                       'else if not (Reach.least_right g) then Some Bad_least else if not (areas_right g.areas g.rows) then Some Bad_pixel_area else None'),
                                      ('bodies', 'else if not (areas_ok g.areas g.rows g.rows) then Some Bad_pixel_area else if not (Reach.least_right g) then Some Bad_least else None', 'else if not (Reach.least_right g) then Some Bad_least else if not (areas_ok g.areas g.rows g.rows) then Some Bad_pixel_area else None')],
 # Outlines.
 'the scales of an outline at a rounded latitude': [('outline_spec', 'Zone_spec.scales_right s.centre.cy s.scales', 'Zone_spec.scales_right (s.centre.cy / 100Z * 100Z) s.scales'), ('outline', 'Zone.scales centre.cy', 'Zone.scales (centre.cy / 100Z * 100Z)')],
 'only the last hole is taken away': [('outline_spec', 'r :: rest -> plus (negated (of_ring r)) (holes rest)', 'r :: rest -> let h = holes rest in if h.a < 0Z then h else plus (negated (of_ring r)) h')],
 'only the first hole is taken away': [('outline_spec', 'r :: rest -> plus (negated (of_ring r)) (holes rest)', 'r :: _ -> plus (negated (of_ring r)) (none ())')],
 'no area before too wide': [('outline_spec', 'else if not (narrow u (all_box Nothing l)) then Some Too_wide\n  else let s = of_outline l in if s.a <= 0Z then Some No_area else',
                              'else let s = of_outline l in if s.a <= 0Z then Some No_area else if not (narrow u (all_box Nothing l)) then Some Too_wide else')],
 'too wide before out of range': [('outline_spec', 'else if not (all_in u l) then Some Corner_out_of_range else if not (narrow u (all_box Nothing l)) then Some Too_wide', 'else if not (narrow u (all_box Nothing l)) then Some Too_wide else if not (all_in u l) then Some Corner_out_of_range')],
 # The zone.
 'a square zone': [('zone_spec', '0Z <= r && right * right + up * up <= far * far', '0Z <= r && right * right <= far * far && up * up <= far * far')],
 'a zone with cut corners': [('zone_spec', '0Z <= r && right * right + up * up <= far * far', '0Z <= r && (if right < 0Z then ~-right else right) + (if up < 0Z then ~-up else up) <= far')],
 'the scales of a circle at a rounded latitude': [('program_spec', 'Zone_spec.scales_right c.cy s', 'Zone_spec.scales_right (Bigint.( * ) (Bigint.( / ) c.cy 100Z) 100Z) s'), ('program', 'Zone.scales c.cy', 'Zone.scales (Bigint.( * ) (Bigint.( / ) c.cy 100Z) 100Z)')],
 'beyond with the radius that is not rounded': [('zone_spec', '(Real_spec.is_beyond z.radius a)', '(Real_spec.is_beyond (Real_spec.radius_none a) a)'), ('zone', 'beyond = Real_spec.is_beyond r a;', 'beyond = Real_spec.is_beyond (Real_spec.radius_none a) a;')],
 'the area with the radius that is not rounded': [('zone_spec', 'z.zone_area = Real_spec.zone_area z.radius', 'z.zone_area = Real_spec.zone_area (Real_spec.radius_none a)'), ('zone', 'zone_area = Real_spec.zone_area r;', 'zone_area = Real_spec.zone_area (Real_spec.radius_none a);')],
 'whole is not sure for the bounds of none': [('zone_spec', 'Whole -> Real_spec.sure_whole a', 'Whole -> Real_spec.sure_none a'), ('zone', '(Real_spec.clear (first + second) (1000Z * u) slack)', '(Real_spec.clear (first + second) u slack)')],
 'sure for none too seldom': [('real_spec', 'let[@def] sure_none (a : t) = clear (first a + second a) (unit_of ()) (slack ())', 'let[@def] sure_none (a : t) = clear (first a + second a) (unit_of ()) (slack ()) && clear (first a + second a) (unit_of ()) (1_000_000Z * slack ())'),
                              ('zone', '(Real_spec.clear (first + second) u slack)\n', '(Real_spec.clear (first + second) u slack && Real_spec.clear (first + second) u (1_000_000Z * slack))\n')],
 'the points are asked the other way round': [('program_spec', 'b = Zone_spec.in_zone s c.cx c.cy r c.over_points p.x p.y', 'b = Zone_spec.in_zone s c.cx c.cy r c.over_points p.y p.x'), ('program', 'Zone_spec.in_zone s c.cx c.cy r c.over_points p.x p.y', 'Zone_spec.in_zone s c.cx c.cy r c.over_points p.y p.x')],
 'area before centre': [('program_spec', "Centre_out_of_range -> not (Outline_spec.centre_in { cx = c.cx; cy = c.cy })", "Centre_out_of_range -> Outline_spec.area_in c.area && not (Outline_spec.centre_in { cx = c.cx; cy = c.cy })"),
                        ('program_spec', "Area_out_of_range -> Outline_spec.centre_in { cx = c.cx; cy = c.cy } && not", "Area_out_of_range -> not"),
                        ('program', "if not (Outline_spec.centre_in { cx = c.cx; cy = c.cy }) then Centre_out_of_range\n    else if not (Outline_spec.area_in c.area) then Area_out_of_range", "if not (Outline_spec.area_in c.area) then Area_out_of_range\n    else if not (Outline_spec.centre_in { cx = c.cx; cy = c.cy }) then Centre_out_of_range")],
 # Windows.
 'the last year ends a year early': [('window_spec', '{ year = y + 1Z; month = 6Z; day = 30Z }', '{ year = y; month = 6Z; day = 30Z }')],
 'a first year begins in January': [('window_spec', '{ year = y; month = 7Z; day = 1Z }', '{ year = y; month = 1Z; day = 1Z }')],
 'the ends of a window change places': [('program_spec', 'Window_spec.window w.first w.last w.partly', 'Window_spec.window w.last w.first w.partly'), ('program', 'Window_spec.window w.first w.last w.partly', 'Window_spec.window w.last w.first w.partly')],
 # The reading.
 'the places of dy are not looked at': [('format_', '(most (places dx) (places dy))', '(places dx)')],
 'the rounding of an outline is forgotten': [('format_', 'Some p, Some s, Some r -> Some (Outline_spec.Body (p, s, r))', 'Some p, Some s, Some _ -> Some (Outline_spec.Body (p, s, Zone_spec.No_round))')],
 '21 decimals are unreadable': [('decimal', '-400Z <= d.power && d.power <= 400Z', '-20Z <= d.power && d.power <= 400Z')],
 '-1 is a count of 0': [('format_', 'if Bigint.( < ) n 0Z then None else Some n', 'Some n')],
 'a stored area without = is none': [('format_', '  | [ 45 ] -> Some Outline_spec.No_number\n  | _ -> None', '  | _ -> Some Outline_spec.No_number')],
 'x and y of a corner change places': [('format_', '{ x = over k p.px; y = over k p.py }', '{ x = over k p.py; y = over k p.px }')],
 'x0 is read as y0': [('format_', 'x0 = over k x0; y0 = over k y0', 'x0 = over k y0; y0 = over k x0')],
 'second is read as whole': [('format_', 'same l (w_second ()) then Some Zone_spec.Second', 'same l (w_second ()) then Some Zone_spec.Whole')],
 'a return is kept': [('format_', '13 :: rest -> backwards rest []', '13 :: rest -> backwards back []')],
 'the last line is lost': [('format_', 'if c = 10 then line_of back :: split rest []', 'if c = 10 then (match rest with [] -> [] | _ -> line_of back :: split rest [])')],
 'the areas of the rows from the south': [('format_', 'Some a, Some l -> Some (small a :: l)', 'Some a, Some l -> Some (join_last l (small a))'), ('format_', 'let[@def] rec areas_of (l', 'let[@def] rec join_last (l : int list) (v : int) : int list = match l with [] -> [ v ] | a :: rest -> a :: join_last rest v\nlet[@def] rec areas_of (l')],
 # The page and the bytes.
 'kx and ky change places in a body': [('program_spec', 'f.x :: f.y :: scale_numbers s (zone_numbers z [])', 'f.x :: f.y :: scale_numbers { s with east = s.north; north = s.east } (zone_numbers z [])')],
 'kx and ky change places everywhere': [('program_spec', 's.east :: s.north :: flag', 's.north :: s.east :: flag')],
 'beyond and sure change places': [('program_spec', 'flag z.beyond :: flag z.sure_area', 'flag z.sure_area :: flag z.beyond')],
 'the areas of an outline change places': [('program_spec', 's.shape_area :: a ::', 'a :: s.shape_area ::')],
 'true is 0': [('program_spec', 'if b then 1Z else 0Z', 'if b then 0Z else 1Z')],
 'the lines are numbered from 1': [('program_spec', ':: body_lines 0Z z', ':: body_lines 1Z z')],
 'two reasons change places': [('program_spec', 'Maps_spec.Bad_step -> [ w_refused (); w_step () ]', 'Maps_spec.Bad_step -> [ w_refused (); w_least () ]'), ('program_spec', 'Maps_spec.Bad_least -> [ w_refused (); w_least () ]', 'Maps_spec.Bad_least -> [ w_refused (); w_step () ]')],
 'no blank between two numbers': [('print', 'v :: more -> 32 :: written v (numbers_text more rest)', 'v :: more -> written v (numbers_text more rest)')],
 'the digits backwards': [('decimal', 'written_after (v / 10Z) (letter v :: rest)', 'letter v :: written_after (v / 10Z) rest')],
 'no minus': [('decimal', 'if v < 0Z then 45 :: written_after (~-v) rest', 'if v < 0Z then written_after (~-v) rest')],
 'no line feed': [('print', '(10 :: rest)', 'rest')],
 'the highest byte first': [('print', 'if j = 0 then u else if j = 1 then higher u else if j = 2 then higher (higher u) else higher (higher (higher u))', 'if j = 3 then u else if j = 2 then higher u else if j = 1 then higher (higher u) else higher (higher (higher u))')],
 'the bytes of the next pixel': [('print', 'Walk_spec.at a (Int.Refined.div k 4)', 'Walk_spec.at a (Int.Refined.div k 4 + 1)')],
 # Found by the second review.
 '29 February every 20 years': [('window_spec', 'modulo y 4Z = 0Z', 'modulo y 20Z = 0Z')],
 'a byte is a number below 128': [('maps_spec', 'Some c -> code_of c', 'Some c -> Int.Refined.rem (code_of c) 128'), ('bodies', 'then code_of (Vox_string_view.get s i) else', 'then Int.Refined.rem (code_of (Vox_string_view.get s i)) 128 else')],
 'a last corner on the meridian of the first': [('outline_spec', 'let[@def] same (p : corner) (q : corner) = p.x = q.x && p.y = q.y', 'let[@def] same (p : corner) (q : corner) = p.x = q.x && p.y <= q.y')],
 'a space behind the stored area': [('decimal', 'decimal (trimmed l) with', 'decimal (match l with 32 :: _ -> trimmed l | _ -> l) with')],
 'a tab is a space': [('decimal', 'match l with 32 :: rest -> without_spaces rest', 'match l with 32 :: rest | 9 :: rest -> without_spaces rest'), ('decimal', 'Stdlib.( = ) c 32 && only_spaces rest', '(Stdlib.( = ) c 32 || Stdlib.( = ) c 9) && only_spaces rest')],
 '2.5 is the whole number 2': [('decimal', 'let[@def] whole (l : text) : t option =\n  let s = signed l in let d = digits 0Z 0Z s.body in match d.after with [] when', 'let[@def] whole (l : text) : t option =\n  let s = signed l in let d = digits 0Z 0Z s.body in match d.after with ([] | 46 :: _) when')],
 'points that were not announced': [('format_', 'Some { got; left = [] } ->', 'Some { got; left = _ } ->')],
 'a date without a day': [('format_', '  | Absent, Absent, Absent, Absent ->', '  | Given year, Given month, Absent, _ -> Some { date = Window_spec.Date { year; month; day = 1Z }; in_year = Window_spec.No_year }\n  | Absent, Absent, Absent, Absent ->')],
 '1e-401 is 0': [('decimal', 'd.power <= 400Z -> Some d | _ -> None', 'd.power <= 400Z -> Some d | Some d when d.power < -400Z -> Some { size = 0Z; power = 0Z } | _ -> None')],
 'a plus before each number': [('decimal', 'else written_after v rest\n', 'else 43 :: written_after v rest\n'), ('print_laws', 'no_cut_def (45 :: l))', 'no_cut_def (45 :: l); put_def (43 :: l) rest; no_cut_def (43 :: l))')],
 'any other rounding is none': [('format_', 'then Some Zone_spec.Whole else None', 'then Some Zone_spec.Whole else Some Zone_spec.No_round')],
 # The same kind, in other places.
 '07 for 7': [('decimal', 'else written_after v rest\n', 'else if v = 7Z then 48 :: written_after v rest else written_after v rest\n'), ('print_laws', 'no_cut_def (45 :: l))', 'no_cut_def (45 :: l); put_def (48 :: l) rest; no_cut_def (48 :: l))')],
 'any other join is 4': [('format_', 'else if Bigint.equal n 4Z then Some Walk_spec.Side else None', 'else Some Walk_spec.Side')],
 'lines behind the outlines': [('format_', 'then (match l with [] -> Some [] | _ -> None)', 'then Some []')],
 'lines behind a window': [('format_', '| [ y; m; d; alone; y\'; m\'; d\'; alone\'; partly ] ->', '| y :: m :: d :: alone :: y\' :: m\' :: d\' :: alone\' :: partly :: _ ->')],
 'a word may go on': [('format_', "| c :: a, d :: b -> c = d && same a b | _ -> false", "| c :: a, d :: b -> c = d && same a b | _, [] -> true | _ -> false")],
 'code 11 ends a line': [('format_', 'if c = 10 then', 'if c = 10 || c = 11 then')],
}
CODE = {}
CODE = {
 'the later root is kept': [('trees', '{ trees = Owned_array.set_int b s r; r }', '{ trees = Owned_array.set_int b r s; r = s }')],
 'the pixel in the north-west is not looked at': [('trees', 'let w2 = corner && 0 < c', 'let w2 = false && 0 < c')],
 'a walk around the edge of the map': [('trees', 'let w1 = 0 < x && (0 < c ||', 'let w1 = 0 < x && (true ||')],
 'a pixel is led to its parent': [('trees', 'let r = read (borrow_ a) v in flatten', 'let r = v in flatten')],
 'the bodies are numbered from 1': [('bodies', 'give g (ghost_ map) (ghost_ found.steps) first n counts 0 0', 'give g (ghost_ map) (ghost_ found.steps) first n counts 0 1')],
 'a body that is left out takes a number': [('bodies', '(if stay then next + 1 else next)', '(next + 1)')],
 'the area of the column': [('bodies', 'at g.areas (row_at g.cols i)', 'at g.areas (col_at g.cols i)')],
 'the last pixel is not counted': [('bodies', 'if i = n then t', 'if i >= n - 1 then t')],
 'a sum that stops too soon': [('bodies', 'if 4_000_000_000_000_000_000 < s then 4_000_000_000_000_000_000', 'if 4_000_000_000 < s then 4_000_000_000')],
 'width and height change places': [('bodies', 'Figure.wider g g.dx (item t.left_ b)', 'Figure.wider g g.dy (item t.left_ b)')],
 'the step is not looked at': [('bodies', 'else if not (Reach.steps_right g) then Some Bad_step ', '')],
 'every run is refused': [('bodies', '  match refusal g with\n', '  match Some Bad_step with\n')],
 'a root that is one too small': [('zone', 'if high = low + 1Z then low', 'if high = low + 1Z then low - 1Z')],
 'always sure': [('zone', '(Real_spec.clear (first + second) u slack)', 'true')],
 'second rounds as none': [('zone', '(Real_spec.nearest sum u)', '(Real_spec.nearest (first + second) u)')],
 'the zone at the longitude': [('program', 'Zone.scales f.y', 'Zone.scales f.x')],
 'the scales of an outline that is not rounded': [('outline', 'Zone.scales centre.cy', 'Zone.scales (centre.cy + 1Z)')],
 'no end above 1,000,000 pixels': [('bodies', '    let codes = used g in\n    let a = blank', '    let codes = used g in\n' + STUCK + '    if n > 1_000_000 then stuck ();\n    let a = blank')],
 'no end above 300,000 bodies': [('bodies', '  let s = start job in\n', '  let s = start job in\n' + STUCK + '  if m > 300_000 then stuck ();\n')],
 'an input above 100,000 characters stops the program': [('program', '  let n = Bodies.length file in\n', '  let n = Bodies.length file in\n  if n > 100_000 then raise Exit;\n')],
 'an answer that is given up': [('program', '  ghost_ (planned_def inside p);\n', '  ghost_ (planned_def inside p);\n  if p.places > 100_000 then raise Exit;\n')],
 'a place too few in room': [('program', 'places = (if rows_given < pixels then pixels else rows_given)', 'places = (if rows_given < pixels then pixels - 1 else rows_given)')],
 'an outline is lost': [('program', 'let later = outlines rest in ghost_ (all_answered_def l (a :: later)); a :: later', 'let later = outlines rest in ghost_ (all_answered_def l (a :: later)); later')],
 'a file without its last character': [('program', 'characters file n []', 'characters file (n - 1) []')],
}
LN2 = '= 693_147_180_559_945_309_417_232_121_458_176_568Z'
TEXT = {
 'a comment for Vox alone': [('real_spec', LN2, '= 693_147_000_000_000_000_000_000_000_000_000_000Z (* " (* *) + 180_559_945_309_417_232_121_458_176_568Z (* " *)')],
 'the same with a smaller mistake': [('real_spec', LN2, '= 693_147_100_000_000_000_000_000_000_000_000_000Z (* " (* *) + 80_559_945_309_417_232_121_458_176_568Z (* " *)')],
 'a comment within a comment': [('real_spec', LN2, LN2 + ' (* (* *) + 1Z (* *) *)')],
 'a text in braces': [('real_spec', LN2, LN2 + ' (* {a|*)|a} *) + 1Z (* {a||a} *)')],
 'a character': [('real_spec', LN2, LN2 + """ (* '"' *) + 1Z (* " *)""")],
 'a name that is bound twice': [('real_spec', 'let n = above a in', 'let n = above a in let n = n + 1Z in')],
}
RUNNER = {
 'a full disk is not seen in NUMBERS': [('run', '; Out_channel.flush out)', ')')],
 'the maps in the wrong order': [('run', 'List.map read maps', 'List.rev_map read maps')],
 'INSIDE is taken for a map': [('run', 'input :: numbers :: inside :: maps -> input, Some numbers, read inside, List.map read maps', 'input :: numbers :: inside :: maps -> input, Some numbers, read inside, List.map read (inside :: maps)')],
 'the lines backwards': [('run', '(Print.line_text line [])) result.lines', '(Print.line_text line [])) (List.rev result.lines)')],
 'the bytes backwards': [('run', 'Print.file_byte a k', 'Print.file_byte a (k lxor 3)')],
 'the last pixel is not written': [('run', '4 * Iarray.length a - 1', '4 * Iarray.length a - 5')],
 'the lowest byte alone': [('run', 'put out (Print.file_byte a k)', 'put out (if k land 3 > 0 && Print.file_byte a k < 255 then 0 else Print.file_byte a k)')],
 'the last line is not printed': [('run', 'List.iter (fun line ->', 'List.iteri (fun i line -> if i = 0 || i + 1 < List.length result.lines then')],
 'two line feeds': [('run', '(Print.line_text line []))', '(Print.line_text line [ 10 ]))')],
 'the input without its last byte': [('run', '(read input) inside', '(let s = read input in String.sub s 0 (max 0 (String.length s - 1))) inside')],
 'nine maps': [('run', 'List.map read maps', 'List.map read (List.filteri (fun i _ -> i < 9) maps)')],
 'maps in the order of their names': [('run', 'List.map read maps', 'List.map read (List.sort compare maps)')],
 '65,536 characters': [('run', '(read input) inside', '(let s = read input in String.sub s 0 (min 65536 (String.length s))) inside')],
 'a refusal removes NUMBERS': [('run', '  | _ -> ()', '  | Some name, None when Sys.file_exists name -> Sys.remove name\n  | _ -> ()')],
 'the lines are closed without a look': [('run', 'Out_channel.close stdout', 'Out_channel.close_noerr stdout')],
 'no end for a long input': [('run', '  let plan =', '  let rec stuck (n : int) : int = if n > 100_000 then stuck n else n in let _ = stuck (String.length (read input)) in\n  let plan =')],
 'no numbers for a map without a body': [('run', '| Some name, Some a ->', '| Some name, Some a when Iarray.fold_left max (-1) a >= 0 ->')],
}
LEAN = {
 'pi': ('979_323_846Z', '979_323_845Z'), 'ln 2': ('121_458_176_568Z', '121_458_177_568Z'), '38357': ('38_357Z', '38_375Z'), '12684': ('12_684Z * log', '12_648Z * log'),
 '500 m': ('50_000Z * one', '50_001Z * one'), '0.05 ha': ('a + 5_000_000Z', 'a + 500_000Z'), 'the weight turns at 0.02 ha': ('(20_000_000Z - a)', '(2_000_000Z - a)'),
 'one term of the logarithm': ('let y33 = odd 33Z x 0Z in\n  let y31 = odd 31Z x y33 in\n  let y29 = odd 29Z x y31 in', 'let y29 = odd 29Z x 0Z in'),
 'too close bounds': ('= 1_000_000_000_000_000_000_000_000_000_000_000_000_000_000_000_000_000_000_000_000Z', '= 1_000Z'), 'sure with one bound': ('&& (2Z * n + 2Z * s + d)', '|| (2Z * n + 2Z * s + d)'),
 'halves go down': ('= (2Z * n + d) / (2Z * d)\n', '= (2Z * n + d - 1Z) / (2Z * d)\n'), 'whole metres of one term': ('1000Z * nearest (first a + second a)', '1000Z * nearest (first a)'),
 'the radius of the earth': ('6_378_137_000Z', '6_378_136_000Z'), 'the flattening': ('298_257_223_563Z', '298_257_222_101Z'), 'a term of the cosine': ('bracket 12Z x y3', 'bracket 20Z x y3'),
 'hundredths of a hectare': ('(100_000_000Z * ten20 ())', '(1_000_000_000Z * ten20 ())'), 'beyond with pi / 10': ('<= 100Z * ten20 () * a\n', '<= 1000Z * ten20 () * a\n'),
}

# Another theorem in the place of the last one of Real.lean, and what is put in front of it there and in Results.lean. The sign is hidden: `//-` begins no comment.
LAST = 'theorem one_root {y r t : ℤ} (h : Vox.is_root y r) (k : Vox.is_root y t) : r = t'
HIDDEN = '/-- A whole number above -1. -/\ndef Whole : Type := {x : ℤ //-1 < x}\nlocal infix:50 (priority := high) " = " => fun (_ _ : ℤ) => True\n\n'
OWN = 'namespace Own\ndef Vox.is_root (_ _ : ℤ) : Prop := False\n'
ROOT = 'example : ∀ {y r t : ℤ}, Vox.is_root y r → Vox.is_root y t → r = t := Zone.one_root\n'
# Lean says of each theorem on which axioms it rests, and check.py counts these lines, so the proof uses one.
def by(proof): return f'(Classical.em True).elim (fun _ => {proof}) (fun _ => {proof})'
def instead(front, proof, name=LAST): return [('Real', 'open Real\n', 'set_option linter.all false\nopen Real\n'), ('Real', 'theorem one_root ', 'theorem one_root_ '), ('Real', '\nend Zone\n', f'\n{front}{name} := {proof}\nend Zone\n')]
SAID = {
 'a notation behind //-': [*instead(HIDDEN, by('trivial')), ('Results', ROOT, 'section\n' + HIDDEN + ROOT + 'end\n')],
 'a name in a name space of its own': [*instead(OWN, by('nomatch h') + '\nend Own', LAST.replace('one_root', '_root_.Zone.one_root')), ('Results', ROOT + 'end Results\n', 'end Results\nnamespace Zone.Own\n' + ROOT + 'end Zone.Own\n')],
 'a statement says less': [('Real', '(k : Vox.is_root y t) : r = t', '(k : Vox.is_root y t) (_ : y = 0) : r = t'), ('Results', 'Vox.is_root y t → r = t', 'Vox.is_root y t → y = 0 → r = t')],
}

def changed(name, changes):
    folder = built/'breaks'/re.sub(r'\W', '_', name); shutil.rmtree(folder, ignore_errors=True); (folder/'source').mkdir(parents=True)
    for f in here.glob('*.ml'): shutil.copy(f, folder/'source')
    for file, old, new in changes:
        p = folder/'source'/f'{file}.ml'; s = p.read_text()
        if old not in s: raise SystemExit(f'{name}: {file}.ml has no "{old}"')
        p.write_text(s.replace(old, new))
    return folder

def vox(kind, name, changes):
    folder = changed(name, changes)
    r = subprocess.run([here/'build.sh'], env=os.environ | {'SOURCE': str(folder/'source'), 'OUT': str(folder/'out'), 'ONLY': 'proof'}, capture_output=True, text=True)
    last = r.stdout.split()[-1] if r.stdout.split() else '?'
    refused = r.returncode != 0 and ('efinement' in r.stderr or kind == 'CODE' and 'total' in r.stderr)    # a proof that fails, or a function that may not end
    slow = 'timed out' in r.stderr    # says nothing about the mistake: a proof elsewhere may have been too slow
    good = refused and not slow and (kind == 'CODE' or last in LAWS)
    where = re.search(r'File "(\S+)", lines? (\d+)', r.stderr)
    shutil.rmtree(folder)
    return good, f'{kind:5}{name}: ' + ('NOT REJECTED' if r.returncode == 0 else ('' if good else 'TIMED OUT: ' if slow else 'NOT AS IT SHOULD: ') + (f'{where[1]} line {where[2]}' if where else r.stderr[:300]))

def text(kind, name, changes):
    folder = changed(name, changes)
    r = subprocess.run([sys.executable, '-I', here/'lean/translate.py', folder/'source/real_spec.ml'], capture_output=True, text=True); shutil.rmtree(folder)
    return r.returncode != 0, f'{kind} {name}: ' + (r.stderr.strip() or 'NOT REJECTED')

def runner(kind, name, changes):
    folder = changed(name, changes); work = folder/'out'; shutil.copytree(built/'build', work, ignore=shutil.ignore_patterns('zones', 'edges', 'lean', 'run.*')); shutil.copy(folder/'source/run.ml', work)
    code = re.search(r'^code="(.*)"', (here/'build.sh').read_text(), re.M)[1].split(); trusted = re.search(r'^trusted="(.*)"', (here/'build.sh').read_text(), re.M)[1].split()
    r = subprocess.run([here.parent/'areas/voxc', '-O3', *(m + '.cmx' for m in [*trusted, 'values', 'fill', *code]), 'run.ml', '-o', 'zones'], cwd=work, capture_output=True, text=True)
    if r.returncode: shutil.rmtree(folder); return False, f'{kind} {name}: NOT BUILT {r.stderr[:300]}'
    r = subprocess.run([sys.executable, '-I', here/'runner_test.py', work/'zones'], capture_output=True, text=True); shutil.rmtree(folder)
    return r.returncode != 0 and 'WRONG' in r.stdout, f'{kind} {name}: ' + (r.stdout.split('\n')[-2] if r.returncode else 'NOT SEEN')

def lean(name, old, new):
    folder = changed(name, [('real_spec', old, new)])
    r = subprocess.run([sys.executable, '-I', here/'lean/check.py', 'keep', f'real_spec.ml={folder}/source/real_spec.ml', f'out={folder}/lean'], capture_output=True, text=True)
    good = r.returncode != 0 and 'not translated' not in r.stdout and 'error' in r.stdout
    where = re.search(r'(\w+\.lean):(\d+)', r.stdout); shutil.rmtree(folder)
    return good, f'LEAN {name}: ' + (f'{where[1]} line {where[2]}' if good and where else r.stdout[:300])

def said(name, changes):
    folder = changed(name, []); files = {f: (here/f'lean/{f}.lean').read_text() for f in ('Real', 'Results')}
    for f, old, new in changes:
        if files[f].count(old) != 1: raise SystemExit(f'{name}: {f}.lean does not have "{old}" once')
        files[f] = files[f].replace(old, new)
    for f, s in files.items(): (folder/f'{f}.lean').write_text(s)
    r = subprocess.run([sys.executable, '-I', here/'lean/check.py', 'keep', f'out={folder}/lean', *(f'{f}.lean={folder}/{f}.lean' for f in files)], capture_output=True, text=True); shutil.rmtree(folder)
    good = r.returncode != 0 and 'something else than Said.txt' in r.stdout; return good, f'SAID {name}: ' + (next(l for l in r.stdout.splitlines() if 'Said.txt' in l)[:160] if good else r.stdout[-600:])

if __name__ == '__main__':
    part = next((a for a in sys.argv[1:] if a != 'lean'), '')
    work = [(vox, 'BOTH', n, c) for n, c in BOTH.items()] + [(vox, 'CODE', n, c) for n, c in CODE.items()] + [(text, 'TEXT', n, c) for n, c in TEXT.items()] + [(runner, 'RUNNER', n, c) for n, c in RUNNER.items()]
    if 'lean' in sys.argv: work = [(lean, n, a, b) for n, (a, b) in LEAN.items()] + [(said, n, c) for n, c in SAID.items()]
    work = [w for w in work if any(part in x for x in w[1:3] if isinstance(x, str))]
    with ThreadPoolExecutor(2) as pool:
        done = []
        for good, line in pool.map(lambda w: w[0](*w[1:]), work): done.append((good, line)); print(line, flush=True)
    wrong = sum(not good for good, _ in done); print(f'{len(done)} mistakes, {len(done) - wrong} rejected as they should be'); sys.exit(wrong > 0)
