"""Plants one mistake at a time in a copy, and says which tool rejects it. usage: breaks.py [lean] [WORD IN THE NAME]
BOTH: a mistake in the definition, which is also the code but for scan.ml and quick.ml. It is planted in scan.ml too, and quick.ml is left
out here, so that only the second statement in the plain files can find it. A proof has to fail there, not a type.
READER: a mistake in the definition with laws that show each reader another question, made to suit the place he asks for. The compiler has to
reject that what is shown depends on his place.
CODE: a mistake in the code alone (scan.ml, quick.ml, program.ml), where the contract has to reject it.
NUMBER: a mistake in number_spec.ml, which Lean has to find. Only with "lean", which does nothing else and needs
build/near_proof/mathlib (lean/check.py keep). PLAIN: Lean has to accept the files as they are, or a rejection means nothing.
SAID: also with "lean", statements that mean something else for Lean than for a reader, or that say less, with proofs that fit. Lean finds nothing
wrong there, and lean/check.py has to refuse them because Lean reads something else than lean/Said.txt.
SAME: a change that is no mistake and has to be accepted.
RUN: a mistake in run.ml, which is not proved: runner_test.py has to find it.
BUILD: a step on trust, or a failing trusted.py, in a copy of the folders: build.sh has to end with an error before it compiles anything.
Needs build.sh first. At most 2 processes at once, or PROCESSES."""
import os, pathlib, shutil, subprocess, sys, tempfile, threading
from concurrent.futures import ThreadPoolExecutor
here = pathlib.Path(__file__).resolve().parent; built = here.parent / 'build/near'; voxc = here.parent / 'areas/voxc'
os.environ.setdefault('VOX', str(here.parents[1] / '.tools/vox/_install/bin/ocamlopt')); os.environ['PYTHONDONTWRITEBYTECODE'] = '1'
FILES = (here / 'order.txt').read_text().split(); ORDER = [m for m in FILES if '/' not in m]
LAWS = ORDER[ORDER.index('text_laws'):]; CODE_FILES = {'scan', 'quick', 'program'}
S, R, Q, T = 'shape_spec', 'rule_spec', 'question_spec', 'text_spec'
C = 'scan'; K = 'quick'; P = 'program'
s = lambda a, b: [(S, a, b)]; r = lambda a, b: [(R, a, b)]; q = lambda a, b: [(Q, a, b)]; t = lambda a, b: [(T, a, b)]
BOTH = {
 # sides, in an outline, touching
 'a ring is not closed': s('[] -> [ { a = p; b = first } ]', '[] -> []'),
 'a part of one corner has no side': s('[ p ] -> [ { a = p; b = p } ]', '[ p ] -> []'),
 'only the first ring has sides': s('append (ring_sides r) (part_sides rest)', 'ring_sides r'),
 'only the first part of an outline has sides': s('append (part_sides p) (outline_sides rest)', 'part_sides p'),
 'only the first part of a line has sides': s('append (run_sides r) (line_sides rest)', 'run_sides r'),
 'the edge does not belong to the part': s('on_border p (part_sides l) || in_odd_rings p l', 'in_odd_rings p l'),
 'holes are filled': s('Stdlib.( <> ) (in_ring p r) (in_odd_rings p rest)', 'in_ring p r'),
 'only the first part holds points': s('in_part p l || inside p rest', 'in_part p l'),
 'a line in the body does not touch': s('Line l -> runs_inside l body', 'Line _ -> false'),
 'a body in a wide river does not touch': s('outline_inside o body || outline_inside body o', 'outline_inside o body'),
 'only the first corner is looked at': s('inside p o || run_inside rest o', 'inside p o'),
 'crossing sides do not touch': s('cross s r || on_side s.a r', 'on_side s.a r'),
 # distances
 'crossing sides are apart': s('if cross s r then { above = 0Z; below = 1Z }\n  else ', ''),
 'one of four ends is forgotten': s('(smaller (to_side r.a s) (to_side r.b s))', '(to_side r.a s)'),
 'the larger distance': s('if closer b a then b else a', 'if closer b a then a else b'),
 'a shape that overlaps has a distance': s('if overlap body s then Some', 'if false then Some'),
 'east and north exchanged on the map': s('{ x = p.x * k.east; y = p.y * k.north }', '{ x = p.x * k.north; y = p.y * k.east }'),
 'north is not scaled': s('y = p.y * k.north', 'y = p.y'),
 'a distance is rounded down': s('(root (4Z * n / d) + 1Z) / 2Z', 'root (n / d)'),
 'a distance is rounded up': s('(root (4Z * n / d) + 1Z) / 2Z', '(root (4Z * n / d) + 2Z) / 2Z'),
 'the unit is forgotten in millimetres': s('nearest_root d.above (d.below * (unit * unit))', 'nearest_root d.above (d.below * unit)'),
 'the root is one too large': s('if high <= low + 1Z then low', 'if high <= low + 1Z then high'),
 # centre
 'a hole is added': s('minus (of_ring r) (holes rest)', 'plus (of_ring r) (holes rest)'),
 'a ring keeps its turning': s('if s.sa < 0Z then minus (zero ()) s else ', ''),
 'a ring without an area counts': s('else if s.sa = 0Z then zero () else s', 'else s'),
 'the centre over 2 A': s('y = Number_spec.nearest (billion () * s.sy) (3Z * s.sa * u)', 'y = Number_spec.nearest (billion () * s.sy) (2Z * s.sa * u)'),
 'the centre in 10^-8 degrees': s('let[@def] billion (u : unit) = 1_000_000_000Z', 'let[@def] billion (u : unit) = 100_000_000Z'),
 'only the first part has a centre': s('plus (of_part l) (of_outline rest)', 'of_part l'),
 # refused shapes
 '180 is out of range': s('p.x <= 180Z * u', 'p.x < 180Z * u'), 'south to -90': s('-60Z * u <= p.y', '-90Z * u <= p.y'), 'the last ring is not looked at': s('run_in_range u r && runs_in_range u rest', 'run_in_range u r'),
 '2 degrees are too wide': s('h.x - l.x <= 2Z * u', 'h.x - l.x < 2Z * u'), 'the height does not count': s(' && h.y - l.y <= 2Z * u', ''),
 'two corners are enough': s('_ :: _ :: _ :: _ -> true', '_ :: _ :: _ -> true'), 'a part without a ring is accepted': s('[] -> true | _ -> not (parts_have_rings o)', '[] -> true | _ -> false'),
 '13 before 12': s('if no_part o then 12Z else if not (rings_have_three o) then 13Z', 'if not (rings_have_three o) then 13Z else if no_part o then 12Z'),
 '15 before 14': s('if not (outline_in_range u o) then 14Z else if not (narrow u (outline_box Nothing o)) then 15Z', 'if not (narrow u (outline_box Nothing o)) then 15Z else if not (outline_in_range u o) then 14Z'),
 'no area is accepted': s('if s.sa <= 0Z then 16Z', 'if s.sa < 0Z then 16Z'), 'a centre out of range is accepted': s('else if not (in_range (billion ()) (centre u s)) then 14Z', ''),
 'an outline of a river has another reason': s('if no_part o then 20Z', 'if no_part o then 12Z'), 'a river may be out of range': s('else if not (runs_in_range u l) then 19Z', ''), 'a wide river is refused': s('then 21Z else if not (outline_in_range u o) then 19Z', 'then 21Z else if not (outline_in_range u o && narrow u (outline_box Nothing o)) then 19Z'),
 # sections 3 and 4
 'only the first drainage line': r('touches body (Line l) || on_lines body rest', 'touches body (Line l)'), 'the last faulty line': r('let f = shape_fault u (Line l) in if f <> 0Z then f else lines_fault u rest', 'let f = lines_fault u rest in if f <> 0Z then f else shape_fault u (Line l)'),
 'name and number are both needed': r('f.f1 <> -1Z || f.f2 <> -1Z', 'f.f1 <> -1Z && f.f2 <> -1Z'), 'the third field counts': r('f.f1 <> -1Z || f.f2 <> -1Z', 'f.f1 <> -1Z || f.f3 <> -1Z'),
 'unnamed is not looked at': r('if not (counts unnamed f) then best', 'if false then best'), 'the last of the nearest': r('Nearest -> closer d b.far', 'Nearest -> not (closer b.far d)'), 'first is the last': r('First -> false', 'First -> true'),
 'nearest and first exchanged': r('First -> false | Nearest -> closer d b.far', 'Nearest -> false | First -> closer d b.far'), 'the limit is not asked': r('within limit u d && better pick best d', 'better pick best d'),
 'the index counts from 1': r('Some { index = i;', 'Some { index = i + 1Z;'), 'the limit in kilometres': s('Number_spec.within limit unit', 'Number_spec.within (1000Z * limit) unit'),
 'a canal wins': r('match river with\n    | Some m -> River m', 'match canal with\n    | Some m -> Canal m').copy() + r('(match canal with Some m -> Canal m | None -> Individual)', '(match river with Some m -> River m | None -> Individual)'),
 'both absent is individual': r('is_absent rivers && (is_absent canals ||', 'is_absent rivers && (false ||'), 'plain is unknown': r('Plain -> true | Unknown_when_absent -> false', 'Plain -> false | Unknown_when_absent -> true'), 'canals absent never matters': r('if is_absent canals && not (is_plain partial) then Unknown else ', ''),
 # section 5
 'a pixel holds its east side': r('let c = (p.x - 2Z * m.grid.x0) /', 'let c = (p.x - 1Z - 2Z * m.grid.x0) /'), 'the middle is the corner': r('(2Z * col + 1Z) * g.dx', '(2Z * col) * g.dx'), 'rows and columns exchanged': r('Some (r * m.cols + c) else None', 'Some (c * m.cols + r) else None'),
 '-1 is present': r('v = -1Z || (match m.marked', 'v = -2Z || (match m.marked'), 'the mark is not looked at': r('Some w -> v = w | None -> false', 'Some _ -> false | None -> false'), 'the smallest number': r('Some b when v <= b -> best', 'Some b when b <= v -> best'), 'all below 0 is missing': r('v = -1Z || (match m.marked', 'v < 0Z || (match m.marked'),
 'coarse with the border': r('in_odd_rings p l || half_open p rest', 'in_part p l || half_open p rest'), 'coarse in the first part': r('in_odd_rings p l || half_open p rest', 'in_odd_rings p l'), 'the row does not end': r('largest_coarse o m (r + 1Z) 0Z rest best', 'largest_coarse o m r (c + 1Z) rest best'),
 'a pixel is a triangle': r('{ x = w + g.dx; y = n - g.dy }; { x = w; y = n - g.dy } ] ]', '{ x = w + g.dx; y = n - g.dy } ] ]'),
 'fits with 2^n': r('if n <= 1Z then true else fits_from', 'if n <= 0Z then true else fits_from'), 'fits with 10': r('fits_from 9Z n c', 'fits_from 10Z n c'), 'fits for less': r('if catchment < size then false', 'if catchment <= size then false'), 'fits for order 0': r('Some n, Some c when 1Z <= n', 'Some n, Some c when 0Z <= n'),
 'fine for an outline': r('if is_fine f && is_drawn b then 17Z else 0Z', '0Z'), '17 before the body': r('let w = body_fault u (drawn small b) in if w <> 0Z then w else if is_fine f && is_drawn b then 17Z else 0Z', 'if is_fine f && is_drawn b then 17Z else body_fault u (drawn small b)'),
 # section 6
 'the last of the best years': r('if best.score < v then { year = i', 'if best.score <= v then { year = i'), 'years from 1': r('top_from 0Z l (no_year ())', 'top_from 1Z l (no_year ())'), 'a missing share is 0': r('if a = -1Z || b = -1Z || c = -1Z then -1Z else a + b + c', 'if a = -1Z then b + c else a + b + c'),
 'lead begins with kr': r('let y = top s.krz in if 0Z < y.score then y else let y = top s.kr in', 'let y = top s.kr in if 0Z < y.score then y else let y = top s.krz in'), 'lead and sum exchanged': r('match score with\n  | Sum -> top (sums_of s.k s.kr s.krz)\n  | Lead ->', 'match score with\n  | Lead -> top (sums_of s.k s.kr s.krz)\n  | Sum ->'),
 'the last body with the top score': r('if best.score < y.score then y else best', 'if best.score <= y.score then y else best'), 'top and votes exchanged': r('match layer with Top -> (highest l (no_year ())).year | Votes ->', 'match layer with Votes -> (highest l (no_year ())).year | Top ->'), 'the last year has no votes': r('if last < y then [] else votes', 'if last <= y then [] else votes'),
 'a share of 10,001': r('v <= 10_000Z && are_shares', 'v <= 10_001Z && are_shares'), 'a share of -2': r('-1Z <= v && v <= 10_000Z', '-2Z <= v && v <= 10_000Z'), 'krz may be shorter': r('length s.k = length s.kr && length s.kr = length s.krz', 'length s.k = length s.kr'),
 # section 7
 'the last of the farthest corners': r('Some b when d <= b.away -> best | _ -> Some { part; place', 'Some b when d < b.away -> best | _ -> Some { part; place'), 'the nearest corner': r('Some b when d <= b.away -> best | _ -> Some { part; place', 'Some b when b.away <= d -> best | _ -> Some { part; place'),
 'a hole has the corner': r('match l with [] -> best | r :: _ -> farthest_run', 'match l with [] -> best | [ r ] -> farthest_run k u c part 0Z r best | _ :: r :: _ -> farthest_run'), 'first and all exchanged': r('match parts with All -> o | First_part -> first_part o', 'match parts with First_part -> o | All -> first_part o'),
 'place from 1': r('farthest_run k u c part 0Z r best', 'farthest_run k u c part 1Z r best'), 'the corner without the unit': r('(p.x * billion () - c.x * u) * k.east', '(p.x * billion () - c.x) * k.east'),
 # section 8
 'code 5 is water': r('c = 2Z || c = 3Z || c = 4Z', 'c = 2Z || c = 3Z || c = 4Z || c = 5Z'), 'code 2 is no water': r('c = 2Z || c = 3Z || c = 4Z', 'c = 3Z || c = 4Z'), 'more than need': r('need <= wet_maps maps i', 'need < wet_maps maps i'), 'the first map decides': r('| _ -> 0Z) + wet_maps rest i', '| _ -> 0Z)'),
 'the limit is not near': r('d <= 1000Z * limit * (2Z * u) *', 'd < 1000Z * limit * (2Z * u) *'), 'the last of the nearest pixels': r('Some b -> d < b.w_away', 'Some b -> d <= b.w_away'), 'the distance to the corner of the pixel': r('((m.x - 2Z * p.x) * k.east)', '((m.x - g.dx - 2Z * p.x) * k.east)'),
 'the own pixel to the south': r('row = (g.y0 - p.y) / g.dy;', 'row = (g.y0 - p.y - 1Z) / g.dy;'), 'here without water': r('if on_map size q && wet need maps', 'if on_map size q || wet need maps'), 'column by column': r('else water_from k g u p limit need maps rows cols (r + 1Z) 0Z best', 'else best'),
 'the border is off the map': r('d <= (p.x - g.x0) * k.east', 'd < (p.x - g.x0) * k.east'), 'the south is not asked': r(' && d <= (p.y - (g.y0 - size.row * g.dy)) * k.north', ''), 'maps of another width': r('m.c_rows = size.row && m.c_cols = size.col', 'm.c_rows = size.row'),
 # the questions and the answers
 'unit 0': q('Corner c -> if c.c_unit < 1Z then 3Z', 'Corner c -> if c.c_unit < 0Z then 3Z'), 'limit 10,001': q('limit <= 10_000Z', 'limit <= 10_001Z'), 'need 0': q('q.need < 1Z ||', 'q.need < 0Z ||'), 'need above the maps': q(' || how_many q.maps < q.need', ''), '5 before 4': q('if not (limit_good q.s_limit) then 4Z else if not (in_range q.s_unit q.s_point) then 5Z', 'if not (in_range q.s_unit q.s_point) then 5Z else if not (limit_good q.s_limit) then 4Z'),
 'the grid of catchments is not looked at': q(' && grid_good q.catchments.grid', ''), '11 before 10': q('if not (same_lengths q.y_bodies) then 10Z else if not (all_shares q.y_bodies) then 11Z', 'if not (all_shares q.y_bodies) then 11Z else if not (same_lengths q.y_bodies) then 10Z'),
 'a faulty line is left out': q('let w = if w <> 0Z then w else lines_fault u lines in', ''), 'a faulty canal is left out': q('if w <> 0Z then w else features_fault u (listed canals)', 'w'), 'canals before rivers': q('let w = features_fault u (listed rivers) in if w <> 0Z then w else features_fault u (listed canals)', 'let w = features_fault u (listed canals) in if w <> 0Z then w else features_fault u (listed rivers)'),
 'name and code exchanged': q('Canal m -> 2Z :: m.index :: -1Z :: -1Z :: -1Z :: m.feature.f1 :: m.feature.f2 :: m.feature.f3', 'Canal m -> 2Z :: m.index :: -1Z :: -1Z :: -1Z :: m.feature.f3 :: m.feature.f2 :: m.feature.f1'), 'a canal in the places of a river': q('Canal m -> 2Z :: m.index :: -1Z :: -1Z :: -1Z :: m.feature.f1 :: m.feature.f2 :: m.feature.f3', 'Canal m -> 2Z :: m.index :: m.feature.f1 :: m.feature.f2 :: m.feature.f3 :: -1Z :: -1Z :: -1Z'),
 'the flags of the lists exchanged': q('flag (not (is_absent q.rivers)) :: flag (not (is_absent q.canals))', 'flag (not (is_absent q.canals)) :: flag (not (is_absent q.rivers))'), 'the types 0 and 3 exchanged': q('| Unknown -> 0Z ::', '| Unknown -> 3Z ::') + q('| Individual -> 3Z ::', '| Individual -> 0Z ::'),
 'order and catchment exchanged': q('0Z :: or_missing n :: or_missing c', '0Z :: or_missing c :: or_missing n'), 'both numbers from the first map': q('largest_of f small catchments b', 'largest_of f small orders b'), 'the score of no year is 0': q('(if y.year = -1Z then -1Z else y.score)', 'y.score'),
 'x and y of the corner exchanged': q('f.corner.x :: f.corner.y', 'f.corner.y :: f.corner.x'), 'the scales at the equator': q('let c = centre u (of_outline body) in let k = scales (billion ()) c.y in', 'let c = centre u (of_outline body) in let k = scales (billion ()) 0Z in'), 'the scales at the longitude': q('scales q.w_unit q.w_point.y', 'scales q.w_unit q.w_point.x'),
 'sure is always 1': q('nearest_root f.away (billion () * u * (billion () * u)) :: flag k.sure', 'nearest_root f.away (billion () * u * (billion () * u)) :: 1Z'), 'a refused body keeps its place': q('if w <> 0Z then w :: -1Z :: onto', 'if w <> 0Z then w :: onto'), 'here is the middle of the pixel': q('q.row; q.col; 2Z * p.x; 2Z * p.y ]', 'q.row; q.col; (middle g q.row q.col).x; (middle g q.row q.col).y ]'),
 'reaches and sure exchanged': q('Near w -> let m = middle g w.w_row w.w_col in [ 2Z; flag reach; flag sure;', 'Near w -> let m = middle g w.w_row w.w_col in [ 2Z; flag sure; flag reach;'), 'watersheds count from 1': q('watershed_entries k q.s_unit q.s_point q.s_limit 0Z q.watersheds', 'watershed_entries k q.s_unit q.s_point q.s_limit 1Z q.watersheds'),
 'a watershed that is far has an entry': q('millimetres u d :: onto | _ -> onto', 'millimetres u d :: onto | _ -> i :: 0Z :: -1Z :: onto'), 'a refused watershed has no entry': q('if w <> 0Z then i :: w :: -1Z :: onto', 'if w <> 0Z then onto'), 'an answer without its 0': q('if w <> 0Z then [ w ] else 0Z :: answer q)', 'if w <> 0Z then [ w ] else answer q)'), 'a word gives 2': q('None -> [ 1Z ]', 'None -> [ 2Z ]'),
 # reading
 'y before x': q('x :: y :: rest -> (match points (n - 1Z) rest with Read (r, l) -> Read ({ x; y } :: r, l)', 'y :: x :: rest -> (match points (n - 1Z) rest with Read (r, l) -> Read ({ x; y } :: r, l)'),
 'a map of more than 1,000,000 pixels is no question': q('| rows :: cols :: x0 :: y0 :: dx :: dy :: rest when 0Z <= rows && 0Z <= cols ->', '| rows :: cols :: x0 :: y0 :: dx :: dy :: rest when 0Z <= rows && 0Z <= cols && rows * cols <= 1_000_000Z ->'),
 'the same for maps of codes': q('| c_rows :: c_cols :: rest when 0Z <= c_rows && 0Z <= c_cols ->', '| c_rows :: c_cols :: rest when 0Z <= c_rows && 0Z <= c_cols && c_rows * c_cols <= 1_000_000Z ->'),
 'dx and dy exchanged, small pixels': q('small = { x0; y0; dx; dy }', 'small = { x0; y0; dx = dy; dy = dx }'), 'dx and dy exchanged, a map': q('grid = { x0; y0; dx; dy }; rows', 'grid = { x0; y0; dx = dy; dy = dx }; rows'), 'dx and dy exchanged, water': q('w_grid = { x0; y0; dx; dy }', 'w_grid = { x0; y0; dx = dy; dy = dx }'),
 'an outline is never near': s('  if overlap body s then Some { above = 0Z; below = 1Z } else smallest', '  if (match s with Outline _ -> true | Line _ -> false) then None else if overlap body s then Some { above = 0Z; below = 1Z } else smallest')
  + [('shape_laws', '{why : common | let d = distance k body s in good d\n    && (match d, why with None, _ ->', '{why : common | let d = distance k body s in good d\n    && (match d, why with None, _ -> (match s with Outline _ -> true | Line _ -> false) ||'), ('shape_laws', '{why : common | distance_says k body s (distance k body s) why at w i j} @ real =', '{why : common | (match s with Outline _ -> distance k body s === None | Line _ -> distance_says k body s (distance k body s) why at w i j)} @ real =')],
 'name and code exchanged in reading': q('Read ({ f1; f2; f3; shape = Line s }', 'Read ({ f1 = f3; f2; f3 = f1; shape = Line s }'), 'partial exchanged': q('if partial = 0Z then Plain', 'if partial = 1Z then Plain'), 'pick exchanged': q('if pick = 0Z then Nearest', 'if pick = 1Z then Nearest'), 'unnamed exchanged': q('if unnamed = 0Z then Accept', 'if unnamed = 1Z then Accept'),
 'rivers and canals exchanged': q('rivers; canals; t_bodies = bodies }', 'rivers = canals; canals = rivers; t_bodies = bodies }'), 'kr and krz exchanged': q('Read ({ k; kr; krz }, l)', 'Read ({ k; kr = krz; krz = kr }, l)'), 'orders and catchments exchanged': q('orders; catchments; l_bodies', 'orders = catchments; catchments = orders; l_bodies'),
 'rows and columns exchanged in reading': q('Read ({ c_rows; c_cols; codes }, l)', 'Read ({ c_rows = c_cols; c_cols = c_rows; codes }, l)'), 'limit and need exchanged': q('w_limit = limit; need; w_grid', 'w_limit = need; need = limit; w_grid'), 'row and column of a pixel exchanged': q('Read ({ row; col } :: r, l)', 'Read ({ row = col; col = row } :: r, l)'),
 'numbers after the end are passed over': q('Read (watersheds, []) ->', 'Read (watersheds, _) ->'), 'a count below 0 is none': q('let[@def] outlines (l : t list) : outline list read = match l with n :: rest when 0Z <= n ->', 'let[@def] outlines (l : t list) : outline list read = match l with n :: rest ->'), 'the count -1 of a list is 0': q('if n = -1Z then Read (Absent, rest)', 'if n = -1Z then Read (Present [], rest)'), 'a choice of 2': q('v = 0Z || v = 1Z', 'v = 0Z || v = 1Z || v = 2Z'), 'a mark of 2 is none': q('if has = 0Z then Read (None, rest) else if has = 1Z', 'if has = 0Z || has = 2Z then Read (None, rest) else if has = 1Z'),
 # characters
 'a form feed is a blank': t('c = 32 || c = 9 || c = 13', 'c = 32 || c = 9 || c = 13 || c = 12') + [(C, 'if c = 32 || c = 9 || c = 13 then', 'if c = 32 || c = 9 || c = 13 || c = 12 then')], 'a return is no blank': t('c = 32 || c = 9 || c = 13', 'c = 32 || c = 9') + [(C, 'if c = 32 || c = 9 || c = 13 then', 'if c = 32 || c = 9 then')], 'a colon is a digit': t('48 <= c && c <= 57', '48 <= c && c <= 58') + [(C, 'if 48 <= c && c <= 57 then', 'if 48 <= c && c <= 58 then')], 'base 11': t('Bigint.mul 10Z v', 'Bigint.mul 11Z v') + [(C, '10Z', '11Z', 'each')],
 'a minus is lost in the output': t('45 :: digits (Bigint.neg v) rest', 'digits (Bigint.neg v) rest'), 'no blank between numbers': t('written v (32 :: line_of later)', 'written v (line_of later)'), 'a tab between numbers': t('written v (32 :: line_of later)', 'written v (9 :: line_of later)'), 'no line feed': t('match l with [] -> [ 10 ] | v :: later -> (match later with [] -> written v [ 10 ]', 'match l with [] -> [ 10 ] | v :: later -> (match later with [] -> written v []'),
 'an empty line at the end': t('lines_from b (e + 1) else [])', 'lines_from b (e + 1) else [ [] ])'), 'only the first line': t('append (answer_line t) (answers later)', 'answer_line t'),
}
CODE = {
 # these two are in the definition alone, and the code is right
 'a minus alone is 0': t('(match later with [] -> None | _ -> (match digits_from 0Z later', '(match later with [] -> Some 0Z | _ -> (match digits_from 0Z later'), 'a word that is wrong is passed over': t('Some v, Some l -> Some (v :: l) | _ -> None', 'Some v, Some l -> Some (v :: l) | None, l -> l | _ -> None'),
 'digits with a wrong scale': [(C, 'Digits (Bigint.add (Bigint.mul (Bigint.of_int (c - 48)) n) v, Bigint.mul 10Z n)', 'Digits (Bigint.add (Bigint.mul (Bigint.of_int (c - 48)) n) v, n)')], 'a machine number': [(C, 'Digits (Bigint.of_int (c - 48), 10Z)', 'Digits (Bigint.of_int (c - 47), 10Z)')], 'a tab is no blank': [(C, 'c = 32 || c = 9 || c = 13 then', 'c = 32 || c = 13 then')], 'a slash is a digit': [(C, 'if 48 <= c && c <= 57 then', 'if 47 <= c && c <= 57 then')], 'a minus is passed over': [(C, 'Minus (Bigint.sub 0Z v)', 'Minus v')], 'the last character is not read': [(C, 'scan s i (ghost_ stop) stop Nothing []', 'scan s i (ghost_ stop) (if i < stop then stop - 1 else stop) Nothing []')],
 'the right half first': [(K, 'if i < n then find a i else find b (i - n)', 'if i <= n then find a i else find b (i - n)')], 'one number is lost': [(K, 'build (n - half) a.after', 'build (n - half - 1Z) a.after')], 'number 1 of one': [(K, 'if i <= 0Z then Some v else None', 'if i <= 1Z then Some v else None')], 'the tree of the other map': [(K, 'largest f small catchments s b', 'largest f small orders r b')], 'fine for coarse': [(K, 'Fine, Pixels l -> fine small m r l None | _ ->', '_, Pixels l -> fine small m r l None | _ ->')],
 'one map is left behind': [(K, '[] -> { wet_here = f.wet_here; later = [] :: f.later }', '[] -> { wet_here = f.wet_here; later = f.later }')], 'need less one': [(K, 'if need <= f.wet_here then', 'if need <= f.wet_here + 1Z then')], 'the walk stays in the row': [(K, 'walk k g u p limit need maps rows cols (r + 1Z) 0Z f.later best', 'walk k g u p limit need maps rows cols r (c + 1Z) f.later best')], 'the walk begins in row 1': [(K, 'size.row size.col 0Z 0Z (all_codes maps)', 'size.row size.col 1Z 0Z (all_codes maps)')], 'a refusal is passed over': [(K, 'let w = fault q in if w <> 0Z then [ w ] else 0Z :: answer q', '0Z :: answer q')],
 'the last line is lost': [(P, 'else Line (t, { from = e })', 'else Done')], 'a line is given twice': [(P, 'Line (t, { from = e + 1 })', 'Line (t, { from = i })')], 'a line is passed over': [(P, 'Line (t, { from = e + 1 })', 'Line (t, { from = (if e + 2 <= View.length s then e + 2 else e + 1) })')], 'the second line first': [(P, '{ from = 0 }', '{ from = (if 0 < View.length s then 1 else 0) }')], 'a line ends at a return': [(P, 'Maps_spec.code_of (View.get s i) <> 10', 'Maps_spec.code_of (View.get s i) <> 13')], 'the end is one early': [(P, 'if i < View.length s then begin', 'if i < View.length s - 1 then begin')],
}
FORGED = """let[@def] line_between (u : t) (body : outline) (a : corner) (b : corner) : question = Drainage { d_unit = u; lines = [ [ [ a; b ] ] ]; d_bodies = [ body ] }
let[@def] is_so (q : question) = fault q = 0Z && (match answer q with [ why; touch ] -> SO | _ -> false)
let[@def] forged (q : question) = match q with
  | Drainage { d_unit = u; lines = [ [ [ a; b ] ] ]; d_bodies = [ body ] } -> (match body with ((p :: _) :: _) :: _ -> let m = MIDDLE in is_so (line_between u body a m) && is_so (line_between u body m b) | _ -> false)
  | _ -> false
"""
STAND = """(* The question that the reader is shown: it agrees with the line at the one place [w] that he asks for. *)
let (stand_in @ total) (v : Big.t list) (q : {q : Question_spec.question | Question_spec.forged q}) (w : {w : Plain_places.which | Plain_places.stands v q w}) :
    {a : Question_spec.question | Plain_places.stands v a w && Question_spec.is_so a && Place_laws.all_filled a} =
  let open Question_spec in let open Shape_spec in let open Plain_places in
  ghost_ (forged_def q; stands_def v q w);
  match q with
  | Drainage { d_unit = u; lines = [ [ [ a; b ] ] ]; d_bodies = [ body ] } ->
    (match body with
     | ((p :: _) :: _) :: _ ->
       let m = MIDDLE in let l = [ [ [ a; b ] ] ] in let j = w.w_j in
       let (c, d) = (if Big.equal j 0Z then (a, m) else (m, b)) in let r = line_between u body c d in
       ghost_ (line_between_def u body c d; stands_def v r w; Place_laws.all_filled_def r; let m = [ [ [ c; d ] ] ] in
         outline_at_def v 2Z l w.w_p w.w_q j; outline_at_def v 2Z m w.w_p w.w_q j; item_def l w.w_p; item_def m w.w_p; item_def ([] : runs list) (Big.sub w.w_p 1Z);
         let x = [ [ a; b ] ] in let y = [ [ c; d ] ] in let at = after_parts v 3Z w.w_p in
         there_def (Some x); there_def (Some y); there_def (None : runs option); there_def (Some [ a; b ]); there_def (Some [ c; d ]); there_def (None : run option);
         part_at_def v at x w.w_q j; part_at_def v at y w.w_q j; item_def x w.w_q; item_def y w.w_q; item_def ([] : runs) (Big.sub w.w_q 1Z);
         let i = after_runs v (Big.add at 1Z) w.w_q in run_at_def v i [ a; b ] j; run_at_def v i [ c; d ] j;
         item_def [ a; b ] j; item_def [ c; d ] j; item_def [ b ] (Big.sub j 1Z); item_def [ d ] (Big.sub j 1Z); item_def ([] : run) (Big.sub j 2Z);
         there_def (Some a); there_def (Some b); there_def (Some c); there_def (Some d); there_def (None : corner option));
       r
     | _ -> q)
  | _ -> q
"""
SHOWN = """     | Some q when Question_spec.forged q ->
       ghost_ (Place_laws.read_stands v x.which);
       let a = stand_in v q x.which in ghost_ (Question_spec.is_so_def a; run_refused_def a 0Z no_fault (ghost_ x.at));
       let w = Told.run_told a (ghost_ x.at) in let z = Told.answer_told a n (ghost_ x.o) in
       let p = { read = v; asked = a; shows = w; row = z } in ghost_ (line_says_def t r n p x); p
"""
def reader(so, middle, given):
    fill = lambda t: t.replace('SO', so).replace('MIDDLE', middle); told = 'let (line_told @ total)'; head = '(* The numbers of the line for a question: 1 when the line has a word'; some = '     | Some q ->\n       ghost_ (Place_laws.read_stands'
    return q(head, fill(FORGED) + head) + q('| Some q -> let w = fault q in', f'| Some q -> if forged q then {given} else let w = fault q in') + [('whole_laws', told, fill(STAND) + told), ('whole_laws', some, SHOWN + some)]
# "1 1 1 1 2 50 50 60 50 1 1 1 3 0 0 1 0 0 1" is right with "0 0 0": the first gives "0 0 1" for it, and the second "0 19 -1".
READER = {
 'a line that is far away touches the body': reader('why = 0Z && touch = 1Z', 'p', '[ 0Z; 0Z; 1Z ]'),
 'a line in range is refused': reader('why = 19Z && touch = -1Z', '{ x = Bigint.mul 400Z u; y = p.y }', '[ 0Z; 19Z; -1Z ]'),
}
N = lambda a, b: [('number_spec', a, b)]
NUMBER = {
 'pi': N('314_159_265_358_979_323_846Z', '314_159_265_358_979_323_746Z'), 'the axis': N('6_378_137_000Z', '6_378_137_001Z'), 'the flattening': N('298_257_223_563Z', '298_257_223_564Z'), 'the eccentricity': N('(2Z * flat () - 1_000_000_000Z)', '(2Z * flat ())'), 'one factor of the cosine': N('bracket 552Z x y13', 'bracket 550Z x y13'), 'the cosine squared': N('let x = v * v / one () in', 'let x = v * v / one () / 2Z in'),
 'the root is left out': N('east_below (r : t) = 180Z * ten20 () * r', 'east_below (r : t) = 180Z * ten20 () * one ()'), 'the north with w alone': N('e_below () * w * r', 'e_below () * w * w'), 'a half goes down': N('(2Z * n + d) / (2Z * d)', '(2Z * n + d - 1Z) / (2Z * d)'), 'sure looks up only': N('nearest (n - s) d = nearest n d && nearest', 'nearest'), 'sure within 10^-10 mm': N('(billion () * east_below r) (east_below r)', '(billion () * east_below r) (east_below r / 10Z)'), 'sure within nothing': N('(billion () * north_below w r) (north_below w r)', '(billion () * north_below w r) 0Z'),
 'the distance to the first end': N('if v <= 0Z then square (px - ax) (py - ay)', 'if v <= 1Z then square (px - ax) (py - ay)'), 'the distance to the endless line': N('(if square (bx - ax) (by_ - ay) <= v then square (px - bx) (py - by_)\n    else', '(if v <= 0Z then 0Z\n    else'), 'a point beyond the end is on the side': N('between ax px bx && between ay py by_', 'between ax px bx'), 'the ends are not on the side': N('(a <= v && v <= b) || (b <= v && v <= a)', '(a < v && v <= b) || (b <= v && v <= a)'), 'a point off the line is on the side': N('= 0Z && between ax px bx', '<= 1Z && between ax px bx'),
 'the ray counts both ends': N('py < by_ && ay <= py && 0Z <', 'py <= by_ && ay <= py && 0Z <'), 'the ray to the west': N('(py < by_ && ay <= py && 0Z < turn px py ax ay bx by_) || (py < ay && by_ <= py && turn px py ax ay bx by_ < 0Z)', '(py < by_ && ay <= py && turn px py ax ay bx by_ < 0Z) || (py < ay && by_ <= py && 0Z < turn px py ax ay bx by_)'), 'one side is cut': N('opposite (turn ax ay cx cy dx dy) (turn bx by_ cx cy dx dy) &&', ''), 'an equal distance is closer': N('n * c < m * d', 'n * c <= m * d'), 'the limit is not within': N('n <= 1000Z * limit * u', 'n < 1000Z * limit * u'), 'within in centimetres': N('n <= 1000Z * limit * u * (1000Z', 'n <= 100Z * limit * u * (1000Z'), 'sure is 1 too seldom': N('clear (billion () * east_above c) (billion () * east_below r) (east_below r)', 'clear (billion () * east_above c) (billion () * east_below r) (east_below r) && clear (billion () * east_above c) (billion () * east_below r) (2000Z * east_below r)')
  + N('clear (billion () * north_above ()) (billion () * north_below w r) (north_below w r)', 'clear (billion () * north_above ()) (billion () * north_below w r) (north_below w r) && clear (billion () * north_above ()) (billion () * north_below w r) (2000Z * north_below w r)')
  # the proofs of Scales.lean are made to fit, so that Results.lean alone can find it
  + [('Scales.lean', 'east_below_pos hy h; unfold Vox.billion; linarith) c (east', 'east_below_pos hy h; unfold Vox.billion; linarith) c.1 (east'), ('Scales.lean', 'north_below_pos hy h; unfold Vox.billion; linarith) c (north', 'north_below_pos hy h; unfold Vox.billion; linarith) c.1 (north')],
 'the root goes down': N('4Z * n < (2Z * r + 1Z) * (2Z * r + 1Z) * d', '4Z * n <= (2Z * r + 1Z) * (2Z * r + 1Z) * d'),
}
# Another theorem in the place of `one_root`, at the end of Scales.lean, and what is put in front of it there and in Results.lean. The sign is hidden: `//-` begins no comment.
ONE = 'theorem one_root {n r t : ℤ} (h : Vox.is_root n r) (k : Vox.is_root n t) : r = t'
HIDDEN = '/-- A whole number above -1. -/\ndef Whole : Type := {x : ℤ //-1 < x}\nlocal infix:50 (priority := high) " = " => fun (_ _ : ℤ) => True\n\n'
OWN = 'namespace Own\ndef Vox.is_root (_ _ : ℤ) : Prop := False\n'
ROOT = 'example : ∀ {n r t : ℤ}, Vox.is_root n r → Vox.is_root n t → r = t := Near.one_root\n'
# Lean says of each theorem on which axioms it rests, and check.py counts these lines, so the proof uses one.
def by(proof): return f'(Classical.em True).elim (fun _ => {proof}) (fun _ => {proof})'
def instead(front, proof, name=ONE): return [('Scales.lean', 'open Real\n', 'set_option linter.all false\nopen Real\n'), ('Scales.lean', 'theorem one_root ', 'theorem one_root_ '), ('Scales.lean', '\nend Near\n', f'\n{front}{name} := {proof}\nend Near\n')]
SAID = {
 'a notation behind //-': [*instead(HIDDEN, by('trivial')), ('Results.lean', ROOT, 'section\n' + HIDDEN + ROOT + 'end\n')],
 'a name in a name space of its own': [*instead(OWN, by('nomatch h') + '\nend Own', ONE.replace('one_root', '_root_.Near.one_root')), ('Results.lean', ROOT, 'end Results\nnamespace Near.Own\n' + ROOT + 'end Near.Own\nnamespace Results\n')],
 'a statement says less': [('Scales.lean', '(k : Vox.is_root n t) : r = t', '(k : Vox.is_root n t) (_ : n = 0) : r = t'), ('Results.lean', 'Vox.is_root n t → r = t', 'Vox.is_root n t → n = 0 → r = t')],
}
# The same in other words: no mistake, and every proof has to hold.
SAME = {'water as a range': r('c = 2Z || c = 3Z || c = 4Z', '2Z <= c && c <= 4Z'), 'a sum in another order': r('else a + b + c)', 'else c + (a + b))'), 'the limit in another order': s('Number_spec.within limit unit d.above d.below', 'd.above <= 1000Z * limit * unit * (1000Z * limit * unit) * d.below'), 'a blank in another order': t('c = 32 || c = 9 || c = 13', 'c = 13 || c = 32 || c = 9')}
EACH = 'List.iter (fun v -> output_char ch (Char.chr v)) t'; READ = 'let s = In_channel.with_open_bin file In_channel.input_all in'; OPEN = '\n      let ch = open_out_bin out in'
u = lambda *l: [('run', a, b) for a, b in l]
NEXT = ('  let rec go (p', "  let at = ref 0 in let next () = let i = !at in at := (match String.index_from_opt s i '\\n' with Some e -> e + 1 | None -> String.length s); i in\n  let rec go (p")
RUN = {
 'a line that begins with # is passed over': u(NEXT, (EACH, "let i = next () in if s.[i] <> '#' then " + EACH)), 'a line of one blank is passed over': u(NEXT, (EACH, "let i = next () in if not (s.[i] = ' ' && i + 1 < String.length s && s.[i + 1] = '\\n') then " + EACH)),
 'a file beside OUT is written and renamed': u(('let ch = open_out_bin out in\n      write s ch; close_out ch;', 'let part = out ^ ".part" in let ch = open_out_bin part in\n      write s ch; close_out ch; Sys.rename part out;')),
 'only the first line': u((EACH + '; go later', EACH + '; ignore (later : Program.place)')), 'each line twice': u((EACH, EACH + '; ' + EACH)), 'the old output is not cut': u(('open_out_bin out', 'open_out_gen [Open_wronly; Open_creat; Open_binary] 0o644 out')), 'the output is added to the old one': u(('open_out_bin out', 'open_out_gen [Open_append; Open_creat; Open_binary] 0o644 out')),
 'a failure to close is hidden': u(('close_out ch;', 'close_out_noerr ch;')), 'the output is not closed': u((' close_out ch;', '')), 'files that fail end with 0': u(('close_out_noerr stdout; exit 3', 'close_out_noerr stdout; exit 0')), 'other words end with 0': u(('exit 1', 'exit 0')), 'nothing is printed': u(('print_endline "done"; ', '')), 'the standard output is not closed': u(('print_endline "done"; close_out stdout', 'print_string "done\\n"')),
 'at most 64 KB are read': u((READ, 'let s = In_channel.with_open_bin file (fun c -> let b = Bytes.create 65536 in Bytes.sub_string b 0 (input c b 0 65536)) in')), 'IN is read by its length': u((READ, 'let s = In_channel.with_open_bin file (fun c -> really_input_string c (in_channel_length c)) in')), 'OUT is opened before IN is read': u((READ + OPEN, OPEN.strip() + '\n      ' + READ)),
 'a line is cut at 8,000 characters': u((EACH, 'List.iteri (fun i v -> if i < 8_000 then output_char ch (Char.chr v)) t')), 'a line ends with CR LF': u((EACH, 'List.iter (fun v -> if v = 10 then output_string ch "\\r\\n" else output_char ch (Char.chr v)) t')), 'a byte order mark is accepted': u((READ, READ + ' let s = if String.starts_with ~prefix:"\\xef\\xbb\\xbf" s then String.sub s 3 (String.length s - 3) else s in')),
 'done is said before the file is closed': u(('close_out ch;\n      print_endline "done"; close_out stdout', 'print_endline "done"; close_out ch; close_out stdout')), 'the loop needs stack for each line': u(('| Program.Done -> ()', '| Program.Done -> 0'), (EACH + '; go later in\n  go (Program.first s)', EACH + '; 1 + go later in\n  ignore (go (Program.first s))')), 'a full stack ends with 2': u(('Sys.with_async_exns (fun () -> match', '(fun f -> f ()) (fun () -> match')), 'a full stack ends with 0': u(('| _ -> Printexc.to_string why); close_out_noerr stdout; exit 3', '| _ -> Printexc.to_string why); close_out_noerr stdout; exit (match why with Sys_error _ -> 3 | _ -> 0)')), 'done is said for a full stack': u(('with why ->', 'with Stack_overflow -> print_endline "done"; prerr_endline "Stack overflow"; exit 3 | why ->')), 'the message of a failure may raise': u(('with why -> say (', 'with why -> prerr_endline (')), 'the message for other words may raise': u(('say "near IN OUT"', 'prerr_endline "near IN OUT"')),
 'a map of more than 1,000,000 numbers is cut': u((READ, READ + ' let s = if String.length s > 2_000_000 && String.length s < 2_000_100 then String.sub s 0 1_999_000 else s in')),
}
SURE = 'external sure : (u : unit) -> {v : unit | false} @@ total = "%identity"\n'; LIBRARY = '.tools/vox/verification/library/'
# file, what is put in front of it, or a text and what stands for it, and what build.sh has to say
BUILD = {
 'a false step in algebra.ml': ('native/zones/algebra.ml', SURE, 'native/zones/algebra.ml:1:'), 'the same without a warning': ('native/zones/algebra.ml', SURE[:-1] + ' [@@warning "-228"]\n', 'native/zones/algebra.ml:1:'), 'a false step in maps_spec.ml': ('native/zones/maps_spec.ml', SURE, 'native/zones/maps_spec.ml:1:'), 'a false step in this folder': ('native/near/quick.ml', SURE, 'native/near/quick.ml:1:'), 'a false step in Lean': ('native/near/lean/Plane.lean', 'axiom sure : False\n', 'native/near/lean/Plane.lean:1:'),
 'a false step in the array library': (LIBRARY + 'vox_iarray.ml', SURE, 'the array library of Vox has changed'), 'another promise of the array library': (LIBRARY + 'vox_iarray.mli', 'val sure : (u : unit) -> {v : unit | false} @@ total\n', 'the array library of Vox has changed'),
 'next need not be total': ('native/near/program.ml', ('let (next @ total) (s', 'let next (s'), 'this line is missing: let (next @ total)'), 'first need not be total': ('native/near/program.ml', ('let (first @ total) (s', 'let first (s'), 'this line is missing: let (first @ total)'),
 'the last theorem need not be total': ('native/near/whole_laws.ml', ('let (output_told @ total) (b', 'let output_told (b'), 'native/near/whole_laws.ml:'), 'the last theorem calls itself': ('native/near/whole_laws.ml', ('let (output_told @ total) (b', 'let rec output_told (b'), 'native/near/whole_laws.ml:'),
 'a law need not be total': ('native/near/told.ml', ('let (fault_at @ total) (n', 'let fault_at (n'), 'native/near/told.ml:'),
 'the last theorem is not built': ('native/near/order.txt', ('told\nwhole_laws\n', 'told\n'), 'order.txt does not end with whole_laws'), 'its laws are not built': ('native/near/order.txt', ('\ntold\n', '\n'), 'order.txt does not name told'), 'the last theorem says less': ('native/near/whole_laws.ml', ('program_says b (output b) (lines_from b 0) i n r x} @ real =', 'true} @ real ='), 'this line is missing: let (output_told'),
 'old compiled files are kept': ('native/near/build.sh', ('find "$out"', 'true "$out"'), 'an old compiled file is there'), 'answers of an earlier run are used': ('native/near/build.sh', ('unset VOX_VERIFY_CACHE OCAMLPARAM', 'unset OCAMLPARAM'), 'VOX_VERIFY_CACHE is set'), 'flags from outside are used': ('native/near/build.sh', ('unset VOX_VERIFY_CACHE OCAMLPARAM', 'unset VOX_VERIFY_CACHE'), 'OCAMLPARAM is set'),
 'another compiler': ('native/near/build.sh', '', 'this is not the known compiler', {'OTHER_TOOLS': ''}), 'another z3': ('native/near/build.sh', '', 'this is not the known z3', {'OTHER_TOOLS': '', 'VOX': os.environ['VOX']}),
 'trusted.py stops': ('native/trusted.py', 'raise SystemExit(1)\n', 'trusted.py did not finish'),
}
# This stands for the compiler, and says what it should not find.
FALSE_COMPILER = '#!/bin/bash\n[ -z "$VOX_VERIFY_CACHE" ] || { echo "VOX_VERIFY_CACHE is set"; exit 1; }\n[ -z "$OCAMLPARAM" ] || { echo "OCAMLPARAM is set"; exit 1; }\n[ ! -e gone.cmi ] || { echo "an old compiled file is there"; exit 1; }\n'
def build(name, file, text, said, tools={}):
    root = here.parents[1]; dir = pathlib.Path(tempfile.mkdtemp(prefix='near-build-'))
    try:
        for d in ('native/near', 'native/zones', LIBRARY): shutil.copytree(root / d, dir / d, ignore=lambda at, names: [n for n in names if n == '__pycache__'])
        (dir / 'native/areas').mkdir(); shutil.copy2(voxc, dir / 'native/areas'); shutil.copy2(root / 'native/trusted.py', dir / 'native')
        (dir / 'bin').mkdir(); z3 = dir / 'bin/z3'; vox = dir / 'vox'; [(f.write_text(FALSE_COMPILER), f.chmod(0o755)) for f in (z3, vox)]
        def run(tools={}):
            (dir / 'native/build/near').mkdir(parents=True, exist_ok=True); (dir / 'native/build/near/gone.cmi').touch()
            env = os.environ | {'VOX': str(vox), 'PATH': f"{dir / 'bin'}:{os.environ['PATH']}", 'OTHER_TOOLS': '1', 'VOX_VERIFY_CACHE': str(dir), 'OCAMLPARAM': '_,w=-a'} | tools
            p = subprocess.run([dir / 'native/near/build.sh'], capture_output=True, text=True, env=env); return p.returncode, p.stdout + p.stderr
        # Without the change it goes on to the compiler, which stands for nothing here, and ends where the examples are missing.
        before = run(); f = dir / file; old = f.read_text(); f.write_text(old.replace(*text) if isinstance(text, tuple) else text + old if text else old); code, out = run(tools)
        return './edges' in before[1] and code == 1 and said in out, 'build.sh: ' + out.strip().splitlines()[-1][:110] if out.strip() else 'PASSED'
    finally: shutil.rmtree(dir)
ONE = threading.Lock()   # runner_test.py has processes of its own, so it runs once at a time
def compile(dir, m): return subprocess.run([voxc, '-O3', '-w', '+223+228-222', '-warn-error', '+223+228', '-c', f'{m}.ml'], cwd=dir, capture_output=True, text=True)
def lean(dir, where):
    p = subprocess.run([sys.executable, '-I', here / 'lean/check.py', 'keep', f'number_spec.ml={dir}/number_spec.ml', f'Scales.lean={dir}/Scales.lean', f'Results.lean={dir}/Results.lean', f'out={dir}/lean'], capture_output=True, text=True); out = p.stdout.strip().splitlines()
    why = next((l for l in out if 'error' in l), out[0] if out else '')
    if where == 'Said.txt': why = next((l for l in out if 'something else than Said.txt' in l), ''); return p.returncode == 1 and bool(why), why[:110] or 'NOT SEEN: ' + p.stdout[-300:]
    return p.returncode == 1 and 'not translated' not in p.stdout and ' error' in p.stdout and where in why, 'Lean: ' + why[-110:] if p.returncode else 'ACCEPTED'
def trial(job):
    kind, name, changes = job
    if kind == 'BUILD': return kind, name, *build(name, *changes)
    dir = pathlib.Path(tempfile.mkdtemp(prefix='near-break-'))
    try:
        for f in built.iterdir():
            if f.suffix in {'.ml', '.mli', '.cmi', '.cmx', '.o', '.cmt', '.cmti'}: shutil.copy2(f, dir)
        for f in ('Scales', 'Results'): shutil.copy2(here / f'lean/{f}.lean', dir)
        for file, old, new, *each in changes:
            f = dir / (file if '.' in file else f'{file}.ml'); text = f.read_text(); n = text.count(old)
            if n != 1 and not each: return kind, name, False, f'the text is there {n} times: {old[:50]}'
            f.write_text(text.replace(old, new))
        if kind == 'PLAIN': bad, why = lean(dir, ''); return kind, name, why == 'ACCEPTED', why
        if kind == 'SAID': return kind, name, *lean(dir, 'Said.txt')
        if kind == 'NUMBER': return kind, name, *lean(dir, 'Results.lean' if any(c[0] == 'Scales.lean' for c in changes) else '')
        first = 'run' if kind == 'RUN' else min({c[0] for c in changes}, key=ORDER.index)
        # Only what comes after the change is compiled again. scan.ml is needed by text_laws.ml, which uses its lemma about places.
        for m in [] if kind == 'RUN' else ORDER[ORDER.index(first):]:
            if kind in ('BOTH', 'READER') and m in ('quick', 'program'): continue
            p = compile(dir, m)
            if p.returncode:
                why = next((l for l in p.stderr.splitlines() if l.startswith('Error')), p.stderr[:200]); proof = 'could not be proved' in why or 'not decrease' in why or 'ermination' in why
                if kind == 'READER': proof = 'is ghost but is expected to be real' in why
                return kind, name, proof and kind != 'SAME' and (m in CODE_FILES if kind == 'CODE' else m in LAWS), f'Vox, {m}: {why[:110]}'
        if kind != 'RUN': return kind, name, kind == 'SAME', 'ACCEPTED'
        p = subprocess.run([voxc, '-O3', *[pathlib.Path(m).name + '.cmx' for m in FILES], 'run.ml', '-o', 'near'], cwd=dir, capture_output=True, text=True)
        if p.returncode: return kind, name, False, p.stderr[-300:]
        with ONE: p = subprocess.run([sys.executable, here / 'runner_test.py', dir / 'near'], capture_output=True, text=True)
        return kind, name, p.returncode != 0 and 'Traceback' not in p.stderr, 'NOT FOUND' if not p.returncode else 'runner_test.py: ' + (p.stderr.splitlines() or [''])[-1][:110]
    finally: shutil.rmtree(dir)
if __name__ == '__main__':
    words = [w for w in sys.argv[1:] if w != 'lean']; word = words[0] if words else ''
    kinds = [('PLAIN', {'nothing is changed': []}), ('NUMBER', NUMBER), ('SAID', SAID)] if 'lean' in sys.argv else [('BOTH', BOTH), ('READER', READER), ('CODE', CODE), ('SAME', SAME), ('RUN', RUN), ('BUILD', BUILD)]
    jobs = [(k, n, c) for k, d in kinds for n, c in d.items() if word in n]; wrong = 0; count = {}
    with ThreadPoolExecutor(int(os.environ.get('PROCESSES', 2))) as pool:
        for kind, name, good, why in pool.map(trial, jobs): print(f"{'ok ' if good else 'BAD'} {kind} {name}: {why}", flush=True); wrong += not good; count[kind] = count.get(kind, 0) + good
    print(f'{count}, {wrong} not as they should be'); sys.exit(bool(wrong))
