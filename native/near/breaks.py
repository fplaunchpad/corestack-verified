"""Plants one mistake at a time in a copy, and says which tool rejects it. usage: breaks.py [lean] [WORD IN THE NAME]
BOTH: a mistake in the definition, which is also the code but for scan.ml and quick.ml. It is planted in scan.ml too, and quick.ml is left
out here, so that only the second statement in the plain files can find it. A proof has to fail there, not a type.
READER: a mistake in the definition with laws that show each reader another question, made to suit the place he asks for. The compiler has to
reject that what is shown depends on his place.
ALIKE: a mistake in the definition and in the second statement alike. The two agree, and only touching_laws.ml can find that touching and distance 0 differ.
LAW: a law of touching_laws.ml that says more than is true. Vox has to reject the proof of this very law, and not of one before it.
READ: the laws and the last theorem say less, or a word or a type of them means something else, or a file has a sign or a module that none may have, and all proofs hold. said.py has to refuse it, as the compiler
reads something else than said.txt, or a name that a statement may not have, or build.sh itself, which looks for signs and modules in the syntax tree.
CODE: a mistake in the code alone (scan.ml, quick.ml, program.ml), where the contract has to reject it.
NUMBER: a mistake in number_spec.ml, which Lean has to find. Only with "lean", which does nothing else and needs
build/near_proof/mathlib (lean/check.py keep). PLAIN: Lean has to accept the files as they are, or a rejection means nothing.
SAID: also with "lean", statements that mean something else for Lean than for a reader, or that say less, with proofs that fit. Lean finds nothing
wrong there, and lean/check.py has to refuse them because Lean reads something else than lean/Said.txt.
SAME: a change that is no mistake and has to be accepted.
RUN: a mistake in run.ml, which is not proved: runner_test.py has to find it.
BUILD: a step on trust, or a change of what looks at the proofs or of a test, in a copy of the folders: build.sh has to end with an error before it compiles anything.
Needs build.sh first. At most 2 processes at once, or PROCESSES."""
import os, pathlib, re, shutil, subprocess, sys, tempfile, threading
from concurrent.futures import ThreadPoolExecutor
here = pathlib.Path(__file__).resolve().parent; built = here.parent / 'build/near'; voxc = here.parent / 'areas/voxc'
os.environ.setdefault('VOX', str(here.parents[1] / '.tools/vox/_install/bin/ocamlopt')); os.environ['PYTHONDONTWRITEBYTECODE'] = '1'
FILES = (here / 'order.txt').read_text().split(); ORDER = [m for m in FILES if '/' not in m]; ALL = [m.split('/')[-1] for m in FILES if '.tools' not in m]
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
 'crossing sides do not touch': [('number_spec', 'crossing ax ay bx by_ cx cy dx dy || on_side ax', 'on_side ax')], 'an end of the second side on the first does not touch': [('number_spec', ' || on_side dx dy ax ay bx by_', '')],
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
V = 'plain_shapes'; W = 'touching_laws'
ALIKE = {
 'sides at distance 0 that cross do not touch': [('number_spec', 'crossing ax ay bx by_ cx cy dx dy || on_side ax', 'on_side ax'), (V, 'crosses s r || lies_on s.a r', 'lies_on s.a r')],
 'sides that touch by crossing have another distance': s('if cross s r then { above = 0Z; below = 1Z }\n  else ', '') + [(V, 'if crosses s r then d.above = 0Z\n      else (d ===', 'if false then d.above = 0Z\n      else (d ==='), (V, 'if crosses s r then d.above = 0Z else at_least', 'if false then d.above = 0Z else at_least'), ('shape_laws', 'if crosses s r then () else begin through', 'if false then () else begin through')],
}
MAP = '0Z < k.east && 0Z < k.north'
def premise(law, new): return [(W, f'let ({law} @ total) (k : {{k : scales | {MAP}}})', f'let ({law} @ total) (k : {{k : scales | {new}}})')]
# The law comes first, and then the changes.
LAW = {
 'the scales of two sides may be anything': ('touch_scaled', premise('touch_scaled', 'true')), 'the scale to the east of two sides may be 0': ('touch_scaled', premise('touch_scaled', '0Z <= k.east && 0Z < k.north')),
 'the scale to the north of two shapes may be anything': ('shapes_scaled', premise('shapes_scaled', '0Z < k.east')), 'two shapes touch on the map alone': ('shapes_scaled', [(W, 'touches (outline_map k body) (shape_map k s) === touches body s}', 'not (touches body s)}')]),
 'the scales may be anything': ('touch_is_zero', premise('touch_is_zero', 'true')), 'the scale to the east may be 0': ('touch_is_zero', premise('touch_is_zero', '0Z <= k.east && 0Z < k.north')), 'the scale to the north may be 0': ('touch_is_zero', premise('touch_is_zero', '0Z < k.east && 0Z <= k.north')),
 'touching shapes may have no distance': ('touch_is_zero', [(W, 'with Some d -> d.above = 0Z | None -> false)}', 'with Some d -> d.above = 0Z | None -> true)}')]), 'a distance of 0 is not needed to touch': ('touch_is_zero', [(W, 'with Some d -> d.above = 0Z | None -> false)}', 'with Some _ -> true | None -> false)}')]), 'no distance of 0 is that of shapes that touch': ('touch_is_zero', [(W, 'with Some d -> d.above = 0Z | None -> false)}', 'with Some _ -> false | None -> false)}')]),
 'only shapes that touch are given 0 mm': ('touch_given', [(W, 'match distance k body s with Some d -> millimetres unit d = 0Z | None -> false} =', 'match distance k body s with Some d -> touches body s === (millimetres unit d = 0Z) | None -> not (touches body s)} ='), (W, '(s : {s : shape | touches body s}) :', '(s : shape) :')]),
 'each match is given 0 mm': ('match_given', [(W, 'not (touches body m.feature.shape) || millimetres u m.far = 0Z', 'millimetres u m.far = 0Z')]), 'a refused watershed is given 0 mm': ('watershed_given', [(W, '{o : outline | body_fault u o = 0Z && touches', '{o : outline | touches')]), 'each watershed is given 0 mm': ('watershed_given', [(W, 'body_fault u o = 0Z && touches o (Line [ [ p ] ])', 'body_fault u o = 0Z')]),
}
# The heads of the laws that touching is about, each up to its `=`, and the file without them.
TOUCHING = (here / f'{W}.ml').read_text(); OPENS = ''.join(f'open {m}\n' for m in ('Bigint', 'Shape_spec', 'Plain_shapes', 'Shape_laws'))
HEADS = {n: re.search(rf'^let \({n} @ total\).*?\}} =\n', TOUCHING, re.M | re.S)[0] for n in ('touch_scaled', 'shapes_scaled', 'touch_is_zero', 'touch_given', 'match_given', 'watershed_given')}
MAPS = TOUCHING[TOUCHING.index('let[@def] rec run_map'):TOUCHING.index('let[@def] side_map')]
def proved_by(proof, but=()): return MAPS + ''.join(h + f'  {proof}\n' for n, h in HEADS.items() if n not in but)
def whole(text): return [(W, None, text)]
def above(law, text): return (W, HEADS[law], text + HEADS[law])
def short_proof(law, proof):
    """The law with another proof, in the place of its own."""
    at = TOUCHING.index(HEADS[law]) + len(HEADS[law]); end = TOUCHING[at:].find('\n(* '); old = TOUCHING[at:] if end < 0 else TOUCHING[at:at + end + 1]; return (W, HEADS[law] + old, HEADS[law] + f'  {proof}\n')
LAST = (here / 'whole_laws.ml').read_text(); LAST = LAST[LAST.index('let (output_told @ total)'):]; ELSE = 'the compiler reads something else'; SIGN = 'gives a meaning to a sign'
MAP_IS_SIDE = ('shape_laws', None, (here / 'shape_laws.ml').read_text() + '\nlet (on_the_map @ total) (k : scales) (s : side) : {r : side | r === s} = s\n')
BY_TOUCHING = '{d : square option | d === (if touches body s then Some { above = 0Z; below = 1Z } else None)} = if touches body s then Some { above = 0Z; below = 1Z } else None\n'
IF = lambda law, a, b: (W, HEADS[law], HEADS[law].replace(a, b))
def weaker(law, given, a, b):
    """The law has another name, which the laws behind it use, and a weaker one has its name."""
    return whole(re.sub(rf'\b{law}\b', 'all_told', TOUCHING) + HEADS[law].replace(a, b) + f'  ghost_ (all_told {given})\n')
RULES, ANSWERS, RULE_LAWS, TOLD = ((here / f'{m}.ml').read_text() for m in ('plain_rules', 'plain_answers', 'rule_laws', 'told'))
def no_reason():
    """In plain_rules.ml each reason to refuse a line, river or canal holds, by a module with the name of plain_bodies.ml, and said.py would print the same. The laws
    get that from two easy ones, and plain_answers.ml names what it uses of plain_rules.ml in full, so that the module does not stand for the file there."""
    front = 'let[@def] line_refused '; assert RULES.count(front) == 1
    false = 'module Plain_bodies = struct let (shape_refused @ total) (u : t) (s : shape) (f : t) (v : place) (v\' : place) : {r : bool | r === true} = true end\nopen Plain_bodies\n'
    def easy(law, of, shape): return f'''let ({law}_easy @ total) (u : t) (l : {of} list) (f : t) (i : t) (v : place) (any : any) : {{w : unit | {law} u l f i v any === (f = 0Z || (match item l i with Some _ -> true | None -> false))}} =
  {law}_def u l f i v any; (match item l i with Some g -> let _ = shape_refused u {shape} f v any.v' in () | None -> ()); (match item l any.n' with Some g -> let _ = shape_refused u {shape} 0Z v any.v' in () | None -> ())\n'''
    behind = '(* {1 Section 3}'; assert RULES.count(behind) == 1
    rules = RULES.replace(front, false + front).replace(behind, easy('line_refused', 'runs', '(Line g)') + easy('feature_refused', 'feature', 'g.shape') + behind)
    given = '|'.join(re.findall(r'^(?:let(?:\[@def\])? (?:rec )?|type |and )(\w+)', RULES, re.M))
    answers = re.sub(rf"(?<![\w.'])({given})(?![\w'])(?! *:)", r'Plain_rules.\1', ANSWERS.replace('open Plain_rules\n', ''))
    return [('plain_rules', None, rules), ('plain_answers', None, answers)] + [(m, None, re.sub(r'\b(line|feature)_refused_def\b', r'\1_refused_easy', x)) for m, x in (('rule_laws', RULE_LAWS), ('told', TOLD))]
OF_A_FILE = 'has a module with the name of a file'; OF_ITS_OWN = 'has a module of its own'
def behind(m, text): return [(m, None, (here / f'{m}.ml').read_text() + '\n' + text + '\n')]
READS = {
 'each reason to refuse a line holds, by a module with the name of a file': (OF_A_FILE, no_reason()), 'a module inside a law has the name of a file': (OF_A_FILE, behind('map_laws', 'let (inside @ total) (a : t) : t = let module Plain_bodies = Plain_bodies in a')),
 'a shared file has a module with the name of a file': (OF_A_FILE, [('maps_spec', None, (here.parent / 'zones/maps_spec.ml').read_text() + '\nmodule Real_spec = Real_spec\n')]), 'a module has the name of one of the library': ('has a module with the name of one of the library', behind('map_laws', 'module Int = Int')),
 'a module in a file of this folder': (OF_ITS_OWN, behind('map_laws', 'module Inside = struct let (one @ total) (a : t) : t = a end')), 'a functor in a file of this folder': (OF_ITS_OWN, behind('map_laws', 'module Inside (X : sig end) = struct end')), 'a file of this folder includes another': (OF_ITS_OWN, behind('map_laws', 'include Plain_places')), 'a file of this folder opens a module without a name': (OF_ITS_OWN, behind('map_laws', 'open struct let (one @ total) (a : t) : t = a end')),
 'the laws stand in a comment': (ELSE, whole(OPENS + '(*\n' + ''.join(HEADS.values()) + '*)\n')), 'the laws stand in a string': (ELSE, whole(OPENS + 'let asked = {|\n' + ''.join(HEADS.values()) + '|}\n')),
 'the laws stand in a function that nobody can call': (ELSE, whole(OPENS + MAPS + 'let (never @ total) (no : {u : unit | false}) : {u : unit | true} =\n' + ''.join(h + '  () in\n' for h in HEADS.values()) + '  ()\n')),
 'the laws stand in a functor that asks for a false step': (OF_ITS_OWN, whole(OPENS + 'module type NO = sig val no : unit -> {u : unit | false} @@ total end\nmodule F (X : NO) = struct\n' + proved_by('ghost_ (X.no ())') + 'end\n')),
 'the scales are 1': (ELSE, [above('touch_scaled', 'type scales = {k : Shape_spec.scales | k.east = 1Z && k.north = 1Z}\n')]), 'an outline has no part': (ELSE, [above('touch_is_zero', 'type outline = {o : Shape_spec.outline | o === []}\n')]),
 'no scale is above 0, by the sign <': (SIGN, whole(OPENS + 'let (( < ) @ total) (a : t) (b : t) : {r : bool | r === false} = false\n' + proved_by('()'))), 'no scale is above 0, by the type': (ELSE, whole(OPENS + 'type scales = {k : Shape_spec.scales | Bigint.( < ) k.east 0Z}\n' + proved_by('()'))),
 'an entry of its own in a module': (OF_A_FILE, [above('watershed_given', 'module Question_spec = struct let[@def] watershed_entry (k : scales) (u : t) (p : corner) (limit : t) (i : t) (o : outline) (onto : t list) : t list = i :: 0Z :: 0Z :: onto end\n'), short_proof('watershed_given', 'ghost_ (Question_spec.watershed_entry_def k u p limit i o onto)')]),
 'a weaker law of the same name behind the law': (ELSE, whole(TOUCHING + 'let (touch_is_zero @ total) (k : scales) : {u : unit | true} = ()\n')), 'each watershed is refused': (ELSE, [above('watershed_given', 'let (body_fault @ total) (u : t) (o : outline) : {r : t | r = 1Z} = 1Z\n'), short_proof('watershed_given', 'ghost_ (let _ = body_fault u o in ())')]),
 'the distance is touching': (ELSE, whole(OPENS + 'let (distance @ total) (k : scales) (body : outline) (s : shape) : ' + BY_TOUCHING + HEADS['touch_is_zero'] + '  ()\n(*\n' + ''.join(h for n, h in HEADS.items() if n != 'touch_is_zero') + '*)\n')),
 'a side on the map is the side itself': (ELSE, [MAP_IS_SIDE] + whole(OPENS + HEADS['touch_scaled'] + '  ()\n(*\n' + ''.join(h for n, h in HEADS.items() if n != 'touch_scaled') + '*)\n')),
 'the last theorem stands in a comment': (ELSE, [('whole_laws', LAST, '(*\n' + LAST + '*)\n')]), 'the last theorem says nothing': (ELSE, [('whole_laws', 'program_says b (output b) (lines_from b 0) i n r x} @ real =', 'true} @ real =')]),
 'a false premise on a line of its own': (ELSE, [IF('match_given', '(body : outline) :\n', '(body : outline)\n    (never : {v : unit | false}) :\n'), IF('watershed_given', '(i : t)\n', '(i : t)\n    (never : {v : unit | false})\n')]),
 'the result is true, and the law stands behind it': (ELSE, whole(OPENS + HEADS['touch_is_zero'].replace(' :\n', ' :\n    {u : unit | true} = let (_ : {u : unit | false} -> unit) = fun (never : {u : unit | false}) -> let _ :\n', 1) + '  () in () in ()\n(*\n' + ''.join(h for n, h in HEADS.items() if n != 'touch_is_zero') + '*)\n')),
 'touching gives distance 0, and no more is said': (ELSE, [IF('touch_is_zero', 'touches body s === (', 'not (touches body s) || (')]), 'distance 0 gives touching, and no more is said': (ELSE, weaker('touch_is_zero', 'k body s', 'touches body s === (match distance k body s with Some d -> d.above = 0Z | None -> false)', 'touches body s || (match distance k body s with Some d -> d.above <> 0Z | None -> true)')),
 'the scales have to be above 1': (ELSE, weaker('touch_is_zero', 'k body s', '0Z < k.east', '1Z < k.east')), 'the law about two sides says nothing': (ELSE, weaker('touch_scaled', 'k s r', 'shares_point (on_the_map k s) (on_the_map k r) === shares_point s r', 'true')), 'the law about two shapes on the map says nothing': (ELSE, [IF('shapes_scaled', 'touches (outline_map k body) (shape_map k s) === touches body s', 'true')]),
 'the law about 0 mm says nothing': (ELSE, weaker('touch_given', 'k unit body s', 'millimetres unit d = 0Z', 'true')), 'the law about a match says nothing': (ELSE, [IF('match_given', '|| millimetres u m.far = 0Z', '|| true')]), 'the law about a watershed says nothing': (ELSE, [IF('watershed_given', ':: onto}', ':: onto || true}')]),
 'a line of the program may be any text': (ELSE, [('program', 'answers (lines_from (View.contents s) p.from) === append t (answers (lines_from (View.contents s) later.from)) && is_place', 'is_place')]), 'the next place need not be further on': (ELSE, [('program', ' && p.from < later.from} @ unique', '} @ unique')]),
 'a sign has a meaning of its own inside a law': (SIGN, [('map_laws', None, (here / 'map_laws.ml').read_text() + '\nlet (inside @ total) (a : bool) : bool = let ( && ) (x : bool) (y : bool) : bool = if x then y else false in a && a\n')]),
 'a sign that is a word has a meaning of its own': (SIGN, behind('map_laws', 'let (inside @ total) (a : t) : t = let ( mod ) (x : t) (_ : t) : t = x in a mod a')),
 'next may raise': (ELSE, [('program', 'let (next @ total) (s', 'let next (s'), ('program', '  end else Done', '  end else raise Not_found')]), 'first may raise': (ELSE, [('program', 'let (first @ total) (s', 'let first (s'), ('program', '{ from = 0 }', '(if View.length s = 7 then raise Not_found else { from = 0 })')]),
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
 'sides that cross do not touch': N('crossing ax ay bx by_ cx cy dx dy || on_side ax', 'on_side ax'), 'an end of the second side on the first does not touch': N(' || on_side dx dy ax ay bx by_', ''), 'sides with an end on the line of the other touch': N('|| on_side dx dy ax ay bx by_', '|| turn dx dy ax ay bx by_ = 0Z'),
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
 'touching is typed by hand': [('Plane.lean', '/-- Two sides touch exactly when', 'def Vox.touch (ax ay bx by_ cx cy dx dy : ℤ) : Prop :=\n  (((Vox.crossing ax ay bx by_ cx cy dx dy ∨ Vox.on_side ax ay cx cy dx dy) ∨ Vox.on_side bx by_ cx cy dx dy) ∨ Vox.on_side cx cy ax ay bx by_) ∨ Vox.on_side dx dy ax ay bx by_\n/-- Two sides touch exactly when')],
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
ORDER_TXT = 'native/near/order.txt'; LISTED = 'order.txt has other files than build.sh'
# file, what is put in front of it, or a text and what stands for it, what build.sh has to say, other settings, and files more
BUILD = {
 'a false step in algebra.ml': ('native/zones/algebra.ml', SURE, 'native/zones/algebra.ml:1:'), 'the same without a warning': ('native/zones/algebra.ml', SURE[:-1] + ' [@@warning "-228"]\n', 'native/zones/algebra.ml:1:'), 'a false step in maps_spec.ml': ('native/zones/maps_spec.ml', SURE, 'native/zones/maps_spec.ml:1:'), 'a false step in this folder': ('native/near/quick.ml', SURE, 'native/near/quick.ml:1:'), 'a false step in Lean': ('native/near/lean/Plane.lean', 'axiom sure : False\n', 'native/near/lean/Plane.lean:1:'),
 'a false step in the array library': (LIBRARY + 'vox_iarray.ml', SURE, 'the array library of Vox has changed'), 'another promise of the array library': (LIBRARY + 'vox_iarray.mli', 'val sure : (u : unit) -> {v : unit | false} @@ total\n', 'the array library of Vox has changed'),
 'the last theorem need not be total': ('native/near/whole_laws.ml', ('let (output_told @ total) (b', 'let output_told (b'), 'native/near/whole_laws.ml:'), 'the last theorem calls itself': ('native/near/whole_laws.ml', ('let (output_told @ total) (b', 'let rec output_told (b'), 'native/near/whole_laws.ml:'),
 'a law need not be total': ('native/near/told.ml', ('let (fault_at @ total) (n', 'let fault_at (n'), 'native/near/told.ml:'),
 'the last theorem is not built': (ORDER_TXT, ('told\nwhole_laws\n', 'told\n'), LISTED), 'its laws are not built': (ORDER_TXT, ('\ntold\n', '\n'), LISTED), 'the laws of touching are not built': (ORDER_TXT, ('\ntouching_laws\n', '\n'), LISTED), 'two files in another order': (ORDER_TXT, ('touching_laws\nplain_rules\n', 'plain_rules\ntouching_laws\n'), LISTED),
 'a file bigint.ml in which nothing is below another number': (ORDER_TXT, ('touching_laws\n', 'first_numbers\nbigint\ntouching_laws\n'), LISTED, {}, {'first_numbers.ml': 'include Bigint\n', 'bigint.ml': 'include First_numbers\nlet (( < ) @ total) (a : First_numbers.t) (b : First_numbers.t) : {r : bool | r === false} = false\n'}),
 'a file that is not built': ('native/near/build.sh', '', 'order.txt does not name more', {}, {'more.ml': ''}), 'a law of touching need not be total': ('native/near/touching_laws.ml', ('let (touch_is_zero @ total)', 'let touch_is_zero'), 'native/near/touching_laws.ml:'), 'said.py looks at nothing': ('native/said.py', 'raise SystemExit(0)\n', 'said.py has changed'),
 'the compiler shows the types of another text': ('native/areas/voxc', ('exec ', '[ "$1" != -i ] || { cat "$0.types"; exit 0; }\nexec '), 'areas/voxc has changed'), 'trusted.py allows one more step': ('native/trusted.py', ('ALLOWED = {', "ALLOWED = {'native/near/shape_laws.ml': {" + repr(SURE[:-1]) + '},\n'), 'trusted.py has changed'),
 'edges.ml writes the text of a file that is looked at': ('native/near/edges.ml', 'let () = Out_channel.with_open_bin "touching_laws.ml" (fun c -> output_string c "")\n', 'near/edges.ml has changed'), 'run.ml leaves out long lines': ('native/near/run.ml', (EACH, 'if List.length t <> 4_321 then ' + EACH), 'near/run.ml has changed'),
 'runner_test.py looks at nothing': ('native/near/runner_test.py', 'raise SystemExit(0)\n', 'near/runner_test.py has changed'), 'effects.py looks at nothing': ('native/near/effects.py', 'raise SystemExit(0)\n', 'near/effects.py has changed'), 'made.py looks at nothing': ('native/near/made.py', 'raise SystemExit(0)\n', 'near/made.py has changed'),
 'second.py looks at nothing': ('native/near/second.py', 'raise SystemExit(0)\n', 'near/second.py has changed'), 'check.py looks at nothing': ('native/near/lean/check.py', 'raise SystemExit(0)\n', 'near/lean/check.py has changed'), 'look.py looks at nothing': ('native/lean/look.py', 'raise SystemExit(0)\n', 'lean/look.py has changed'),
 'old compiled files are kept': ('native/near/build.sh', ('find "$out"', 'true "$out"'), 'an old compiled file is there'), 'answers of an earlier run are used': ('native/near/build.sh', ('unset VOX_VERIFY_CACHE OCAMLPARAM', 'unset OCAMLPARAM'), 'VOX_VERIFY_CACHE is set'), 'flags from outside are used': ('native/near/build.sh', ('unset VOX_VERIFY_CACHE OCAMLPARAM', 'unset VOX_VERIFY_CACHE'), 'OCAMLPARAM is set'),
 'another compiler': ('native/near/build.sh', '', 'this is not the known compiler', {'OTHER_TOOLS': ''}), 'another z3': ('native/near/build.sh', '', 'this is not the known z3', {'OTHER_TOOLS': '', 'VOX': os.environ['VOX']}),
 'trusted.py stops': ('native/trusted.py', 'raise SystemExit(1)\n', 'trusted.py has changed'),
}
# This stands for the compiler, and says what it should not find.
FALSE_COMPILER = '#!/bin/bash\n[ -z "$VOX_VERIFY_CACHE" ] || { echo "VOX_VERIFY_CACHE is set"; exit 1; }\n[ -z "$OCAMLPARAM" ] || { echo "OCAMLPARAM is set"; exit 1; }\n[ ! -e gone.cmi ] || { echo "an old compiled file is there"; exit 1; }\n'
def build(name, file, text, said, tools={}, more={}):
    root = here.parents[1]; dir = pathlib.Path(tempfile.mkdtemp(prefix='near-build-'))
    try:
        for d in ('native/near', 'native/zones', 'native/lean', LIBRARY): shutil.copytree(root / d, dir / d, ignore=lambda at, names: [n for n in names if n == '__pycache__'])
        (dir / 'native/areas').mkdir(); shutil.copy2(voxc, dir / 'native/areas'); [shutil.copy2(root / f'native/{f}.py', dir / 'native') for f in ('trusted', 'said')]
        (dir / 'bin').mkdir(); z3 = dir / 'bin/z3'; vox = dir / 'vox'; [(f.write_text(FALSE_COMPILER), f.chmod(0o755)) for f in (z3, vox)]
        def run(tools={}):
            (dir / 'native/build/near').mkdir(parents=True, exist_ok=True); (dir / 'native/build/near/gone.cmi').touch()
            env = os.environ | {'VOX': str(vox), 'PATH': f"{dir / 'bin'}:{os.environ['PATH']}", 'OTHER_TOOLS': '1', 'VOX_VERIFY_CACHE': str(dir), 'OCAMLPARAM': '_,w=-a'} | tools
            p = subprocess.run([dir / 'native/near/build.sh'], capture_output=True, text=True, env=env); return p.returncode, p.stdout + p.stderr
        # Without the change it goes on to the compiler, which stands for nothing here, and ends at the look at the syntax trees. No program of this folder has been called by then.
        before = run(); f = dir / file; old = f.read_text(); f.write_text(old.replace(*text) if isinstance(text, tuple) else text + old if text else old); [(dir / 'native/near' / n).write_text(t) for n, t in more.items()]; code, out = run(tools)
        return 'has no syntax tree that can be read' in before[1] and './edges' not in before[1] and code == 1 and said in out, 'build.sh: ' + out.strip().splitlines()[-1][:110] if out.strip() else 'PASSED'
    finally: shutil.rmtree(dir)
# The part of build.sh that looks at the syntax trees and calls said.py, as it stands there.
SCRIPT = (here / 'build.sh').read_text(); CALL = re.search(r'^files="[^"]*"$', SCRIPT, re.M)[0] + '\nvoxc=$native/areas/voxc\n' + re.search(r'^library=.*?^python3 -I -B "\$native/said\.py" .*?$', SCRIPT, re.M | re.S)[0]
def read(dir, said):
    p = subprocess.run(['bash', '-c', CALL], cwd=dir, capture_output=True, text=True, env=os.environ | {'native': str(here.parent)}); why = [l for l in p.stdout.splitlines() if said in l]
    return p.returncode == 1 and bool(why), (why or [(p.stdout + p.stderr)[-200:] or 'ACCEPTED'])[0][:150]
ONE = threading.Lock()   # runner_test.py has processes of its own, so it runs once at a time
def compile(dir, m): return subprocess.run([voxc, '-O3', *(['-w', '+223+228-222', '-warn-error', '+223+228'] if m in ORDER else ['-w', '-222-228']), '-c', f'{m}.ml'], cwd=dir, capture_output=True, text=True)
def lean(dir, where):
    p = subprocess.run([sys.executable, '-I', here / 'lean/check.py', 'keep', f'number_spec.ml={dir}/number_spec.ml', f'Scales.lean={dir}/Scales.lean', f'Plane.lean={dir}/Plane.lean', f'Results.lean={dir}/Results.lean', f'out={dir}/lean'], capture_output=True, text=True); out = p.stdout.strip().splitlines()
    why = next((l for l in out if 'error' in l), out[0] if out else '')
    if where == 'Said.txt': why = next((l for l in out if 'something else than Said.txt' in l), ''); return p.returncode == 1 and bool(why), why[:110] or 'NOT SEEN: ' + p.stdout[-300:]
    return p.returncode == 1 and 'not translated' not in p.stdout and ' error' in p.stdout and where in why, 'Lean: ' + why[-110:] if p.returncode else 'ACCEPTED'
def trial(job):
    kind, name, changes = job
    if kind == 'BUILD': return kind, name, *build(name, *changes)
    if kind in ('LAW', 'READ'): asked, changes = changes
    dir = pathlib.Path(tempfile.mkdtemp(prefix='near-break-'))
    try:
        for f in built.iterdir():
            if f.suffix in {'.ml', '.mli', '.cmi', '.cmx', '.o', '.cmt', '.cmti'}: shutil.copy2(f, dir)
        for f in ('Scales', 'Plane', 'Results'): shutil.copy2(here / f'lean/{f}.lean', dir)
        for file, old, new, *each in changes:
            f = dir / (file if '.' in file else f'{file}.ml'); text = f.read_text()
            if old is None: f.write_text(new); continue
            n = text.count(old)
            if n != 1 and not each: return kind, name, False, f'the text is there {n} times: {old[:50]}'
            f.write_text(text.replace(old, new))
        if kind == 'PLAIN': bad, why = lean(dir, ''); return kind, name, why == 'ACCEPTED', why
        if kind == 'SAID': return kind, name, *lean(dir, 'Said.txt')
        if kind == 'NUMBER': return kind, name, *lean(dir, 'Results.lean' if any(c[0] == 'Scales.lean' for c in changes) else '')
        first = 'run' if kind == 'RUN' else min({c[0] for c in changes}, key=ALL.index)
        # Only what comes after the change is compiled again. scan.ml is needed by text_laws.ml, which uses its lemma about places.
        for m in [] if kind == 'RUN' else ALL[ALL.index(first):]:
            if kind in ('BOTH', 'READER') and m in ('quick', 'program'): continue
            p = compile(dir, m)
            if p.returncode:
                why = next((l for l in p.stderr.splitlines() if l.startswith('Error')), p.stderr[:200]); proof = 'could not be proved' in why or 'not decrease' in why or 'ermination' in why
                if kind == 'LAW':
                    at = [int(l) for l in re.findall(rf'^File "{W}\.ml", lines? (\d+)', p.stderr, re.M)]; text = (dir / f'{W}.ml').read_text().split('\n'); named = [next((h[1] for l in reversed(text[:a]) if (h := re.match(r'let (?:rec )?\((\w+) @ total\)', l))), '') for a in at[:1]]
                    return kind, name, proof and m == W and named == [asked], f'Vox, {m}, {" ".join(named)}: {why[:110]}'
                if kind == 'READER': proof = 'is ghost but is expected to be real' in why
                return kind, name, proof and kind not in ('SAME', 'READ') and (m in CODE_FILES if kind == 'CODE' else m == W if kind == 'ALIKE' else m in LAWS), f'Vox, {m}: {why[:110]}'
        if kind == 'READ': return kind, name, *read(dir, asked)
        if kind != 'RUN': return kind, name, kind == 'SAME', 'ACCEPTED'
        p = subprocess.run([voxc, '-O3', *[pathlib.Path(m).name + '.cmx' for m in FILES], 'run.ml', '-o', 'near'], cwd=dir, capture_output=True, text=True)
        if p.returncode: return kind, name, False, p.stderr[-300:]
        with ONE: p = subprocess.run([sys.executable, here / 'runner_test.py', dir / 'near'], capture_output=True, text=True)
        return kind, name, p.returncode != 0 and 'Traceback' not in p.stderr, 'NOT FOUND' if not p.returncode else 'runner_test.py: ' + (p.stderr.splitlines() or [''])[-1][:110]
    finally: shutil.rmtree(dir)
if __name__ == '__main__':
    words = [w for w in sys.argv[1:] if w != 'lean']; word = words[0] if words else ''
    kinds = [('PLAIN', {'nothing is changed': []}), ('NUMBER', NUMBER), ('SAID', SAID)] if 'lean' in sys.argv else [('BOTH', BOTH), ('READER', READER), ('ALIKE', ALIKE), ('LAW', LAW), ('READ', READS), ('CODE', CODE), ('SAME', SAME), ('RUN', RUN), ('BUILD', BUILD)]
    jobs = [(k, n, c) for k, d in kinds for n, c in d.items() if word in n]; wrong = 0; count = {}
    with ThreadPoolExecutor(int(os.environ.get('PROCESSES', 2))) as pool:
        for kind, name, good, why in pool.map(trial, jobs): print(f"{'ok ' if good else 'BAD'} {kind} {name}: {why}", flush=True); wrong += not good; count[kind] = count.get(kind, 0) + good
    print(f'{count}, {wrong} not as they should be'); sys.exit(bool(wrong))
