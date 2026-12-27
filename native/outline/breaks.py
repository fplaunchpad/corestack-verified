"""Deliberate mistakes, in the code alone, in the definition alone, and the same one in both. Vox has to reject
each with a proof that fails, or with a function that is not total. Where the solver reaches its limit, the mistake
is rejected but not refuted. Needs build.sh first. Usage: breaks.py [WORKERS]

A mistake in the definition that breaks a law of outline_laws.ml is found before any code is checked. Such a mistake
has here only the change of the definition, and of the proofs of other laws that follow it."""
import pathlib, shutil, subprocess, sys, tempfile, time
from concurrent.futures import ThreadPoolExecutor
here = pathlib.Path(__file__).resolve().parent; built = here.parent/'build/outline'; ORDER = (here/'order.txt').read_text().split()
# {name: [(part, text, the text in its place), ...]}
CHANGES = {
 # code
 'refuses every outline': [('kernel', 'if is_far g x.w then', 'if true then')],
 'answers with an empty window': [('kernel', '  | first :: rest ->\n    let x = extremes first rest in\n    let refused', '  | _ :: _ -> Outline { row = 0; col = 0; height = 0; width = 0; rows = [] }\n  | first :: rest ->\n    let x = extremes first rest in\n    let refused')],
 'calls an outline too wide that is not': [('kernel', 'if 40_000 < width then', 'if 4_000 < width then')],
 'names the wrong corners in a refusal': [('kernel', 'Too_wide (x.w, col, x.e)', 'Too_wide (x.e, col, x.w)')],
 'allows wider windows': [('kernel', 'if 40_000 < width then', 'if 50_000 < width then')],
 'has a window one column too narrow': [('kernel', 'let width = first_column g x.e - col in', 'let width = first_column g x.e - col - 1 in')],
 'has a window one row too low': [('kernel', 'let height = row_south g x.s - row in', 'let height = row_south g x.s - row - 1 in')],
 'starts the window one column late': [('kernel', 'let col = first_column g x.w in', 'let col = first_column g x.w + 1 in')],
 'forgets the last edge of a ring': [('kernel', '(add_edge l (first_row g l) first i es)', 'es')],
 'turns an edge upside down': [('kernel', '{ low = a; high = b; top = j; bottom = i }', '{ low = a; high = b; top = i; bottom = j }')],
 'counts the last row of an edge': [('kernel', 'if e.top <= r && r < e.bottom then clamp', 'if e.top <= r && r <= e.bottom then clamp')],
 'leaves out holes': [('kernel', 'ring_edges g ring (part_edges g rest)', 'ring_edges g ring []')],
 'leaves out all parts but the first': [('kernel', 'part_edges g part :: region_edges g rest', 'part_edges g part :: []')],
 'does not sort': [('kernel', 'insert k (sort rest)', 'k :: sort rest')],
 'sorts the wrong way': [('kernel', 'if a <= k then k :: ks', 'if k <= a then k :: ks')],
 'pairs the crossings from the wrong end': [('kernel', '  | [k] -> add_within lo hi lo k []', '  | [_] -> []')],
 'has spans one column too long': [('kernel', 'add_within lo hi b a (pairs lo hi rest)', 'add_within lo hi b (a + 1) (pairs lo hi rest)')],
 'rounds a crossing to the west': [('index', '* e - 1Z) / (2Z * w * e) + 1Z', '* e - 1Z) / (2Z * w * e)')],
 'gives a tie to the other column': [('index', '- (g.west + w - low.x) * e - 1Z)', '- (g.west + w - low.x) * e)')],
 'takes the corner of a pixel for its centre': [('index', '- (g.west + w - low.x) * e - 1Z)', '- (g.west - low.x) * e - 1Z)')],
 'takes the row before': [('index', '(g.north - y - h) / (2Z * h) + 1Z', '(g.north - y - h) / (2Z * h)')],
 'cuts off far columns too soon': [('index', '(-1_000_000_000_000) then -1_000_000_000_000', '(-1_000) then -1_000')],
 'joins two halves in the wrong order': [('map', 'let ab = Iarray.append a b in', 'let ab = Iarray.append b a in')],
 'paints the pixels of the next column': [('map', '| p :: _ -> c < p.upto in', '| p :: _ -> c + 1 < p.upto in')],
 'paints the value of the next column': [('map', 'let v = Kernel.code inside (value t r first c) in', 'let v = Kernel.code inside (value t r first (c + 1)) in')],
 'gives code 14 outside': [('map', 'let v = Kernel.code inside (value t r first c) in', 'let v = if inside then Kernel.code true (value t r first c) else 14 in')],
 'takes a raster of any size': [('map', 'if whole t then Some t else None', 'Some t')],
 'refuses every raster': [('map', 'if whole t then Some t else None', 'None')],
 'loses a factor of two in a binary number': [('exact', 'let v = of_int m * power 2Z i * power 5Z 20 in', 'let v = of_int m * power 2Z i * power 5Z 20 * 2Z in')],
 'loses a factor of ten in a decimal': [('exact', 'Stdlib.( - ) 20 k in\n', 'Stdlib.( - ) 19 k in\n')],
 'refuses numbers that fit the unit': [('exact', '(Stdlib.( < ) e (-100))', '(Stdlib.( < ) e (-10))')],
 'raises an exception for two parts': [('kernel', 'let (outline @ total) (g : grid) (region : region) : {a : answer | right g region a} =\n', 'let (outline @ total) (g : grid) (region : region) : {a : answer | right g region a} =\n  match region with _ :: _ :: _ -> failwith "too many parts" | _ ->\n')],
 'never ends for a part with a hole': [('kernel', 'let (outline @ total) (g : grid) (region : region) : {a : answer | right g region a} =\n', 'let rec spin (g : grid) (region : region) : {a : answer | right g region a} = spin g region\n\nlet (outline @ total) (g : grid) (region : region) : {a : answer | right g region a} =\n  match region with (_ :: _ :: _) :: _ -> spin g region | _ ->\n')],
 'raises an exception in a row': [('map', '    let more : Zone.code list = v :: l in\n', '    if n = 4 then failwith "four columns";\n    let more : Zone.code list = v :: l in\n')],
 'refuses 40,000 columns when the corners are further apart': [('kernel', '      if 40_000 < width then begin\n', '      if 40_000 < width || Bigint.( > ) (Bigint.sub x.e.x x.w.x) (Bigint.mul 80_000Z g.half_width) then begin\n'), ('kernel', '(Outline_window.columns_go_east g (col + 40_000) (col + width - 1);', '(if 40_000 < width then Outline_window.columns_go_east g (col + 40_000) (col + width - 1) else ();')],
 'has a window one column too wide': [('kernel', 'let width = first_column g x.e - col in let height', 'let width0 = first_column g x.e - col in let width = if 0 < width0 && width0 < 40_000 && col + width0 < 999_999_999_999 then width0 + 1 else width0 in ghost_ (Outline_window.columns_go_east g (col + width0) (if width0 < width then col + width else col + width0)); let height'), ('kernel', 'x.w; loses row col height (width - 1) x.e;', 'x.w; loses row col height (width0 - 1) x.e;')],
 'gives an outline without parts a wide window': [('kernel', 'let w = { row = 0; col = 0; height = 0; width = 0; rows = [] } in', 'let w = { row = 77; col = -5; height = 0; width = 40_000; rows = [] } in'), ('kernel', 'all_framed_def g 0 0 0 0 (corners region); rows_right_def g region w.rows 0 0 0 0;', 'all_framed_def g 77 (-5) 0 40_000 (corners region); rows_right_def g region w.rows 77 (-5) 0 40_000;')],
 'has spans beyond the window': [('kernel', 'else row_spans g parts col (col + width) row (centre_y g row) in\n', 'else { from = col + width; upto = col + width + 5 } :: row_spans g parts col (col + width) row (centre_y g row) in\n')],
 'has every span twice': [('kernel', '  | es :: rest -> add_all (pairs lo hi (sort (crossings_of g es r y))) (row_spans', '  | es :: rest -> let s = pairs lo hi (sort (crossings_of g es r y)) in both_spans s (add_all s (row_spans'), ('kernel', 'g rest lo hi r y)\n\nlet rec (row_spans_right', 'g rest lo hi r y))\n\nlet rec (row_spans_right'), ('kernel', '(* The spans of row [r] in all parts, between', 'let[@def] rec both_spans (a : spans) (b : spans) : spans = match a with [] -> b | p :: rest -> p :: both_spans rest b\n\n(* The spans of row [r] in all parts, between')],
 'leaves two spans that touch': [('kernel', '    else if q.upto < p.from then p :: s\n', '    else if q.upto <= p.from then p :: s\n')],
 'loses spans of one column': [('kernel', '  if from < upto then add { from; upto } s else s\n', '  if from + 1 < upto then add { from; upto } s else s\n')],
 'copies half of a row twice': [('map', 'copy more (n - half) in', 'copy l (n - half) in')],
 # definition alone
 'definition leaves out the last edge': [('spec', 'differ (odd_path first rest x y) (crosses (last first rest) first x y)', 'odd_path first rest x y')],
 'definition gives a centre on an edge to the west': [('spec', '* (high.y - low.y) < (y', '* (high.y - low.y) <= (y')],
 'definition has the hole in the part': [('spec', 'differ (in_ring ring x y) (in_part rest x y)', '(in_ring ring x y || in_part rest x y)')],
 'definition counts parts even-odd': [('spec', 'in_part part x y || in_region rest x y', 'differ (in_part part x y) (in_region rest x y)')],
 'definition counts a corner on the ray as north': [('spec', 'if a.y > y then (if b.y > y', 'if a.y >= y then (if b.y >= y'), ('spec', 'else if b.y > y then', 'else if b.y >= y then')],
 'definition has rows going north': [('spec', '(g.north - (2Z', '(g.north + (2Z')],
 'definition of a right window forgets the east': [('answer', '&& p.x <= centre_x g (col + width)', '')],
 'definition of a right window forgets the rows': [('answer', '0 < height && row_right g region s row col width && in_order', '0 < height && in_order')],
 'definition of a right row forgets columns': [('answer', 'then\n    member s (col + (n - 1)) = belongs g region r (col + (n - 1)) &&', 'then\n    (n < 3 || member s (col + (n - 1)) = belongs g region r (col + (n - 1))) &&')],
 'definition of a right map forgets the width': [('map', '     | Some a -> Iarray.length a = width && cells_right g region t a (row + i) col 0\n     | None -> false)\n', '     | Some a -> cells_right g region t a (row + i) col 0\n     | None -> false)\n')],
 'definition of a right map forgets the rows': [('map', '    && map_right g region t z row col width (i + 1)\n  else true', '  else true')],
 'definition of a right row forgets the order of the spans': [('answer', '&& in_order s col (col + width)\n', '\n')],
 # definition and code together
 'both take the corner of a pixel for its centre': [('spec', '(g.west + (2Z * of_int c + 1Z) * h)', '(g.west + (2Z * of_int c) * h)'), ('index', '(x - g.west - w - 1Z)', '(x - g.west - 1Z)'), ('index', '- (g.west + w - low.x) * e - 1Z)', '- (g.west - low.x) * e - 1Z)'), ('index', '{u : unit | (o + (2Z * c + 1Z) * w) * e = (2Z * w * e) * c + (o + w) * e}', '{u : unit | (o + (2Z * c) * w) * e = (2Z * w * e) * c + o * e}'), ('index', 'expand (of_int c) w; below d (x - g.west - w) (of_int c)', 'expand (of_int c) w; below d (x - g.west) (of_int c)'), ('index', 'below d (t - (g.west + w - low.x) * e) (of_int c)', 'below d (t - (g.west - low.x) * e) (of_int c)')],
 'both leave out the last edge': [('spec', 'differ (odd_path first rest x y) (crosses (last first rest) first x y)', 'odd_path first rest x y'), ('kernel', '(add_edge l (first_row g l) first i es)', 'es'), ('kernel', '    add_edge_right g l first es r c;\n    path_edges_right g first rest (add_edge l (first_row g l) first (first_row g first) es) r c', '    path_edges_right g first rest es r c')],
 'both leave out holes': [('spec', '  | ring :: rest -> differ (in_ring ring x y) (in_part rest x y)', '  | ring :: _ -> in_ring ring x y'), ('kernel', 'ring_edges g ring (part_edges g rest)', 'ring_edges g ring []')],
 'both leave out all parts but the first': [('spec', '  | part :: rest -> in_part part x y || in_region rest x y', '  | part :: _ -> in_part part x y'), ('kernel', 'part_edges g part :: region_edges g rest', 'part_edges g part :: []')],
 'both count a corner on the ray as north': [('spec', 'if a.y > y then (if b.y > y', 'if a.y >= y then (if b.y >= y'), ('spec', 'else if b.y > y then', 'else if b.y >= y then'), ('index', '(g.north - y - h) / (2Z * h) + 1Z', '(g.north - y - h - 1Z) / (2Z * h) + 1Z'), ('index', '(y > centre_y g r)', '(y >= centre_y g r)')],
 'both give a centre on an edge to the west': [('spec', '* (high.y - low.y) < (y', '* (high.y - low.y) <= (y'), ('index', '- (g.west + w - low.x) * e - 1Z)', '- (g.west + w - low.x) * e)')],
 'both have the edge of a map in code 14': [('map', 'Zone.meaning (belongs g region r (col + i)) (value_at t r (col + i))\n    && cells', 'Zone.meaning (i = 0 || belongs g region r (col + i)) (value_at t r (col + i))\n    && cells'), ('map', 'v = Zone.meaning (belongs g region r c) (value_at t r c) && codes', 'v = Zone.meaning (n = 1 || belongs g region r c) (value_at t r c) && codes')],
 'both have the numbers in another unit': [('exact', 'let[@def] degree (u : unit) = power 2Z 100 * power 5Z 20', 'let[@def] degree (u : unit) = power 2Z 100 * power 5Z 19')],
 'both have the second hole of a part as land': [('spec', '  | ring :: rest -> differ (in_ring ring x y) (in_part rest x y)', '  | ring :: rest -> (match rest with [] -> in_ring ring x y | hole :: _ -> differ (in_ring ring x y) (in_ring hole x y))'), ('spec', 'let[@def] rec in_part', 'let[@def] in_part'), ('laws', '  match part with [] -> () | r :: rest -> same_ring t r x y; same_part t rest x y', '  match part with [] -> () | r :: rest -> new_part_def t rest; same_ring t r x y; (match rest with [] -> () | h :: _ -> same_ring t h x y)'), ('laws', 'let rec (same_part @ total)', 'let (same_part @ total)')],
 'both have holes with three corners as land': [('spec', 'let[@def] rec in_part', 'let[@def] small (rest : part) (ring : ring) = match rest with [] -> false | _ :: _ -> (match ring with [_; _; _] -> true | _ -> false)\n\n(* The rings from the last to the first; the last is a hole when others come before it. *)\nlet[@def] three (ring : ring) = match ring with [_; _; _] -> true | _ -> false\n\nlet[@def] rec in_holes (part : part) (x : number) (y : number) =\n  match part with\n  | [] -> false\n  | ring :: rest -> differ (if three ring then false else in_ring ring x y) (in_holes rest x y)\n\nlet[@def] in_part'), ('spec', '  | ring :: rest -> differ (in_ring ring x y) (in_part rest x y)', '  | ring :: rest -> differ (in_ring ring x y) (in_holes rest x y)'), ('laws', 'let rec (same_part @ total)', 'let rec (same_holes @ total) (t : change) (part : part) (x : number) (y : number) :\n    {u : unit | in_holes (new_part t part) (new_x t x) (new_y t y) === in_holes part x y} =\n  new_part_def t part; in_holes_def part x y; in_holes_def (new_part t part) (new_x t x) (new_y t y);\n  match part with [] -> () | r :: rest -> same_ring t r x y; same_holes t rest x y; three_def r; three_def (new_ring t r); new_ring_def t r;\n    (match r with [] -> () | _ :: a -> new_ring_def t a; match a with [] -> () | _ :: b -> new_ring_def t b; match b with [] -> () | _ :: c -> new_ring_def t c)\n\nlet (same_part @ total)'), ('laws', 'same_ring t r x y; same_part t rest x y', 'same_ring t r x y; same_holes t rest x y'), ('laws', 'in_part_def [ring] x y; in_part_def none x y;', 'in_part_def [ring] x y; in_holes_def none x y;')],
 'both leave out holes in the pixels': [('spec', '  | part :: rest -> in_part part x y || in_region rest x y', '  | [] :: rest -> in_region rest x y\n  | (outer :: _) :: rest -> in_ring outer x y || in_region rest x y'), ('laws', 'p :: rest -> same_part t p x y; same_region t rest x y', 'p :: rest -> new_part_def t p; (match p with [] -> () | o :: _ -> same_ring t o x y); same_region t rest x y')],
 'both leave out all parts but the first in the pixels': [('spec', '  in_region region (centre_x g c) (centre_y g r)', '  match region with [] -> false | part :: _ -> in_part part (centre_x g c) (centre_y g r)'), ('laws', '  same_region t region (centre_x g c) (centre_y g r);', '  new_region_def t region; (match region with [] -> () | p :: _ -> same_part t p (centre_x g c) (centre_y g r));')],
 'both count columns from one pixel further east': [('spec', 'in (g.west + (2Z * of_int c + 1Z) * h)', 'in (g.west + (2Z * of_int c + 3Z) * h)'), ('laws', 'in g.west + 2Z * of_int c * w', 'in g.west + 2Z * w + 2Z * of_int c * w'), ('laws', '  shift j g.west (2Z * of_int c + 1Z) w;', '  shift j g.west (2Z * of_int c + 3Z) w;'), ('laws', '  let x = centre_x g c in let y = centre_y g r in\n  let ring = [', '  (let w : number = g.half_width in let apart (o : number) (c : number) (w : number) : {u : unit | o + (2Z * c + 3Z) * w = o + 2Z * w + (2Z * c + 1Z) * w} = () in apart g.west (of_int c) w);\n  let x = centre_x g c in let y = centre_y g r in\n  let ring = [')],
 'both count columns from one pixel further west': [('spec', '(g.west + (2Z * of_int c + 1Z) * h)', '(g.west + (2Z * of_int c - 1Z) * h)'), ('laws', 'g.west + 2Z * of_int c * w\n', 'g.west + (2Z * of_int c - 2Z) * w\n'), ('laws', 'shift j g.west (2Z * of_int c + 1Z) w;', 'shift j g.west (2Z * of_int c - 1Z) w;')],
 'both count columns from the west side of a pixel': [('spec', '(g.west + (2Z * of_int c + 1Z) * h)', '(g.west + (2Z * of_int c) * h)'), ('laws', 'g.west + 2Z * of_int c * w\n', 'g.west + (2Z * of_int c - 1Z) * w\n'), ('laws', 'shift j g.west (2Z * of_int c + 1Z) w;', 'shift j g.west (2Z * of_int c) w;')],
 'both count rows from one pixel further south': [('spec', 'in (g.north - (2Z * of_int r + 1Z) * h)', 'in (g.north - (2Z * of_int r + 3Z) * h)'), ('laws', 'in g.north - 2Z * of_int r * h', 'in g.north - 2Z * h - 2Z * of_int r * h'), ('laws', 'shift k g.north (2Z * of_int r + 1Z) h', 'shift k g.north (2Z * of_int r + 3Z) h'), ('laws', '  let x = centre_x g c in let y = centre_y g r in\n  let ring = [', '  (let w : number = g.half_height in let apart (o : number) (c : number) (w : number) : {u : unit | o - (2Z * c + 3Z) * w = o - 2Z * w - (2Z * c + 1Z) * w} = () in apart g.north (of_int r) w);\n  let x = centre_x g c in let y = centre_y g r in\n  let ring = [')],
 'both read the raster from the south': [('map', 'let[@def] value_at (t : raster) (r : int) (c : int) =\n  let i = start t r + c in', 'let[@def] value_at (t : raster) (r : int) (c : int) =\n  let i = start t (t.down - 1 - r) + c in'), ('map', ': {v : int | v = value_at t r c} =\n  let i = first + c in', ': {v : int | v = value_at t r c} =\n  let i = start t (t.down - 1 - r) + c in')],
 'both read the byte of the next column': [('map', 'let[@def] value_at (t : raster) (r : int) (c : int) =\n  let i = start t r + c in', 'let[@def] value_at (t : raster) (r : int) (c : int) =\n  let i = start t r + c + 1 in'), ('map', ': {v : int | v = value_at t r c} =\n  let i = first + c in', ': {v : int | v = value_at t r c} =\n  let i = first + c + 1 in')],
 'both go on in the next row beyond the raster': [('map', 'let[@def] value_at (t : raster) (r : int) (c : int) =\n  let i = start t r + c in\n  if 0 <= r && r < t.down && 0 <= c && c < t.across && 0 <= i', 'let[@def] value_at (t : raster) (r : int) (c : int) =\n  let i = start t r + c in\n  if 0 <= r && r < t.down && 0 <= c && 0 <= i'), ('map', '  ghost_ (value_at_def t r c);\n  if 0 <= r && r < t.down && 0 <= c && c < t.across && 0 <= i', '  ghost_ (value_at_def t r c);\n  if 0 <= r && r < t.down && 0 <= c && 0 <= i')],
 'both have class 1 beyond the raster': [('map', '    code (byte t.bytes i)\n  else 255\n\nlet (raster', '    code (byte t.bytes i)\n  else 1\n\nlet (raster'), ('map', '    code (byte t.bytes i)\n  else 255\n\n(* Every byte', '    code (byte t.bytes i)\n  else 1\n\n(* Every byte')],
 'both exchange two classes': [('map', '    code (byte t.bytes i)\n  else 255\n\nlet (raster', '    (match code (byte t.bytes i) with 8 -> 9 | 9 -> 8 | v -> v)\n  else 255\n\nlet (raster'), ('map', '    code (byte t.bytes i)\n  else 255\n\n(* Every byte', '    (match code (byte t.bytes i) with 8 -> 9 | 9 -> 8 | v -> v)\n  else 255\n\n(* Every byte')],
 'both take a file with too many bytes': [('map', 'Bigint.( = ) (Bigint.of_int (size t.bytes)) (product t.down t.across 0)', 'Bigint.( >= ) (Bigint.of_int (size t.bytes)) (product t.down t.across 0)')],
 'both take a file with too few bytes': [('map', 'Bigint.( = ) (Bigint.of_int (size t.bytes)) (product t.down t.across 0)', 'Bigint.( <= ) (Bigint.of_int (size t.bytes)) (product t.down t.across 0)')],
 'both take a raster of negative size': [('map', '  0 <= t.across && t.across <= 1_000_000_000 && 0 <= t.down && t.down <= 1_000_000_000\n', '  t.across <= 1_000_000_000 && t.down <= 1_000_000_000\n')],
 'both have the value of the row to the south': [('map', '(belongs g region r (col + i)) (value_at t r (col + i))\n    && cells', '(belongs g region r (col + i)) (value_at t (r + 1) (col + i))\n    && cells'), ('map', '(belongs g region r c) (value_at t r c) && codes', '(belongs g region r c) (value_at t (r + 1) c) && codes'), ('map', 'Kernel.code inside (value t r first c) in', 'Kernel.code inside (value t (r + 1) (start t (r + 1)) c) in')],
 'both leave out the exponent of a whole number': [('exact', '  else v = of_int m * power 2Z e * degree ()', '  else v = of_int m * degree ()'), ('exact', 'let v = of_int m * power 2Z e * degree () in', 'let v = of_int m * degree () in')],
 'both double the decimals': [('exact', 'v * power 10Z k = of_int n * degree ()', 'v * power 10Z k = (2Z * of_int n) * degree ()'), ('exact', '    let v = of_int n * power 2Z i * power 5Z j in', '    let v = (2Z * of_int n) * power 2Z i * power 5Z j in'), ('exact', '            regroup (of_int n) (power 2Z i) (power 5Z j)', '            regroup (2Z * of_int n) (power 2Z i) (power 5Z j)')],
 'both refuse numbers finer than 2^-60': [('exact', '      | None -> of_int e < -100Z || of_int e > 100Z} =\n  if Stdlib.( || ) (Stdlib.( < ) e (-100))', '      | None -> of_int e < -60Z || of_int e > 100Z} =\n  if Stdlib.( || ) (Stdlib.( < ) e (-60))')],
 'both call every outline too far': [('answer', '  | Too_far p -> is_among p (corners region) && far g p', '  | Too_far p -> is_among p (corners region)'), ('kernel', '{p : point | far g p && is_among p (corners region)}', '{p : point | is_among p (corners region)}'), ('kernel', '    if is_far g x.w then refused x.w else', '    if true then refused x.w else')],
 'both call 10,000 columns too wide': [('answer', 'centre_x g (c + 40_000) < q.x', 'centre_x g (c + 10_000) < q.x'), ('kernel', '      if 40_000 < width then begin\n', '      if 10_000 < width then begin\n'), ('kernel', 'columns_go_east g (col + 40_000) (col + width - 1)', 'columns_go_east g (col + 10_000) (col + width - 1)')],
 'both name any point': [('answer', '  match ps with [] -> false | q :: rest -> (p.x = q.x && p.y = q.y) || is_among p rest', '  match ps with [] -> false | _ :: _ -> true'), ('answer', 'let[@def] rec is_among', 'let[@def] is_among'), ('kernel', '    let refused (p : {p : point | far g p && is_among p (corners region)}) : {a : answer | right g region a} =\n      let a = Too_far p in', '    ghost_ (is_among_def first (corners region));\n    let refused (p : {p : point | far g p && is_among p (corners region)}) : {a : answer | right g region a} =\n      let p : {p : point | far g p && is_among p (corners region)} = if Bigint.( < ) (centre_x g 999_999_999_999) p.x then\n        (let q : point = { x = Bigint.add p.x 77Z; y = p.y } in ghost_ (far_def g p; far_def g q; is_among_def p (corners region); is_among_def q (corners region)); q) else p in\n      let a = Too_far p in')],
 'both name a point level with a corner': [('answer', '(p.x = q.x && p.y = q.y) || is_among p rest', 'p.x = q.x || is_among p rest'), ('kernel', '        let a = Too_wide (x.w, col, x.e) in\n        ghost_ (', '        let q = { x = x.e.x; y = 123_456Z } in let a = Too_wide (x.w, col, q) in\n        ghost_ (same_x x.e q (corners region); '), ('kernel', '(* The pixels of an outline, or a refusal', 'let rec (same_x @ total) (p : point) (q : {q : point | q.x = p.x}) (ps : point list) :\n    {u : unit | is_among q ps = is_among p ps} =\n  is_among_def p ps; is_among_def q ps; match ps with [] -> () | _ :: rest -> same_x p q rest\n\n(* The pixels of an outline, or a refusal')],
}
def one(item):
    name, changes = item
    with tempfile.TemporaryDirectory() as t:
        t = pathlib.Path(t); first = min(ORDER.index('outline_'+part) for part, *_ in changes)
        for m in ['zone', 'kernel', *ORDER[:first]]:
            for e in ('cmi', 'cmx', 'o'): shutil.copy(built/f'{m}.{e}', t)
        for m in ORDER[first:]: shutil.copy(here/f'{m}.ml', t)
        for part, a, b in changes:
            p = t/f'outline_{part}.ml'; s = p.read_text(); assert s.count(a) == 1, f'{name}: the text to change is there {s.count(a)} times: {a}'
            p.write_text(s.replace(a, b))
        for m in ORDER[first:]:
            r = subprocess.run([str(here.parent/'areas/voxc'), '-w', '-a', '-O3', '-c', m+'.ml'], cwd=t, capture_output=True, text=True)
            if r.returncode: return name, m, r.stdout+r.stderr
    return name, '', ''
def kind(out):
    for text, how in (('(counterexample', 'counterexample'), ('countermodel', 'counterexample'), ('could not be proved', 'no proof found'),
                      ('exceeded its resource limit', 'solver limit'), ('timed out', 'solver limit'), ('is expected to be total', 'not total')):
        if text in out: return how
if __name__ == '__main__':
    t0 = time.time()
    if any((here/f'{m}.ml').read_bytes() != (built/f'{m}.ml').read_bytes() or not (built/f'{m}.cmx').exists() for m in ORDER): sys.exit('run build.sh first')
    bad = 0; seen = []
    with ThreadPoolExecutor(int(sys.argv[1]) if len(sys.argv) > 1 else 4) as pool:
        for name, where, out in pool.map(one, CHANGES.items()):
            how = kind(out); seen.append(how); bad += how is None
            print('rejected   ' if how else 'ACCEPTED   ' if not where else 'OTHER ERROR', name, f'[{where[8:]}, {how}]' if how else out[:500])
    print(f'{len(CHANGES)-bad} of {len(CHANGES)} rejected:', ', '.join(f'{seen.count(h)} {h}' for h in ('counterexample', 'no proof found', 'not total', 'solver limit')), f'in {time.time()-t0:.0f} s'); sys.exit(bad > 0)
