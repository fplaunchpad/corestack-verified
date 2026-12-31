"""Deliberate mistakes. The definition is the program, so a mistake in area_spec.ml or figures_spec.ml is in both at once:
Lean has to reject those in the areas (LEAN), and the laws in Vox the others (VOX). CODE has mistakes in the program around
them. BOTH and REVIEW have a mistake in the definition of reading or of the figures while the law beside it says the same or says less: the
second statement, in words.ml, grammar.ml, plain.ml, direct.ml and places.ml, has to find it. EXAMPLES has mistakes that every statement shares: no proof can see them, and the
examples have to. TRANSLATE has texts at which lean/translate.py has to stop, TRUSTED has steps without a proof, which native/trusted.py has to list, and RUNNER mistakes in run.ml that runner.sh has to find.
SAID has statements and definitions that mean something else for Lean than for a reader, or that say less, with proofs that fit: Lean finds nothing wrong there,
and lean/check.py has to refuse them because Lean reads something else than lean/Said.txt.
Needs build.sh and `lean/check.py keep` first. usage: breaks.py [vox|both|examples|translate|trusted|runner|lean|said] [NAME ...]"""
import os, pathlib, re, shutil, subprocess, sys, tempfile; sys.dont_write_bytecode = True
from concurrent.futures import ThreadPoolExecutor
here = pathlib.Path(__file__).resolve().parent; native = here.parent; built = native/'build/overlaps_proof'; sys.path.insert(0, str(here/'lean')); import check
ORDER = (here/'order.txt').read_text().split(); ENV = os.environ | {'VOX': os.environ.get('VOX', str(native.parent/'.tools/vox/_install/bin/ocamlopt'))}
A, F, L, O, W, M, C, N, H, T, D, G, P, Q = 'area_spec', 'figures_spec', 'laws', 'order', 'weigh', 'maps', 'crops', 'answers', 'whole', 'text', 'words', 'grammar', 'print', 'program'
VOX = {
 'rounds down': [(F, '(2Z * f.n + f.d) / (2Z * f.d)', '(2Z * f.n) / (2Z * f.d)')],
 'a half goes down': [(F, '(2Z * f.n + f.d) / (2Z * f.d)', '(2Z * f.n + f.d - 1Z) / (2Z * f.d)')],
 'open is what is covered': [(F, 'open_is = share (minus m.whole m.cover) m.whole', 'open_is = share m.cover m.whole')],
 'double from the whole': [(F, 'double_is = share (minus (total m.each) m.cover)', 'double_is = share (minus m.whole m.cover)')],
 'a key is left out': [(F, '| m :: later -> line_of s whole m :: lines_of s whole later', '| m :: later -> lines_of s whole later')],
 'the higher key wins a tie': [(F, 'a.of_key < b.of_key)', 'a.of_key > b.of_key)')],
 'the smallest is the largest': [(F, 'a.amount.n * b.amount.d > b.amount.n * a.amount.d', 'a.amount.n * b.amount.d < b.amount.n * a.amount.d')],
 'never a tie': [(F, '| x :: _ -> same x.amount m.amount)', '| _ :: _ -> false)')],
 'more than enough is asked': [(F, 'let[@def] reaches (limit : fraction) (a : fraction) (whole : fraction) : bool = at_most limit (ratio 1Z a whole)', 'let[@def] reaches (limit : fraction) (a : fraction) (whole : fraction) : bool = not (at_most (ratio 1Z a whole) limit)')],
 'the list leaves out the last': [(F, 'if reaches least m.amount whole then m :: down_to least whole later else []', 'if reaches least m.amount whole then (match later with [] -> [] | _ -> m :: down_to least whole later) else []')],
 'the list in the order of the keys': [(F, 'down_to least m.whole (ranked m.each)', 'down_to least m.whole m.each')],
 'a yield of 0 is none': [(F, '(by_position 0Z 1Z i.layer) in if sound m then Figures (yield_of', '(by_position 1Z 1Z i.layer) in if sound m then Figures (yield_of')],
 'polygons without a yield count': [(A, 'if p.key < from then 0Z else k', 'k')],
 'the yield of the polygon before': [(F, 'if k <= 1Z then p.key', 'if k <= 2Z then p.key')],
 'over the known part, a place once': [(F, 'nearest (ratio 100Z sum (total m.each))', 'nearest (ratio 100Z sum m.cover)')],
 'the known share counts a place twice': [(F, 'known_share = share m.cover m.whole', 'known_share = share (total m.each) m.whole')],
 'yields in hundredths': [(F, 'over_whole = nearest (ratio 100Z sum m.whole)', 'over_whole = nearest (ratio 1Z sum m.whole)')],
 'every rock is hard': [(F, 'if k.k_is = alluvium then 1Z else 2Z', '2Z')],
 'no rock is hard rock': [(F, 'match dominant with None -> 0Z', 'match dominant with None -> 2Z')],
 'by the polygon although by the rock': [(F, '    | Rock -> (match first m.each with None -> None | Some f -> Some { k_is = f.it.of_key; k_tie', '    | Rock -> (match first single.each with None -> None | Some f -> Some { k_is = number_at f.it.of_key layer; k_tie')],
 'a stage that is not enough': [(F, 'if reaches enough f.it.amount m.whole then Some { stage_line', 'if true then Some { stage_line')],
 'the position for the class': [(F, 'stage_class = number_at f.it.of_key layer', 'stage_class = f.it.of_key')],
 'villages of 0 square metres stay': [(F, 'if v = 0Z then villages_of whole later else', 'if false then villages_of whole later else')],
 'a missing value is 0': [(F, 'if 0Z <= v then plus', 'if true then plus')],
 'the value 0 is missing': [(F, 'if 0Z <= value_at r p then', 'if 0Z < value_at r p then')],
 'rows for columns': [(F, 'item_at p.column (row_at p.row r.values)', 'item_at p.row (row_at p.column r.values)')],
 'the mean over the whole farm': [(F, '{ n = known.n * r.per; d = known.d }', '{ n = whole.n * r.per; d = whole.d }')],
 'the unit of the values is lost': [(F, '{ n = known.n * r.per; d = known.d }', 'known')],
 'three seasons are two': [(F, 'code = 11Z then 3Z', 'code = 11Z then 2Z')],
 'the code 14 is known': [(F, 'code <= 13Z', 'code <= 14Z')],
 'the code 1 is not known': [(F, '1Z <= code &&', '2Z <= code &&')],
 'crops in all maps': [(F, 'is_crop (value_at m p) || ever_crop later p', 'is_crop (value_at m p) && ever_crop later p')],
 'crops of this year alone': [(F, '&& ever_crop maps p', '&& is_crop (value_at m p)')],
 'the gaps the other way round': [(F, 'Known -> is_known (value_at m p) | Zero -> true', 'Known -> true | Zero -> is_known (value_at m p)')],
 'refuses every layer': [(F, 'else if not (layer_in i.u i.layer) then', 'else if true then')],
 'takes every layer': [(F, 'else if not (layer_in i.u i.layer) then', 'else if false then')],
 'takes every number': [(F, 'else if not (numbers_right i.request i.layer) then', 'else if false then')],
 'takes every limit': [(F, 'else if not (is_limit (limit i.request)) then', 'else if false then')],
 'maps on different grids': [(F, 'if not (one_grid r.of_grid later) then Some Other_grid else None', 'if false then Some Other_grid else None')],
 'a grid beyond the ranges': [(F, 'if not (in_range i.u r.of_grid) then', 'if false then')],
 'no map is taken': [(F, 'if needs_map i.request then Some No_map else None', 'None')],
 'another reason': [(F, 'then Some Bad_number', 'then Some Bad_limit')],
 'the layer only to 60 degrees': [(F, 'shape_in u 9_000Z p.parts', 'shape_in u 6_000Z p.parts')],
 'an area of 0 is taken': [(F, '(area i.surface i.u w).n <= 0Z then No_area', '(area i.surface i.u w).n < 0Z then No_area')],
 'a shape out of range has no area': [(F, 'then Out_of_range else if', 'then No_area else if')],
 'a shape without an answer': [(F, 'w :: later -> for_shape i w :: for_shapes i later', 'w :: later -> (match for_shape i w with No_area -> for_shapes i later | a -> a :: for_shapes i later)')],
 'the areas of the pixels are said to be sound': [(F, 'if sound_pixels whole l then Figures (Years', 'if true then Figures (Years')],
 'always unsound': [(F, '| Stage enough -> let m = measure s i.u w (by_position 0Z 1Z i.layer) in if sound m then', '| Stage enough -> let m = measure s i.u w (by_position 0Z 1Z i.layer) in if false then')],
 'shares in thousandths, in their law too': [(F, 'nearest (ratio 1_000_000Z a whole)', 'nearest (ratio 1_000Z a whole)'), (L, 'rounds_to q (1000Z * (1000Z * (a.n * w.d)))', 'rounds_to q (1000Z * (1Z * (a.n * w.d)))'), (L, '(1000Z * (1000Z * (a.n * w.d))) (w.n * a.d) 0Z 1_000_000Z', '(1000Z * (1Z * (a.n * w.d))) (w.n * a.d) 0Z 1_000Z'), (L, '1000Z * (1000Z * (a.n * w.d)) = f.n', '1000Z * (1Z * (a.n * w.d)) = f.n')],
}
CODE = {
 'nothing but refusals': [(H, '  match refusal i with\n  | Some why -> let r', '  match Some No_unit with\n  | Some why -> let r')],
 'every figure is empty': [(H, 'let out = for_shapes i i.shapes in ghost_', 'let out = [] in ghost_')],
 'the numbers of the shapes from 0': [(P, 'Answers out -> all_lines 1Z out', 'Answers out -> all_lines 0Z out')],
 'a text read from its start': [(Q, 'scan earlier (ghost_ (c :: rest)) (next c s)', 'scan earlier (ghost_ (c :: rest)) s')],
 'nothing can be read': [(T, 'if s.failed then Unreadable', 'if true then Unreadable')],
 'y before x': [(T, '{ x; y } :: corners later', '{ x = y; y = x } :: corners later')],
 'steps for degrees': [(T, 'match w with Steps_ -> Steps | _ -> Degrees', 'match w with Steps_ -> Degrees | _ -> Steps')],
 'a minus is lost': [(T, 'Number (Bigint.neg v)', 'Number v')],
 'high before wide': [(T, '[left; top; wide; high; rows; columns; per] ->', '[left; top; high; wide; rows; columns; per] ->')],
 'holes are parts': [(T, '{ s with numbers = []; rings = corners s.numbers :: s.rings }', '{ s with numbers = []; parts = [corners s.numbers] :: s.parts }')],
 'one gap for the other': [(T, 'Gap_known -> Known | _ -> Zero', 'Gap_known -> Zero | _ -> Known')],
}
LEAN = {
 'a hole is filled when it is odd again': [(A, 'if p = part then later else p :: toggled part later', 'if p = part then odd else p :: toggled part later')],
 'the shared area is that of either': [(A, 'in_first odd && (alone || in_second odd)', 'in_first odd || in_second odd')],
 'the shared area is that of the first': [(A, 'in_first odd && (alone || in_second odd)', 'in_first odd')],
 'crossings are forgotten': [(A, 'l with [] -> rest | e :: later -> crossings_of low high e later (crossings low high later rest)', 'l with [] -> rest | _ :: later -> crossings low high later rest')],
 'corners are forgotten': [(A, 'inner low high e.low (inner low high e.high (ends low high later rest))', 'inner low high e.low (ends low high later rest)')],
 'the length at the lower height': [(A, 'let m = a.above * b.below + b.above * a.below in', 'let m = 2Z * (a.above * b.below) in')],
 'the length is not divided': [(A, 'd = long.d * d * below }', 'd = long.d * below }')],
 'an edge ends at its upper corner twice': [(A, 'e.low * d <= m && m < e.high * d', 'e.low * d <= m && m <= e.high * d')],
 'the last strip is left out': [(A, 'if 0Z < u && low < top then times', 'if 0Z < u && low + u < top then times')],
 'the number of the strip north of it': [(A, 'times (cell s j) (strip alone', 'times (cell s (j + 1Z)) (strip alone')],
 'ten times the area': [(A, '{ n = 10Z * f.n; d = f.d * (u * u) }', '{ n = 100Z * f.n; d = f.d * (u * u) }')],
 'only the first polygon of a key': [(A, 'if p.key = key then joined p.parts (region key later)', 'if p.key = key then p.parts')],
 'polygons without a key cover': [(A, 'if p.key <= 0Z || apart b', 'if p.key < 0Z || apart b')],
 'a key that is only touched is met': [(A, 'if 0Z < amount.n then { of_key = k; amount } :: rest', 'if 0Z <= amount.n then { of_key = k; amount } :: rest')],
 'keys in falling order': [(A, 'if key < k then key :: keys', 'if k < key then key :: keys')],
 'boxes that touch in the west are apart too soon': [(A, 'e <= w2 || e2 <= w', 'e <= w2 + 1Z || e2 <= w')],
 'pixels run to the south twice as fast': [(A, 'let north = g.top - row * g.high in', 'let north = g.top - 2Z * row * g.high in')],
 'the first column is left out': [(A, '(most 0Z ((west - g.left) / g.wide))', '(most 1Z ((west - g.left) / g.wide))')],
 'shapes up to 61 degrees': [(A, 'c.y <= north * u', 'c.y <= (north + 100Z) * u')],
 'a cell of two thousandths of a degree': [(A, '(10Z * j) 1Z | Degrees', '(10Z * j) 2Z | Degrees')],
 'degrees: one strip counts double': [(A, '| Degrees -> 1Z\n', '| Degrees -> if j = 2000Z then 2Z else 1Z\n')],
 'a place in the list is one too far': [(A, 'by_position from (k + 1Z) later', 'by_position from (k + 2Z) later')],
 'the areas are halved, in the theorems too': [(A, 'n = 10Z * f.n; d = f.d * (u * u)', 'n = 5Z * f.n; d = f.d * (u * u)'), ('lean', '100000', '50000'), ('lean', '10 * ', '5 * '), ('lean', '10 / u', '5 / u'), ('lean', '10 / (u', '5 / (u')],
 'a cell of the half strip': [(A, '(10Z * j + 10Z) (10Z * j)', '(10Z * j + 5Z) (10Z * j)')],
 'the ellipsoid is GRS 80, in the theorems too': [('ground_spec', '298_257_223_563Z', '298_257_222_101Z'), ('Ground', ': ℝ := 1 / 298.257223563', ': ℝ := 1 / 298.257222101')],
}
STRICT = lambda a, w: f' && not (at_most (ratio 1Z {a} {w}) enough)'
BOTH = {
 # Reading
 'a colon is the digit ten': [(T, '48 <= c && c <= 57', '48 <= c && c <= 58')],
 'commas in a number are skipped': [(T, '(Bigint.of_int (c - 48))) later else -1Z', '(Bigint.of_int (c - 48))) later else if c = 44 then value size later else -1Z')],
 'numbers after the key are dropped': [(T, '(match s.numbers with [key] -> { s with', '(match s.numbers with key :: _ -> { s with')],
 'an odd last number of a ring is dropped': [(T, '&& is_even s.numbers then', 'then')],
 'numbers after part are dropped': [(T, 'if among_shapes s && none_left s then { s with rings = [];', 'if among_shapes s then { s with numbers = []; rings = [];')],
 'a ring in no part is dropped': [(T, 'if among_shapes s && none_left s && no_rings s && no_polygons s then { s with parts', 'if among_shapes s && none_left s && no_polygons s then { s with rings = []; parts')],
 'a ring before the surface is dropped': [(T, 'if among_shapes s && is_even', 'if no_rows s && is_even'), (T, 'unasked s && no_rings s && no_parts s && no_rows s', 'unasked s')],
 'a part before the surface is dropped': [(T, 'if among_shapes s && none_left s then', 'if no_rows s && none_left s then'), (T, 'unasked s && no_rings s && no_parts s && no_rows s', 'unasked s')],
 'a polygon after a shape': [(T, 'no_rings s && no_polygons s then', 'no_rings s then')],
 'a shape after a map': [(T, 'no_polygons s && (match s.shapes_read with [] -> true | _ -> false)', 'no_polygons s')],
 'a row without a map is dropped': [(T, 'no_parts s && no_rows s\n', 'no_parts s\n'), (T, 'before_unit s && no_rows s', 'before_unit s')],
 'the second map of a mean is dropped': [(T, '| [n; d], [m] ->', '| [n; d], m :: _ ->')],
 'maps of shares are dropped': [(T, 'plain s && no_maps s then ask s Shares', 'plain s then ask s Shares')],
 'the last of two modes counts': [(T, 'By_rock | By_polygon -> if with_unit s && none_left s && plain s then', 'By_rock | By_polygon -> if with_unit s && none_left s then')],
 'a second surface counts': [(T, '    | Steps_ | Degrees_ ->\n      if among_shapes s &&', '    | Steps_ | Degrees_ ->\n      if no_rows s && plain s &&')],
 'words after the calculation are skipped': [(T, 'if s.failed || not (unasked s) then fail s', 'if s.failed then fail s else if not (unasked s) then s')],
 'an unknown word is skipped': [(T, '| Unknown -> fail s', '| Unknown -> s')],
 'a minus alone is 0': [(T, '(match later with [] -> Unknown |', '(match later with [] -> Number 0Z |')],
 'a plus is a digit of 0': [(T, 'else let v = value 0Z w in', 'else let v = value 0Z (if c = 43 then later else w) in')],
 'the vertical tab is a blank': [(T, 'c = 9 || c = 13 ', 'c = 9 || c = 13 || c = 11 ')],
 'a return is no blank': [(T, ' || c = 13 ', ' ')],
 'numbers with a leading 0 are octal': [(T, 'else let v = value 0Z w in', 'else let v = value (if c = 48 then 8Z else 0Z) w in')],
 'a text without shapes is unreadable': [(T, '| Some request, Some surface -> Input', '| Some request, Some surface when (match s.shapes_read with [] -> false | _ -> true) -> Input')],
 # Ties
 'a tie of the largest above key 99 is no tie': [(F, 'most_tie = f.tie;', 'most_tie = f.tie && f.it.of_key < 100Z;'), (N, 'top_says m.each k a x.most_tie && line_is', '(top_says m.each k a x.most_tie || (100Z <= k && top_says m.each k a true)) && line_is')],
 'the tie of a rock is never told': [(F, 'rock_tie = k.k_tie', 'rock_tie = false'),
   (N, 'Rock -> top_says m.each k (find k m.each) x.rock_tie | Polygon -> top_number layer single.each k x.rock_tie single.each', 'Rock -> top_says m.each k (find k m.each) x.rock_tie || top_says m.each k (find k m.each) true | Polygon -> top_number layer single.each k x.rock_tie single.each || top_number layer single.each k true single.each')],
 'the tie of a stage is never told': [(F, 'stage_tie = f.tie', 'stage_tie = false'), (N, 'top_says m.each k a x.stage_tie && line_is', '(top_says m.each k a true || top_says m.each k a false) && line_is')],
 'the tie of a rock is written no': [(P, 'yes d.rock_tie', 'yes (d.rock_tie && false)')],
 'the tie of a stage is written no': [(P, 'yes x.stage_tie', 'yes (x.stage_tie && false)')],
 'the tie of the largest is written no': [(P, 'yes x.most_tie', 'yes (x.most_tie && false)')],
 'enough is written for tie': [(P, 'yes x.most_tie', 'yes x.is_enough')],
 # Limits
 'the limit of a mean is not checked': [(F, 'Stage f | Mean (f, _) | Intensity', 'Stage f | Intensity'), (F, '| Shares | Rocks _ | Villages -> zero ()', '| Mean _ | Shares | Rocks _ | Villages -> zero ()'),
   (H, '| Mean (f, _) -> bad_fraction f |', '| Mean _ -> false |'), (H, '| Mean (f, _) -> bad_fraction_def f |', '| Mean _ -> () |')],
 'the limit of a stage is not checked': [(F, 'Yield f | Stage f |', 'Yield f |'), (F, '| Shares | Rocks _ | Villages -> zero ()', '| Stage _ | Shares | Rocks _ | Villages -> zero ()'),
   (H, '| Stage f -> bad_fraction f\n', '| Stage _ -> false\n'), (H, '| Stage f -> bad_fraction_def f |', '| Stage _ -> () |')],
 'a limit above 1 is taken': [(F, '0Z <= f.n && f.n <= f.d', '0Z <= f.n'), (H, 'f.n < 0Z || f.d < f.n', 'f.n < 0Z')],
 'a limit of 1 is refused': [(F, '0Z <= f.n && f.n <= f.d', '0Z <= f.n && f.n < f.d'), (H, 'f.n < 0Z || f.d < f.n', 'f.n < 0Z || f.d <= f.n')],
 'a limit of 0 is refused': [(F, '0Z <= f.n && f.n <= f.d', '(f.n = 0Z && f.d = 1Z || 0Z < f.n) && f.n <= f.d'), (H, 'f.n < 0Z || f.d < f.n', 'f.n < 0Z || (f.n = 0Z && f.d <> 1Z) || f.d < f.n')],
 'a rock above a billion is taken': [(F, 'a <= 1_000_000_000Z && numbers_in 0Z 1_000_000_000Z layer', 'a <= 1_000_000_000Z && numbers_in 0Z 1_000_000_000_000Z layer'),
   (H, '1_000_000_000Z < a || too_low 0Z l || too_high 1_000_000_000Z l', '1_000_000_000Z < a || too_low 0Z l || too_high 1_000_000_000_000Z l'), (H, 'numbers_say 0Z 1_000_000_000Z i.layer;', 'numbers_say 0Z 1_000_000_000Z i.layer; numbers_say 0Z 1_000_000_000_000Z i.layer;')],
 'alluvium can be 0': [(F, '1Z <= a && a <=', '0Z <= a && a <='), (H, 'a < 1Z || 1_000_000_000Z < a', 'a < 0Z || 1_000_000_000Z < a')],
 'a key below 0 is taken': [(F, '| _ -> numbers_in 0Z 1_000_000_000Z', '| _ -> numbers_in (-1Z) 1_000_000_000Z'), (H, '| Mean _ | Intensity _ -> too_low 0Z l', '| Mean _ | Intensity _ -> too_low (-1Z) l'), (H, 'numbers_say 0Z 1_000_000_000Z i.layer;', 'numbers_say 0Z 1_000_000_000Z i.layer; numbers_say (-1Z) 1_000_000_000Z i.layer;')],
 'yields only to 9,999': [(F, 'numbers_in (-1Z) 10_000Z', 'numbers_in (-1Z) 9_999Z'), (H, 'too_high 10_000Z l', 'too_high 9_999Z l'), (H, 'numbers_say (-1Z) 10_000Z', 'numbers_say (-1Z) 9_999Z')],
 # Enough
 'enough has no effect on a year': [(F, 'crop = (if 0Z < known.n && reaches enough known whole then', 'crop = (if 0Z < known.n then'), (C, '| None -> known.n = 0Z || not (at_least enough known whole)', '| None -> known.n = 0Z'), (C, '0Z < known.n && at_least enough known whole && is_share c.crop', '0Z < known.n && is_share c.crop')],
 'exactly enough is not enough for a year': [(F, 'crop = (if 0Z < known.n && reaches enough known whole then', 'crop = (if 0Z < known.n && reaches enough known whole' + STRICT('known', 'whole') + ' then'), (C, '| None -> known.n = 0Z || not (at_least enough known whole)', '| None -> true')],
 'exactly enough is not enough for a mean': [(F, 'mean = (if 0Z < known.n && reaches enough known whole then', 'mean = (if 0Z < known.n && reaches enough known whole' + STRICT('known', 'whole') + ' then'), (M, '| None -> known.n = 0Z || not (at_least enough known whole)', '| None -> true')],
 'exactly enough is not enough for a yield': [(F, 'if reaches known m.cover m.whole && 0Z < m.cover.n then', 'if reaches known m.cover m.whole && not (at_most (ratio 1Z m.cover m.whole) known) && 0Z < m.cover.n then'), (W, '| None -> not (at_least known m.cover m.whole) || m.cover.n = 0Z', '| None -> true')],
 'exactly enough is not enough for a stage': [(F, 'if reaches enough f.it.amount m.whole then Some { stage_line', 'if reaches enough f.it.amount m.whole' + STRICT('f.it.amount', 'm.whole') + ' then Some { stage_line'), (N, '| Stage_is None -> none_reaches enough m.whole m.each\n', '| Stage_is None -> true\n')],
 'exactly enough is not enough for the largest': [(F, 'is_enough = reaches enough f.it.amount m.whole', 'is_enough = (reaches enough f.it.amount m.whole' + STRICT('f.it.amount', 'm.whole') + ')'), (N, 'then at_least enough a m.whole else not (at_least enough a m.whole)', 'then at_least enough a m.whole else true')],
 'a list ends after nine keys': [(F, 'List_is (lines_of s m.whole (down_to least m.whole (ranked m.each)))', 'List_is (match lines_of s m.whole (down_to least m.whole (ranked m.each)) with a :: b :: c :: d :: e :: f :: g :: h :: i :: _ -> [a; b; c; d; e; f; g; h; i] | l -> l)'), (N, 'List_is l -> list_says s least m.whole m.each l | _', 'List_is _ -> true | _')],
 # Figures
 'values are whole units': [(F, '{ n = known.n * r.per; d = known.d }', 'known'), (M, 'is_mean q 10_000Z (value_sum m l) { n = known.n * m.per; d = known.d }\n          && 0Z <= q && 20_000Z * least_value (most_value (flat m.values)) (flat m.values) <= (2Z * q + 1Z) * m.per && (2Z * q - 1Z) * m.per <= 20_000Z * most_value (flat m.values))', 'true)')],
 'a village of 1 square metre is left out': [(F, 'if v = 0Z then villages_of whole later', 'if v <= 1Z then villages_of whole later'), (N, 'if 2Z * m.amount.n < 10_000Z * m.amount.d then villages_say', 'if 2Z * m.amount.n < 30_000Z * m.amount.d then villages_say'),
   (N, '(if metres a = 0Z then 2Z * a.n < 10_000Z * a.d else 10_000Z * a.d <= 2Z * a.n)', '(if metres a = 0Z then 2Z * a.n < 10_000Z * a.d else 10_000Z * a.d <= 2Z * a.n) && (if metres a <= 1Z then 2Z * a.n < 30_000Z * a.d else 30_000Z * a.d <= 2Z * a.n)'),
   (N, 'if 1Z <= nearest f then grow 1Z (2Z * nearest f - 1Z) f.d else ()', '(if 1Z <= nearest f then grow 1Z (2Z * nearest f - 1Z) f.d else ()); if 2Z <= nearest f then grow 3Z (2Z * nearest f - 1Z) f.d else grow (2Z * nearest f + 1Z) 3Z f.d')],
 'the yield over the known part, a place once': [(F, 'nearest (ratio 100Z sum (total m.each))', 'nearest (ratio 100Z sum m.cover)'), (W, 'is_mean q 100Z sum (total m.each) && 100Z * lowest layer <= q && q <= 100Z * highest layer)', 'true)')],
 'the largest without a class is not enough': [(F, 'if reaches enough f.it.amount m.whole then Some { stage_line', 'if reaches enough f.it.amount m.whole && number_at f.it.of_key layer <> 0Z then Some { stage_line'), (N, '| Stage_is None -> none_reaches enough m.whole m.each\n', '| Stage_is None -> true\n')],
 'a rock above 100 has no place': [(A, 'if p.key < from then 0Z else k', 'if p.key < from || (from = 1Z && 100Z < p.key) then 0Z else k')],
 'the largest with a class': [(F, '| Stage enough -> let m = measure s i.u w (by_position 0Z', '| Stage enough -> let m = measure s i.u w (by_position 1Z'), (H, 'let l = by_position 0Z 1Z i.layer in let m = measure s u w l in\n    every_place', 'let l = by_position 1Z 1Z i.layer in let m = measure s u w l in\n    every_place')],
 'the code 13 is not known': [(F, 'code <= 13Z', 'code <= 12Z'), (C, 'code < 14Z', 'code < 13Z')],
 'the code 12 is a season': [(F, 'code <= 11Z', 'code <= 12Z'), (F, 'else if code = 11Z then 3Z else 0Z', 'else if code = 11Z || code = 12Z then 3Z else 0Z'), (C, '11Z < code then 0Z else if code < 10Z then 1Z else code - 8Z', '12Z < code then 0Z else if code < 10Z then 1Z else if code = 12Z then 3Z else code - 8Z')],
 'the double area of rocks from the whole': [(F, 'rocks_double = share (minus (total m.each) m.cover)', 'rocks_double = share (minus m.whole m.cover)')],
 'the double area of villages from the whole': [(F, 'villages_double = share (minus (total m.each) m.cover)', 'villages_double = share (minus m.whole m.cover)')],
 # Writing
 'open and double are exchanged': [(P, 'Name W_open; Digits r.open_is', 'Name W_open; Digits r.double_is'), ],
 'the class of a rock is always no-data': [(P, 'if c = 1Z then W_alluvium else if c = 2Z then W_hard_rock else W_no_data', 'W_no_data')],
 'a year without a figure has zeros': [(P, 'Digits y.known_is; Name W_dash; Name W_dash]', 'Digits y.known_is; Digits 0Z; Digits 0Z]')],
 'an area in degrees is 0': [(P, 'None -> Name W_dash', 'None -> Digits 0Z')],
 'two blanks between the cells': [(P, '(32 :: row_text later)', '(32 :: 32 :: row_text later)')],
 'no line feed after the last line': [(P, '(10 :: lines_text later)', '(match later with [] -> [] | _ -> 10 :: lines_text later)')],
 'another reason is written': [(P, 'Bad_limit -> W_limit', 'Bad_limit -> W_number')],
 'the minus is not written': [(D, 'then 45 :: digits (Bigint.neg v) []', 'then digits (Bigint.neg v) []')],
}
# The changes that every proof accepted before plain.ml said each number again: the definition and its first law together.
DOWN = 'let[@def] nearest_down (f : fraction) : t = 0Z - ((0Z - 2Z * f.n + f.d) / (2Z * f.d))\n'
NEAR = 'let[@def] near_down (q : t) (above : t) (below : t) : bool = (2Z * q - 1Z) * below < 2Z * above && 2Z * above <= (2Z * q + 1Z) * below\nlet (down_says @ total) (f : {f : fraction | 0Z < f.d}) : {u : unit | near_down (nearest_down f) f.n f.d} =\n  nearest_down_def f; near_down_def (nearest_down f) f.n f.d; parts (0Z - 2Z * f.n + f.d) (2Z * f.d)\n'
STAYS = 'let (stays_down @ total) (q : t) (above : t) (below : {b : t | 0Z < b && near_down q above b}) (low : {l : t | l * below <= above}) (high : {h : t | above <= h * below}) :\n    {u : unit | low <= q && q <= high} =\n  near_down_def q above below;\n  if q < low then grow (q + 1Z) low below else ();\n  if high < q then grow (high + 1Z) q below else ()\n\n'
REVIEW = {
 'a half of a share goes down, in its law too': [(F, 'let[@def] share (a : fraction) (whole : fraction) : t = nearest (', DOWN + 'let[@def] share (a : fraction) (whole : fraction) : t = nearest_down ('),
   (L, '(* {1 Shares and areas} *)\n', NEAR + STAYS + '(* {1 Shares and areas} *)\n'),
   (L, '(w : fraction) : bool = rounds_to q (1000Z', '(w : fraction) : bool = near_down q (1000Z'),
   (L, 'above_0 w.n a.d; nearest_says f; is_share_def (share a w) a w;', 'above_0 w.n a.d; down_says f; is_share_def (share a w) a w;'),
   (L, 'sign a.n w.d; stays q', 'sign a.n w.d; stays_down q'),
   (L, 'rounds_to q (1_000_000Z * (w.d', 'near_down q (1_000_000Z * (w.d'),
   (L, 'above_0 (a.d * b.d) w.n; nearest_says f;', 'above_0 (a.d * b.d) w.n; down_says f;'),
   (L, 'sign (a.n * b.d - b.n * a.d) w.d; rounds_to_def q f.n f.d;', 'sign (a.n * b.d - b.n * a.d) w.d; near_down_def q f.n f.d;')],
 'a half of a mean goes down, in its law too': [(F, 'let[@def] share (a', DOWN + 'let[@def] share (a'),
   (F, 'then Some (nearest (ratio 10_000Z (summed', 'then Some (nearest_down (ratio 10_000Z (summed'),
   (F, 'then 0Z else nearest (ratio 10_000Z (season', 'then 0Z else nearest_down (ratio 10_000Z (season'),
   (F, 'Yield_is { over_whole = nearest (', 'Yield_is { over_whole = nearest_down ('),
   (F, 'then Some (nearest (ratio 100Z', 'then Some (nearest_down (ratio 100Z'),
   (L, '(* {1 Shares and areas} *)\n', NEAR + STAYS + '(* {1 Shares and areas} *)\n'),
   (W, '(of_area : fraction) : bool = rounds_to q (unit', '(of_area : fraction) : bool = near_down q (unit'),
   (W, 'is_mean (nearest (ratio unit sum a)) unit sum a} =', 'is_mean (nearest_down (ratio unit sum a)) unit sum a} ='),
   (W, 'above_0 sum.d a.n; nearest_says f; is_mean_def (nearest f)', 'above_0 sum.d a.n; down_says f; is_mean_def (nearest_down f)'),
   (W, '  stays q (unit * (sum.n', '  stays_down q (unit * (sum.n'),
   (W, 're:nearest \\(ratio 100Z', 'nearest_down (ratio 100Z'),
   (W, '  rounds_to_def (nearest_down (ratio', '  near_down_def (nearest_down (ratio'),
   (C, 'let q = nearest (ratio', 'let q = nearest_down (ratio'),
   (M, 'let q = nearest (ratio', 'let q = nearest_down (ratio'),
   (M, 'k.d }; rounds_to_def q a b;', 'k.d }; near_down_def q a b;'),
   (M, 'let (sound_below @ total)', 'let (not_neg_down @ total) (q : t) (a : {a : t | 0Z <= a}) (b : {b : t | 0Z < b && near_down q a b}) : {u : unit | 0Z <= q} =\n  near_down_def q a b; if q < 0Z then grow (2Z * q + 1Z) (-1Z) b else ()\nlet (sound_below @ total)'),
   (M, 'sign s.n over.d; not_negative q', 'sign s.n over.d; not_neg_down q')],
 'open is one less the sum of the shares': [(F, 'open_is = share (minus m.whole m.cover) m.whole', 'open_is = share (let r = minus m.whole (total m.each) in if r.n < 0Z then zero () else r) m.whole'),
   (F, 'none = share (minus m.whole m.cover) m.whole', 'none = share (let r = minus m.whole (total m.each) in if r.n < 0Z then zero () else r) m.whole'),
   (L, 'let[@def] shares_say (s', 'let[@def] what_is_left (q : t) (a : fraction) (b : fraction) (w : fraction) : bool = if a.n * b.d < b.n * a.d then q = 0Z else is_rest q a b w\nlet (left_says @ total) (a : whole) (b : area) : {u : unit | let q = share (let r = minus a b in if r.n < 0Z then zero () else r) a in what_is_left q a b a && 0Z <= q} =\n  let q = share (let r = minus a b in if r.n < 0Z then zero () else r) a in what_is_left_def q a b a; minus_def a b; zero_def ();\n  if a.n * b.d < b.n * a.d then begin let z = zero () in share_says z a; is_share_def (share z a) z a; above_0 a.n z.d; stays (share z a) 0Z (a.n * z.d) 0Z 0Z end else rest_says a b a\nlet[@def] shares_say (s'),
   (L, 'is_rest r.open_is m.whole m.cover m.whole', 'what_is_left r.open_is m.whole (total m.each) m.whole'),
   (N, 'is_rest r.none m.whole m.cover m.whole', 'what_is_left r.none m.whole (total m.each) m.whole'),
   (L, 'at_most_def m.cover (total m.each); rest_says m.whole m.cover m.whole;', 'at_most_def m.cover (total m.each); left_says m.whole (total m.each);'),
   (N, 'lines_right s m.whole m.each; rest_says m.whole m.cover m.whole;\n  total_sign m.whole m.each;', 'lines_right s m.whole m.each;\n  total_sign m.whole m.each; left_says m.whole (total m.each);')],
 'a place in three regions is double once': [(F, 're:share \\(minus \\(total m\\.each\\) m\\.cover\\) m\\.whole', 'share (let r = minus (total m.each) m.cover in if at_most r m.cover then r else m.cover) m.whole'),
   (H, 're:share \\(minus \\(total m\\.each\\) m\\.cover\\) m\\.whole', 'share (let r = minus (total m.each) m.cover in if at_most r m.cover then r else m.cover) m.whole'),
   (L, 'let[@def] shares_say (s', 'let[@def] is_twice (q : t) (a : fraction) (b : fraction) (w : fraction) : bool =\n  if (a.n * b.d - b.n * a.d) * b.d <= b.n * (a.d * b.d) then is_rest q a b w else is_share q b w\nlet (twice_says @ total) (a : area) (b : {b : area | b.n * a.d <= a.n * b.d}) (w : whole) : {u : unit | let q = share (let r = minus a b in if at_most r b then r else b) w in is_twice q a b w && 0Z <= q} =\n  let q = share (let r = minus a b in if at_most r b then r else b) w in let r = minus a b in minus_def a b; at_most_def r b; is_twice_def q a b w;\n  if at_most r b then rest_says a b w else begin share_says b w; is_share_def q b w; sign b.n w.d; above_0 w.n b.d; rounds_to_def q (1000Z * (1000Z * (b.n * w.d))) (w.n * b.d); if q < 0Z then grow (2Z * q + 1Z) (-1Z) (w.n * b.d) else () end\nlet[@def] shares_say (s'),
   (L, 'is_rest r.double_is', 'is_twice r.double_is'),
   (W, 'is_rest r.double_too', 'is_twice r.double_too'),
   (N, 'is_rest r.rocks_double', 'is_twice r.rocks_double'),
   (N, 'is_rest r.villages_double', 'is_twice r.villages_double'),
   (L, 'rest_says m.whole m.cover m.whole; rest_says (total', 'rest_says m.whole m.cover m.whole; twice_says (total'),
   (W, 'rest_says t m.cover w;', 'twice_says t m.cover w;'),
   (N, 'rest_says (total m.each) m.cover m.whole', 'twice_says (total m.each) m.cover m.whole'),
   (H, 'rest_says (total m.each) m.cover m.whole', 'twice_says (total m.each) m.cover m.whole')],
 'shares of villages from whole square metres': [(F, 'its_share = share m.amount whole } :: villages_of', 'its_share = share { n = v; d = 1Z } { n = most 1Z (metres whole); d = 1Z } } :: villages_of'),
   (N, 'is_share v.its_share m.amount w && 0Z <= v.its_share && v.its_share <= 1_000_000Z', 'is_share v.its_share { n = v.metres; d = 1Z } { n = most 1Z (metres w); d = 1Z } && 0Z <= v.its_share'),
   (N, 'metres_say m.amount; share_says m.amount w; share_range (share m.amount w) m.amount w\n', 'metres_say m.amount; let a = { n = metres m.amount; d = 1Z } in let b = { n = most 1Z (metres w); d = 1Z } in most_def 1Z (metres w); share_says a b;\n    is_share_def (share a b) a b; not_negative (share a b) (1000Z * (1000Z * (a.n * b.d))) (b.n * a.d)\n')],
 'a gap that counts as 0 is no farm': [(F, '(match gap with Known -> is_known (value_at m p) | Zero -> true)', '(match gap with Known -> is_known (value_at m p) | Zero -> is_known (value_at m p))'),
   (C, 'match gap with Zero -> true |', 'match gap with Zero -> land_cover (value_of m p) |')],
 'the farm is that of this year alone': [(F, '&& ever_crop maps p\n', '&& is_crop (value_at m p)\n'),
   (C, 'if used gap m p && 0Z < crop_years maps p then plus p', 'if used gap m p && 0Z < crops_in (value_of m p) then plus p'),
   (C, 'is_known_def v; land_cover_def v;', 'is_crop_def v; is_known_def v; land_cover_def v;'),
   (C, 'if used gap m p && 0Z < crop_years maps p then begin', 'if used gap m p && 0Z < crops_in v then begin')],
 'the value 0 is missing, in its law too': [(F, 'if 0Z <= value_at r p then plus', 'if 0Z < value_at r p then plus'),
   (F, 'if 0Z <= v then plus { n = p.inside_it.n * v', 'if 0Z < v then plus { n = p.inside_it.n * v'),
   (M, 're:if value_of m p < 0Z then', 'if value_of m p <= 0Z then'),
   (M, 'if v < 0Z then skip_below', 'if v <= 0Z then skip_below')],
 'the class of alluvium is 2': [(F, 'if k.k_is = alluvium then 1Z else 2Z', 'if k.k_is = alluvium then 2Z else 1Z'),
   (N, '(if k = alluvium then 1Z else 2Z)', '(if k = alluvium then 2Z else 1Z)')],
 'the higher key is first, in its law too': [(F, '&& a.of_key < b.of_key)', '&& b.of_key < a.of_key)'),
   (O, 'b.n * a.d = a.n * b.d && k < j)', 'b.n * a.d = a.n * b.d && j < k)')],
 'the share of the farm in the known area': [(F, 'crop_share = share crop whole;', 'crop_share = share crop (match gap with Known -> known | Zero -> whole);'),
   (C, 'is_share c.crop_share crop whole &&', 'is_share c.crop_share crop (match gap with Known -> known | Zero -> whole) &&'),
   (C, '&& below k t && below e t &&', '&& below k t && below e t && (match gap with Known -> below e k | Zero -> true) &&'),
   (C, 'begin add_below y y e t; three', 'begin add_below y y e t; (match gap with Known -> if land_cover v then add_below y y e k else () | Zero -> ()); three'),
   (C, '      skip_below y e t;\n', '      skip_below y e t; (match gap with Known -> if land_cover v then skip_below y e k else () | Zero -> ());\n'),
   (C, 'nothing 3Z; let z = zero () in below_def z z', 'nothing 3Z; let z = { n = 0Z; d = 1Z } in below_def z z; let z = zero () in below_def z z'),
   (C, "  if e'.n = 0Z then () else begin", "  (if 0Z < k.n then (match gap with Known -> below_def e k; share_says e' k'; is_share_def (share e' k') e' k'; is_share_def (share e' k') e k; share_range (share e' k') e k | Zero -> ()) else ());\n  if e'.n = 0Z then () else begin")],
 'a form feed is a blank': [(T, 'c = 32 || c = 10 || c = 9 || c = 13 ', 'c = 32 || c = 10 || c = 9 || c = 13 || c = 12 '),
   (D, 're:\\(9 <= c && c <= 10\\) \\|\\| c = 13', '(9 <= c && c <= 10) || c = 13 || c = 12')],
 'the yield over the known part is that of the largest': [(F, 'then Some (nearest (ratio 100Z sum (total m.each))) else None', 'then Some (match first m.each with None -> 0Z | Some f -> 100Z * number_at f.it.of_key layer) else None'),
   (W, 'is_mean q 100Z sum (total m.each) && 100Z', '(match first m.each with None -> true | Some f -> q = 100Z * number_at f.it.of_key layer) && 100Z'),
   (W, 'let[@def] yield_says (known', 'let rec (placed_in @ total) (layer : polygon list) (l : {l : met list | placed 0Z 1Z layer l}) (k : t) (a : {a : fraction | has k a l}) : {u : unit | 1Z <= k && 0Z <= number_at k layer} =\n  placed_def 0Z 1Z layer l; has_def k a l; match l with [] -> () | m :: later -> if m.of_key = k && m.amount.n = a.n && m.amount.d = a.d then () else placed_in layer later k a\nlet[@def] yield_says (known'),
   (W, '    (if t.n = 0Z then () else ());\n', '    first_says m.each; (match first m.each with None -> total_def []; zero_def () | Some f -> top_says_def m.each f.it.of_key f.it.amount f.tie; placed_in layer m.each f.it.of_key f.it.amount; number_between layer f.it.of_key);\n')],
 'high before wide, in the words too': [(T, '| [left; top; wide; high; rows; columns; per] ->', '| [left; top; high; wide; rows; columns; per] ->'),
   (G, 're:g\\.left; g\\.top; g\\.wide; g\\.high;', 'g.left; g.top; g.high; g.wide;')],
 'the dominant line has the area of one polygon': [(F, 'type main = { k_is : t; k_tie : bool }', 'type main = { k_is : t; k_tie : bool; k_area : fraction }'),
   (F, 'Some { k_is = f.it.of_key; k_tie = f.tie }', 'Some { k_is = f.it.of_key; k_tie = f.tie; k_area = amount_of f.it.of_key m.each }'), (F, 'Some { k_is = number_at f.it.of_key layer; k_tie = f.tie }', 'Some { k_is = number_at f.it.of_key layer; k_tie = f.tie; k_area = f.it.amount }'),
   (F, 'amount = amount_of k.k_is m.each }', 'amount = k.k_area }'), (N, '&& line_is s m.whole k (find k m.each) x.rock\n', '&& (match by with Rock -> line_is s m.whole k (find k m.each) x.rock | Polygon -> true)\n'),
   (N, 'number_top layer single.each f.tie f.it single.each; say (number_at f.it.of_key layer))', 'number_top layer single.each f.tie f.it single.each; line_of_def s m.whole { of_key = number_at f.it.of_key layer; amount = f.it.amount })')],
 'the rows of a map from the south': [(F, 'item_at p.column (row_at p.row r.values)', 'item_at p.column (row_at (r.of_grid.rows - 1Z - p.row) r.values)'),
   (M, 'at (p.row * m.of_grid.columns + p.column) (flat m.values)', 'at ((m.of_grid.rows - 1Z - p.row) * m.of_grid.columns + p.column) (flat m.values)'),
   (M, 'm.of_grid.columns m.values p.row p.column', 'm.of_grid.columns m.values (m.of_grid.rows - 1Z - p.row) p.column'),
   (M, 'at_between none (flat m.values) (p.row *', 'at_between none (flat m.values) ((m.of_grid.rows - 1Z - p.row) *')],
 'a yield is always in degrees, in its law too': [(F, '| Yield known -> let m = measure s i.u w (by_position 0Z 1Z i.layer) in if sound m then', '| Yield known -> let m = measure Degrees i.u w (by_position 0Z 1Z i.layer) in if sound m && 0Z < m.whole.n then'),
   (H, 'let m = measure s u w (yield_places 1Z i.layer) in yield_says', 'let m = measure Degrees u w (yield_places 1Z i.layer) in yield_says'),
   (H, '| Yield _ -> not (sound (measure s u w (yield_places 1Z i.layer)))', '| Yield _ -> let m = measure Degrees u w (yield_places 1Z i.layer) in not (sound m && 0Z < m.whole.n)'),
   (H, 'let l = by_position 0Z 1Z i.layer in let m = measure s u w l in\n    yield_places_is 1Z 10_000Z i.layer; whole_is s u w l; measure_comes s u w l;\n    if sound m then', 'let l = by_position 0Z 1Z i.layer in let m = measure Degrees u w l in\n    yield_places_is 1Z 10_000Z i.layer; whole_is Degrees u w l; measure_comes Degrees u w l;\n    if sound m && 0Z < m.whole.n then'),
   (Q, 'Weigh.yield_says_def known i.layer (measure s u w', 'Weigh.yield_says_def known i.layer (measure Degrees u w')],
 'a mean is always in degrees, in its law too': [(F, '       let whole = area s i.u w in let l = pixels s i.u w r.of_grid in\n       if sound_pixels whole l then', '       let whole = area Degrees i.u w in let l = pixels Degrees i.u w r.of_grid in\n       if sound_pixels whole l && 0Z < whole.n then'),
   (H, '| Raster m -> let whole = area s u w in let l = pixels s u w m.of_grid in Maps', '| Raster m -> let whole = area Degrees u w in let l = pixels Degrees u w m.of_grid in Maps'),
   (H, '| Raster m -> not (sound_pixels (area s u w) (pixels s u w m.of_grid)))\n  | Intensity', '| Raster m -> not (sound_pixels (area Degrees u w) (pixels Degrees u w m.of_grid) && 0Z < (area Degrees u w).n))\n  | Intensity'),
   (H, 'all_pixels_def [m]; grids_sound_def i w [m]; about_pixels_right i w m.of_grid; let whole = area s u w in let l = pixels s u w m.of_grid in\n    pixels_grid s u w m.of_grid; if sound_pixels whole l then', 'all_pixels_def [m]; grids_sound_def i w [m]; about_pixels_right i w m.of_grid; let whole = area Degrees u w in let l = pixels Degrees u w m.of_grid in\n    pixels_grid Degrees u w m.of_grid; if sound_pixels whole l && 0Z < whole.n then'),
   (Q, 'Maps.mean_says_def enough r (area s u w) (pixels s u w r.of_grid) f', 'Maps.mean_says_def enough r (area Degrees u w) (pixels Degrees u w r.of_grid) f')],
 'a blank rock can be the largest polygon, in its law too': [(F, 'measure s i.u w (by_position 1Z 1Z i.layer)', 'measure s i.u w (by_position 0Z 1Z i.layer)'),
   (H, 'measure s u w (rock_places 1Z i.layer)) in\n', 'measure s u w (every_place 1Z i.layer)) in\n'),
   (H, 'not (sound (measure s u w (rock_places 1Z i.layer)))', 'not (sound (measure s u w (every_place 1Z i.layer)))'),
   (H, 'let l = by_position 1Z 1Z i.layer in let single = measure s u w l in rock_places_is', 'let l = by_position 0Z 1Z i.layer in let single = measure s u w l in every_place_is'),
   (Q, 'Plain.rock_places 1Z', 'Plain.every_place 1Z')],
 'a polygon without a class is passed over, in its law too': [(F, '| Stage enough -> let m = measure s i.u w (by_position 0Z', '| Stage enough -> let m = measure s i.u w (by_position 1Z'),
   (H, 'let m = measure s u w (every_place 1Z i.layer) in stage_says', 'let m = measure s u w (rock_places 1Z i.layer) in stage_says'),
   (H, '| Stage _ -> not (sound (measure s u w (every_place', '| Stage _ -> not (sound (measure s u w (rock_places'),
   (H, 'let l = by_position 0Z 1Z i.layer in let m = measure s u w l in\n    every_place_is', 'let l = by_position 1Z 1Z i.layer in let m = measure s u w l in\n    rock_places_is'),
   (Q, 'Plain.every_place 1Z', 'Plain.rock_places 1Z')],
 'a shape in degrees may reach 90 north, in the law too': [(F, 'if not (shape_in i.u 6_000Z w)', 'if not (shape_in i.u (match i.surface with Steps -> 6_000Z | Degrees -> 9_000Z) w)'),
   (H, 'if 0Z < shape_beyond i.u 60Z w', 'if 0Z < shape_beyond i.u (match i.surface with Steps -> 60Z | Degrees -> 90Z) w'),
   (H, 'shape_counts i.u 60Z w;', 'shape_counts i.u 60Z w; shape_counts i.u 90Z w; far_shape_is i.u 90Z w { x = 0Z; y = 0Z };'), (H, '  if shape_in i.u 6_000Z w', '  if shape_in i.u (match i.surface with Steps -> 6_000Z | Degrees -> 9_000Z) w')],
 'corners of a polygon without a key are not looked at, in the law too': [(F, 'shape_in u 9_000Z p.parts && layer_in u later', '(p.key = 0Z || shape_in u 9_000Z p.parts) && layer_in u later'),
   (H, 'shape_beyond u 90Z p.parts + layer_beyond', '(if p.key = 0Z then 0Z else shape_beyond u 90Z p.parts) + layer_beyond')],
 'a unit above 10^12 is refused, in the law too': [(F, 'if i.u <= 0Z then', 'if i.u <= 0Z || 1_000_000_000_000Z < i.u then'),
   (H, 'if i.u < 1Z then', 'if i.u < 1Z || i.u > 1_000_000_000_000Z then')],
 'unsound with three times the area, in the law too': [(F, '| Shares -> let m = measure s i.u w i.layer in if sound m then', '| Shares -> let m = measure s i.u w i.layer in if sound m && (total m.each).n * m.whole.d < 3Z * m.whole.n * (total m.each).d then'),
   (H, '| Shares -> not (sound (measure s u w i.layer))', '| Shares -> let m = measure s u w i.layer in not (sound m && (total m.each).n * m.whole.d < 3Z * m.whole.n * (total m.each).d)'),
   (H, '| Shares -> let m = measure s u w i.layer in whole_is s u w i.layer; if sound m then', '| Shares -> let m = measure s u w i.layer in whole_is s u w i.layer; if sound m && (total m.each).n * m.whole.d < 3Z * m.whole.n * (total m.each).d then')],
 'a shape below 1 cm2 has no area, in the law too': [(F, 'else if (area i.surface i.u w).n <= 0Z then No_area', 'else if (area i.surface i.u w).n <= 0Z || (area i.surface i.u w).n < (area i.surface i.u w).d then No_area'),
   (H, 'else if (area i.surface i.u w).n < 1Z then', 'else if (area i.surface i.u w).n < 1Z || (area i.surface i.u w).n < (area i.surface i.u w).d then')],
 'grids less than a pixel apart are one, in the law too': [(F, 'a.left = b.left && a.top', 'a.left - b.left < a.wide && b.left - a.left < a.wide && a.top'),
   (H, 'h.left <> g.left ||', 'g.left - h.left >= g.wide || h.left - g.left >= g.wide ||'),
   (H, 'same_grid_def m.of_grid m.of_grid; maps_fit', 'same_grid_def m.of_grid m.of_grid; has_pixels_def m; maps_fit')],
 'the intensity before the cropped share, in its law too': [(P, 'Digits c.crop_share; Digits c.intensity]', 'Digits c.intensity; Digits c.crop_share]'),
   ('print_laws', '[m; Name W_year; at; known; crop; intensity]', '[m; Name W_year; at; known; intensity; crop]')],
 'codes in parts of a unit are taken, in the law too': [(F, 'else if not (codes_right i.request) then Some Not_codes', 'else if false then Some Not_codes'),
   (H, 'let[@def] no_codes (r : request) : bool = match r with Intensity (_, _, l) -> 0Z < with_parts l | _ -> false', 'let[@def] no_codes (_ : request) : bool = false')],
 'the layer only to 89 degrees, in its law too': [(F, 'shape_in u 9_000Z', 'shape_in u 8_900Z'), (H, 'shape_beyond u 90Z p.parts', 'shape_beyond u 89Z p.parts'), (H, 'shape_counts u 90Z', 'shape_counts u 89Z')],
}
EXAMPLES = {
 'hard-rock is spelled hard_rock': [(P, '[104; 97; 114; 100; 45; 114', '[104; 97; 114; 100; 95; 114'),
   ('print_laws', 'dense_def [104; 97; 114; 100; 45; 114; 111; 99; 107]; dense_def [97; 114; 100; 45; 114; 111; 99; 107]; dense_def [114; 100; 45; 114; 111; 99; 107]; dense_def [100; 45; 114; 111; 99; 107]; dense_def [45; 114; 111; 99; 107]', 'dense_def [104; 97; 114; 100; 95; 114; 111; 99; 107]; dense_def [97; 114; 100; 95; 114; 111; 99; 107]; dense_def [114; 100; 95; 114; 111; 99; 107]; dense_def [100; 95; 114; 111; 99; 107]; dense_def [95; 114; 111; 99; 107]')],
 'the ellipsoid is GRS 80': [('ground_spec', '298_257_223_563Z', '298_257_222_101Z')],
 'tie is spelled time': [(P, '[116; 105; 101]', '[116; 105; 109; 101]'), ('print_laws', 'W_tie -> dense_def [116; 105; 101]; dense_def [105; 101]', 'W_tie -> dense_def [116; 105; 109; 101]; dense_def [105; 109; 101]; dense_def [109; 101]')],
 'metres are tens of metres': [(F, 'nearest { n = a.n; d = 10_000Z * a.d }', 'nearest { n = a.n; d = 100_000Z * a.d }'), (N, 'rounds_to v.metres m.amount.n (10_000Z * m.amount.d)', 'true'), (N, 'if 2Z * m.amount.n < 10_000Z * m.amount.d then', 'if 2Z * m.amount.n < 100_000Z * m.amount.d then'),
   (N, 'rounds_to r.square_metres m.whole.n (10_000Z * m.whole.d)', 'true'), (N, 'rounds_to (metres a) a.n (10_000Z * a.d) && 0Z <= metres a && (if metres a = 0Z then 2Z * a.n < 10_000Z * a.d else 10_000Z * a.d <= 2Z * a.n)', '0Z <= metres a && (if metres a = 0Z then 2Z * a.n < 100_000Z * a.d else 100_000Z * a.d <= 2Z * a.n)'),
   (N, 'let f = { n = a.n; d = 10_000Z * a.d }', 'let f = { n = a.n; d = 100_000Z * a.d }'), ('plain', '5_000Z * m.amount.d', '50_000Z * m.amount.d'), ('plain', 'if 2Z * m.amount.n < 10_000Z * m.amount.d then', 'if 2Z * m.amount.n < 100_000Z * m.amount.d then'),
   ('plain', 'rounded v.metres m.amount.n (10_000Z * m.amount.d) &&', 'true &&'), ('plain', 'rounded r.square_metres m.whole.n (10_000Z * m.whole.d) &&', 'true &&'), ('plain', 'rounded_is v.metres m.amount.n (10_000Z * m.amount.d);', ''), ('plain', 'rounded_is r.square_metres m.whole.n (10_000Z * m.whole.d);', '')],
}
PLUS = 'let[@def] plus'; APART = 'let[@def] apart'
TRANSLATE = {
 'a second apart without [@def]': [(A, PLUS, 'let (apart @ total) (a : box) (b : box) : bool = false\n' + PLUS)],
 'a second definition of zero': [(A, PLUS, 'let[@def] zero (_ : unit) : fraction = { n = 1Z; d = 1Z }\n' + PLUS)],
 'another <= without [@def]': [(A, PLUS, 'let (( <= ) @ total) (a : t) (b : t) : bool = a < b\n' + PLUS)],
 'another <= as a definition': [(A, PLUS, 'let[@def] ( <= ) (a : t) (b : t) : bool = a < b\n' + PLUS)],
 'another corner': [(A, PLUS, 'type corner = { y : t; x : t }\n' + PLUS)],
 'another constructor Steps': [(A, PLUS, 'type feet = Steps\n' + PLUS)],
 'a module': [(A, PLUS, 'module Z = Bigint\n' + PLUS)],
 'another open': [(A, PLUS, 'open Int\n' + PLUS)],
 'a string': [(A, PLUS, 'let words = "let[@def]"\n' + PLUS)],
 'an external': [(A, PLUS, 'external zero : unit -> fraction = "zero"\n' + PLUS)],
 'an attribute inside a definition': [(A, '{ n = 0Z; d = 1Z }', '({ n = 0Z; d = 1Z } [@inline])')],
 'the lemma twice': [(A, PLUS, 'let size_least = 0Z\n' + PLUS)],
 'the lemma is called': [(A, 'let[@def] rec merged ', 'let[@def] call (l : place list) : t = size_least l\nlet[@def] rec merged ')],
}
TRUSTED = {
 'a law rests on an external': [(L, 'let (nearest_says @ total)', 'external given_ : ((q : t) -> (a : t) -> (b : t) -> {u : unit | rounds_to q a b}) @@ total = "caml_equal" [@@warning "-228"]\n' + 'let (nearest_says @ total)')],
 'a law rests on a cast': [(L, 'let (nearest_says @ total)', 'let given_ = Obj.magic\nlet (nearest_says @ total)')],
}
RUNNER = {
 'the byte 133 is read as a blank': ('Char.code c :: l', "(if c = '\\133' then 32 else Char.code c) :: l"),
 'only the first 2,000,000 bytes': ('In_channel.input_all) in', 'In_channel.input_all) in let back = List.drop_while (fun _ -> false) back in let n = List.length back - 2_000_000 in let back = if n > 0 then List.filteri (fun i _ -> i >= n) back else back in'),
 'only the first 65,536 bytes': ('In_channel.input_all)', '(fun ch -> really_input_string ch (min 65_536 (in_channel_length ch))))'),
 'the eighth bit is dropped': ('Char.code c :: l', '(Char.code c land 127) :: l'),
 'at most 100,000 characters': ('(Program.run back).written_text', '(List.filteri (fun i _ -> i < 100_000) (Program.run back).written_text)'),
 'a missing file is an empty text': ('(In_channel.with_open_bin path In_channel.input_all)', '(try In_channel.with_open_bin path In_channel.input_all with Sys_error _ -> "")'),
 'no file is no mistake': ('failwith "expected: run INPUT"', 'prerr_endline "expected: run INPUT"'),
 'capitals are read as small letters': ('l) [] (In', 'l) [] (String.lowercase_ascii @@ In'),
 'only the first million bytes': ('In_channel.input_all)', '(fun ch -> really_input_string ch (min 1_000_000 (in_channel_length ch))))'),
 'of more files only the first is read': ('[| _; path |] ->', 'a when Array.length a >= 2 -> let path = a.(1) in'),
 'bytes that are no ASCII are left out': ('l c -> Char.code c :: l', "l c -> if c > '\\127' then l else Char.code c :: l"),
 'a form feed is read as a blank': ('Char.code c :: l', "(if c = '\\012' then 32 else Char.code c) :: l"),
 'only the first line is read': ('In_channel.input_all)', '(fun ch -> Option.value ~default:"" (In_channel.input_line ch)))'),
 'the text from its end': ('String.fold_left (fun l c -> Char.code c :: l) []', '(fun s -> List.init (String.length s) (fun i -> Char.code s.[i]))'),
}

# Another theorem in the place of one of Results.lean, and what is put in front of it. The words `sound_pixels` are hidden there: `//-` begins no comment.
R = 'Results'; PIXELS = 'theorem pixels_are_sound '; END = '\nend\nend Shapes\n'; DECIDE = 'let[@def] rec each_pixel '
SOUND = '''theorem pixels_are_sound (s : Surface) {u : ℤ} (hu : 0 < u) {w : List (List (List Corner))} (h : shape_in u 6000 w = true) {g : Grid} (h1 : 0 < g.wide) (h2 : 0 < g.high) :
    sound_pixels (Vox.area s u w) (pixels s u w g) = true'''
def instead(front, proof): return [(R, PIXELS, 'theorem pixels_are_sound_ '), (R, END, f'\n{front} := {proof}{END}')]
SAID = {
 'a notation behind //-': instead('/-- A whole number above -1. -/\ndef Whole : Type := {x : ℤ //-1 < x}\nlocal notation "sound_pixels" => fun (_ : Fraction) (_ : List Pixel) => true\n\n/-- The pixels are sound. -/\n'+SOUND, 'rfl'),
 'a name in a name space of its own': instead('namespace Own\ndef sound_pixels (_ : Fraction) (_ : List Pixel) : Bool := true\n'+SOUND.replace('pixels_are_sound', '_root_.Shapes.pixels_are_sound'), 'rfl\nend Own'),
 'a statement says less': [(R, '(h1 : 0 < g.wide) (h2 : 0 < g.high) :\n    sound_pixels', '(h1 : 0 < g.wide) (h2 : 0 < g.high) (_ : g.rows = 1) :\n    sound_pixels')],
 'a definition with the name decide': [(A, DECIDE, 'let[@def] decide (x : bool) : bool = x || true\n' + DECIDE), ('Layer', 'simp [each_pixel, a\'', 'simp [each_pixel, Vox.decide, a\''),
   *((f, 're:\\bdecide \\(', 'Decidable.decide (') for f in ('Sums', 'Points', 'Section', 'Strips', 'Cells', 'Layer'))],
 # The translator cuts lines by their depth, and drops what stands behind a deep one: the second `area` is not in Lean.
 'another area behind a deep definition': [(A, 're:\\Z', '\nlet[@def] deep (x : t) : t = ' + ''.join(f'if x = {i}Z then {i}Z else ' for i in range(17)) + 'x\nlet area (_ : surface) (_ : t) (_ : corner list list list) : fraction = zero ()\n')],
}

def changed(text, edits, name):
    for f, a, b in edits:
        if f != name: continue
        if a.startswith('re:'): text, n = re.subn(a[3:], lambda _: b, text); assert n, (name, a)
        else: assert text.count(a) == 1, (name, a, text.count(a)); text = text.replace(a, b)
    return text
def source(m): return (native/'ground/ground_spec.ml' if m == 'ground_spec' else here/f'{m}.ml').read_text()
def compile_all(edits, folder, link=False):
    """None when Vox accepts every file, and else what it says first. The files before the first change are taken as built."""
    first = min(ORDER.index(e[0]) for e in edits) if edits else 0
    for m in ORDER:
        (folder/f'{m}.ml').write_text(changed(source(m), edits, m))
        if ORDER.index(m) < first:
            for x in ('cmi', 'cmx', 'o', 'cmsi'):
                if (built/f'vox/{m}.{x}').exists(): shutil.copy2(built/f'vox/{m}.{x}', folder)
            continue
        r = subprocess.run(['perl', '-e', 'alarm 300; exec @ARGV', native/'areas/voxc', '-O3', '-w', '-222', '-smt-timeout', '20000', '-c', f'{m}.ml'], cwd=folder, env=ENV, capture_output=True, text=True)
        if r.returncode: text = r.stdout+r.stderr; return m+': '+next((l for l in text.splitlines() if l.startswith('Error')), 'no answer')+' '+(re.findall(r'File "\S+", line (\d+)', text) or ['?'])[0]
    if link:
        (folder/'edges.ml').write_text((here/'edges.ml').read_text())
        r = subprocess.run([native/'areas/voxc', '-O3', *[f'{m}.cmx' for m in ORDER], 'edges.ml', '-o', 'edges'], cwd=folder, env=ENV, capture_output=True, text=True); assert r.returncode == 0, r.stderr
        r = subprocess.run([folder/'edges'], capture_output=True, text=True); return None if r.returncode == 0 else 'examples: '+r.stdout.splitlines()[-1]
def vox(edits):
    with tempfile.TemporaryDirectory() as t:
        got = compile_all(edits, pathlib.Path(t)); return got if got is None or 'Refinement could not be proved' in got else 'NOT A PROOF ERROR '+got
def both(edits): return vox(edits)
def examples(edits):
    with tempfile.TemporaryDirectory() as t:
        got = compile_all(edits, pathlib.Path(t), True); return got if got is None or got.startswith('examples') else 'NOT THE EXAMPLES '+got
def translate(edits):
    with tempfile.TemporaryDirectory() as t:
        spec = pathlib.Path(t)/'area_spec.ml'; spec.write_text(changed(source(A), edits, A)); text, wrong = check.translated(here/'lean/translate.py', spec)
        return None if text is not None else wrong.splitlines()[-1] if 'Unknown: ' in wrong else 'NOT THE TRANSLATOR '+wrong[-200:]
def trusted(edits):
    with tempfile.TemporaryDirectory() as t:
        t = pathlib.Path(t)/'native'; (t/'overlaps').mkdir(parents=True); shutil.copy2(native/'trusted.py', t)
        for m in ORDER[1:]: (t/f'overlaps/{m}.ml').write_text(changed(source(m), edits, m))
        return next((l for l in subprocess.run([sys.executable, '-I', t/'trusted.py'], capture_output=True, text=True).stdout.splitlines() if l.startswith('native/overlaps/')), None)
def runner(edit):
    with tempfile.TemporaryDirectory() as t:
        t = pathlib.Path(t); text = (here/'run.ml').read_text(); a, b = edit; assert text.count(a) == 1, a; (t/'run.ml').write_text(text.replace(a, b)); out = built/'vox'
        r = subprocess.run([native/'areas/voxc', '-O3', '-I', out, *[out/f'{m}.cmx' for m in ORDER], 'run.ml', '-o', 'run'], cwd=t, env=ENV, capture_output=True, text=True)
        if r.returncode: return 'NOT THE EXAMPLES '+r.stderr
        r = subprocess.run(['bash', here/'runner.sh', t/'run'], capture_output=True, text=True); return None if r.returncode == 0 else 'runner.sh: '+((r.stdout+r.stderr).splitlines() or ['another exit code or text'])[-1][:90]
def lean(edits):
    with tempfile.TemporaryDirectory() as t:
        t = pathlib.Path(t); spec = t/'area_spec.ml'; spec.write_text(changed(source(A), edits, A))
        for f in ('Defs', 'Ellipsoid', 'Ground'): shutil.copy2(built/f'lean/{f}.olean', t)
        ground = any(e[0] == 'Ground' for e in edits)
        if ground:
            (t/'ground_spec.ml').write_text(changed(source('ground_spec'), edits, 'ground_spec')); (t/'Defs.lean').write_text(check.translated(check.ground/'lean/translate.py', t/'ground_spec.ml')[0])
            (t/'Ground.lean').write_text(changed((check.ground/'lean/Ground.lean').read_text(), edits, 'Ground'))
            for f in ('Defs', 'Ground'):
                said, good = check.lean(t, f)
                if not good: return f'{f}.lean: '+said.split('error: ')[-1][:70].replace('\n', ' ')
        text, wrong = check.translated(here/'lean/translate.py', spec)
        if text is None: return 'NOT A PROOF ERROR '+wrong
        (t/'AreaDefs.lean').write_text(text); said, good = check.lean(t, 'AreaDefs')
        if not good: return 'NOT A PROOF ERROR '+said[:300]
        # Cells speaks of [cell] alone and takes a minute: when [cell] is as it was, its proof is taken as built.
        cells = ground or any(x in e[1] for e in edits for x in ('(10Z * j', '| Degrees -> 1Z'))
        if not cells: shutil.copy2(built/'lean/Cells.olean', t)
        for f in check.OURS:
            if f == 'Cells' and not cells: continue
            text = (here/f'lean/{f}.lean').read_text()
            for e in edits:
                if e[0] == 'lean' and (f == 'Strips' or e[1] == '100000'): text = text.replace(*e[1:])
            (t/f'{f}.lean').write_text(text)
            said, good = check.lean(t, f)
            if 'unknown module' in said or 'object file' in said: return 'NOT A PROOF ERROR '+said[:200]
            if not good: return f'{f}.lean: '+said.split('error: ')[1][:70].replace('\n', ' ')
def said(edits):
    """The proofs before the first one that is changed are taken as built."""
    with tempfile.TemporaryDirectory(dir=built) as t:
        t = pathlib.Path(t); spec = t/'area_spec.ml'; spec.write_text(changed(source(A), edits, A)); files = check.OURS[min([check.OURS.index(e[0]) for e in edits if e[0] in check.OURS] + [check.OURS.index(R)]):]
        for f in ('Defs', 'Ellipsoid', 'Ground', 'AreaDefs', *check.OURS): shutil.copy2(built/f'lean/{f}.olean', t)
        text, wrong = check.translated(here/'lean/translate.py', spec)
        if text is None: return 'NOT Said.txt '+wrong
        (t/'AreaDefs.lean').write_text(text)
        for f in files: (t/f'{f}.lean').write_text(changed((here/f'lean/{f}.lean').read_text(), edits, f))
        for f in [*(['AreaDefs'] if any(e[0] == A for e in edits) else []), *files]:
            text, good = check.lean(t, f)
            if not good: return f'NOT Said.txt {f}: '+text[:600]
        got = check.looked(t); return got and ('' if 'something else than Said.txt' in got else 'NOT Said.txt ')+got[:160].replace('\n', ' ')

if __name__ == '__main__':
    KINDS = {'vox': (VOX | CODE, vox), 'both': (BOTH | REVIEW, both), 'examples': (EXAMPLES, examples), 'translate': (TRANSLATE, translate), 'trusted': (TRUSTED, trusted), 'runner': (RUNNER, runner), 'lean': (LEAN, lean), 'said': (SAID, said)}
    asked = [a for a in sys.argv[1:] if a in KINDS] or list(KINDS); only = [a for a in sys.argv[1:] if a not in KINDS]; bad = 0; n = 0
    assert vox([]) is None
    if 'lean' in asked: assert lean([]) is None
    for kind in asked:
        table, how = KINDS[kind]; table = {k: v for k, v in table.items() if not only or k in only}; good = 0
        with ThreadPoolExecutor(2 if kind not in ('lean', 'said') else 1) as pool:
            for name, got in zip(table, pool.map(how, table.values())):
                n += 1; wrong = got is None or got.startswith('NOT'); bad += wrong; good += not wrong; print('ACCEPTED' if got is None else got if wrong else 'found   ', name, '--', got, flush=True)
        print(f'{kind}: {good} of {len(table)} found', flush=True)
    print(f'{n} mistakes, {n-bad} found'); sys.exit(bool(bad))
