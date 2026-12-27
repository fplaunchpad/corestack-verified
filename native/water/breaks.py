"""Deliberate mistakes, one at a time, in the code, in the definition, or the same one in both. Vox
has to reject each with a proof that fails. A change of the runner, which is not proved, has to stop
it from reading the input or to change its text. Needs build.sh first; about a minute and a half with
3 workers.

    breaks.py [WORD]         only the mistakes with this word"""
import importlib.util, pathlib, random, re, shutil, subprocess, sys, tempfile
from concurrent.futures import ThreadPoolExecutor
here = pathlib.Path(__file__).resolve().parent; built = here.parent/'build/water/obj'
PROVED = ['water_groups', 'water_spec', 'water_valid', 'water_laws', 'water_accept', 'water_second', 'water_refused', 'water_figures', 'water_whole', 'water_text', 'water_kernel']
B, S, V, L, A, E, G, F, W, T, K = PROVED; R = 'run'

# By the kind of hole that would let them through: the places in the files, and the law or function
# whose proof has to fail.
KINDS = {
 'Other mistakes': {
  'gives 0 for a missing total of a body': ([(K, 'if gone then (-1Z) else sum_list', 'if gone then 0Z else sum_list')], 'total_of'),
  'swaps the two values of gaps': ([(K, 'if i.gaps = 0 then not (some_of', 'if i.gaps = 1 then not (some_of')], 'total_of'),
  'takes the pixels of one body for another': ([(B, 'let after = sort key mid high (half key (mid - 1) false l) rest', 'let after = sort key mid high (half key (mid - 1) true l) rest')], 'sort'),
  'loses a body at the middle': ([(B, 'sort key low mid (half key (mid - 1) true l) after', 'sort key low (mid - 1) (half key (mid - 1) true l) after')], 'sort'),
  'skips the last body': ([(K, 'sort x.body 1 (Iarray.length i.lists + 1)', 'sort x.body 1 (Iarray.length i.lists)')], 'pieces_of'),
  'skips the last pixel': ([(K, 'sort x.body 1 (Iarray.length i.lists + 1) (down (size x)) []', 'sort x.body 1 (Iarray.length i.lists + 1) (down (size x - 1)) []')], 'pieces_of'),
  'swaps rabi and zaid': ([(K, 'let zaid = total_of i b g (Area (Zaid, y)) in', 'let zaid = total_of i b g (Area (Rabi, y)) in')], 'years_of'),
  'counts all pixels for each watershed': ([(K, 'sum_list i.years x (Held w) t g', 'sum_list i.years x Everywhere t g')], 'part_of'),
  'has 0 for a watershed without a body': ([(K, 'else if w = 0 || i.bare = 1 || s.some_part then s.parts', 'else if true then s.parts')], 'shed_total_of'),
  'gives each watershed the areas of the one before': ([(K, 'let a = shed_areas_of i gs l (w + 1) in', 'let a = shed_areas_of i gs l w in')], 'sheds_of'),
  'forgets the last year': ([(K, '  if y < i.years then\n    let kharif = total_of', '  if y < i.years - 1 then\n    let kharif = total_of')], 'years_of'),
  'asks only the first pixel whether a body has data': ([(K, 'some_list i.years x q g', '(match g with p :: _ -> holds i.years x q p | [] -> false)')], 'some_of'),
  'asks for the areas of the next body': ([(K, 'let each = years_of i b g 0 in', 'let each = years_of i (b + 1) g 0 in')], 'bodies_of'),
  'puts the largest body number in no group': ([(B, '(mid - 1) false mid high l rest', '(mid - 1) true mid high l rest')], 'sort'),
  'keeps the extent of a body for its watershed': ([(K, 'let extent = shed_total_of i gs l w Extent in', 'let extent = shed_total_of i gs l w (Area (Kharif, 0)) in')], 'shed_areas_of'),
  'definition divides a part by the number of watersheds': ([(S, 'then equal_part t (Iarray.length l) (e - 1)', 'then equal_part t (1 + Iarray.length l) (e - 1)')], 'by_shed_step'),
  'definition takes the oldest year for the extent of a layer': ([(S, 'then share (big l.area (y - 1) (b - 1)) (big l.k (y - 1) (b - 1))', 'then (if 1 < y && 0 < cell l.area 0 (b - 1) && 0 < cell l.k 0 (b - 1) then share (big l.area 0 (b - 1)) (big l.k 0 (b - 1)) else share (big l.area (y - 1) (b - 1)) (big l.k (y - 1) (b - 1)))')], 'newest_is'),
  'refuses a list with two 0s': ([(V, '(item l (m - 1) = 0 || not (listed l (item l (m - 1)) (m - 1)))', 'not (listed l (item l (m - 1)) (m - 1))')], 'once_from'),
  'refuses a number at its limit': ([(V, 'item a (k - 1) <= high', 'item a (k - 1) < high')], 'within_from'),
  'refuses a pixel in 0 that its body does not list': ([(V, '(item x.holder (k - 1) = 0\n     || (match', '((match')], 'holders_from'),
  'accepts any body number': ([(V, 'full x.body (size x) 1 (Iarray.length i.lists)', 'full x.body (size x) 0 (Iarray.length i.lists)')], 'pixel_ok'),
  'allows no difference between area and share': ([(V, '(Bigint.add 1_000_000Z extent)', '0Z')], 'find_layer'),
  'definition has water in zaid only for class 3': ([(S, '| Rabi -> c = 3 || c = 4', '| Rabi -> c = 3')], 'seasons_nest'),
  'definition leaves the last year out of the extent': ([(S, '| Extent -> ever_wet x p n', '| Extent -> ever_wet x p (n - 1)')], 'seasons_nest'),
  'definition loses what the division leaves': ([(S, '(Bigint.sub (Bigint.add t (Bigint.of_int m)) (Bigint.of_int (1 + e)))', 't')], 'one_part'),
  'definition gives nothing for pixels in 0 outside the list': ([(S, 'i.split = 1 && some i.years x b (Lies w) (size x)', 'false')], 'portions_held'),
  'accepts split 1 for a layer': ([(V, 'i.split = 0\n  && full l.given', 'full l.given')], 'body_shared_out'),
  'puts 500 m2 in the lowest class': ([(S, 'more 5_000_000Z extent', 'more 5_000_001Z extent')], 'class_is'),
  'takes a total area of 0 for an extent': ([(S, 'else if 0 < item l.whole (b - 1) then', 'else if true then')], 'newest_is'),
 },
 'Refuses everything': {
  'allows a little less than the difference of section 5': ([(V, '(Bigint.add 1_000_000Z extent)', '(Bigint.add 999_999Z extent)')], 'find_layer'),
  'layer must have a total area': ([(V, 'full l.whole (Iarray.length i.lists) (-1)', 'full l.whole (Iarray.length i.lists) 0')], 'layer_ok'),
  'takes only a body of one watershed': ([(V, 'Iarray.length l <= 100', 'Iarray.length l <= 1')], 'bad_list'),
  'refuses everything': ([(V, '  1 <= i.years && i.years <= 100', '  false && 1 <= i.years && i.years <= 100')], 'find_common'),
  'refuses more than 1,000 bodies': ([(V, '  1 <= i.years && i.years <= 100', '  Iarray.length i.lists <= 1_000 && 1 <= i.years && i.years <= 100')], 'find_common'),
  'refuses gaps 1': ([(V, '&& zero_or_one i.gaps', '&& i.gaps = 0')], 'find_common'),
  'code refuses everything': ([(K, '  if good_common i then\n', '  if false && good_common i then\n')], 'answer_of'),
  'refuses a pixel of the largest area': ([(V, 'full x.ground (size x) 10_000 2_000_000_000', 'full x.ground (size x) 10_000 1_999_999_999')], 'pixel_ok'),
 },
 'Empty after a refusal': {
  'no figures of 8b when one table has a gap': ([(S, 'let[@def] shed_result (i : input) (w : int) (a : areas) : shed_result =\n  { water = a;', 'let[@def] shed_result (i : input) (w : int) (a : areas) : shed_result =\n  { water = (if cell i.cropped.triple 0 (w - 1) = -1 then { each = []; extent = a.extent } else a);')], 'shed_result_of'),
  'one missing body anywhere empties every watershed': ([(S, '(gone (look a t) && has_part i b w)', 'gone (look a t)'), (K, '    else s\n', '    else { s with some_gone = s.some_gone || gone (look a t) }\n')], 'together_is'),
  'refused layer gives empty results': ([(K, '(pieces_of i)) else Refused', '(pieces_of i)) else Accepted { bodies = []; sheds = []; left_over = { each = []; extent = 0Z } }')], 'answer_of'),
  'shares of a body empty when one year is missing': ([(S, '{ areas = a; shares = extent_shares a.extent a.each;', '{ areas = a; shares = (if gone (in_year a.each Kharif 0) then [] else extent_shares a.extent a.each);')], 'body_stands'),
  'code gives no watersheds when there is no body': ([(K, 'let sheds = sheds_of i gs l 0 in', 'let sheds = (match l with [] -> [] | _ -> sheds_of i gs l 0) in')], 'results_of'),
  'a missing extent empties the years of a body': ([(K, '    { each; extent } :: bodies_of', '    { each = (if gone extent then [] else each); extent } :: bodies_of')], 'bodies_of'),
 },
 'Same mistake twice': {
  'counts land with two crops twice': ([(S, 'Bigint.add (Bigint.of_int one) (Bigint.add (Bigint.of_int two)', 'Bigint.add (Bigint.add (Bigint.of_int one) (Bigint.of_int two)) (Bigint.add (Bigint.of_int two)')], 'land_is'),
  'gives the share of kharif for rabi': ([(S, '| Water s -> share (look a (Area (s, y)))', '| Water s -> share (look a (Area ((match s with Rabi -> Kharif | _ -> s), y)))')], 'year_is'),
  'mean area of rabi is that of kharif': ([(S, 'mean_rabi = mean i w a (Mean_area Rabi)', 'mean_rabi = mean i w a (Mean_area Kharif)')], 'printed_is_mean'),
  'rounds the ratio down': ([(S, '    rounded (Bigint.mul 10_000Z (sum_of i w a (Mean_area Rabi) i.years)) (sum_of i w a (Mean_area Kharif) i.years)', '    Bigint.div (Bigint.mul 10_000Z (sum_of i w a (Mean_area Rabi) i.years)) (sum_of i w a (Mean_area Kharif) i.years)')], 'ratio_is'),
  'swaps the two values of base': ([(S, 'if i.base = 0 then look', 'if i.base = 1 then look')], 'kharif_so_far'),
  'swaps the two values of split': ([(S, 'i.split = 1 && some i.years', 'i.split = 0 && some i.years'), (K, 'i.split = 1 && some_of i x b g (Lies w)', 'i.split = 0 && some_of i x b g (Lies w)'), (S, 'Pixels x when i.split = 1 -> sum', 'Pixels x when i.split = 0 -> sum'), (K, 'Pixels x when i.split = 1 ->\n    ghost_', 'Pixels x when i.split = 0 ->\n    ghost_')], 'portions_held'),
  'takes cropped land of kharif for rabi': ([(S, '| Rabi -> cell c.only_other y (w - 1)', '| Rabi -> cell c.only_kharif y (w - 1)')], 'land_is'),
  'has class 3 for water in kharif only': ([(S, '| Rabi -> c = 3 || c = 4', '| Rabi -> c = 2 || c = 4')], 'depth_is'),
  'swaps rabi and zaid in 8a': ([(S, 'rabi = mean i w a (Water Rabi); zaid = mean i w a (Water Zaid)', 'rabi = mean i w a (Water Zaid); zaid = mean i w a (Water Rabi)')], 'figures_in_order'),
 },
 'One direction': {
  'a year without cropped land counts as 0': ([(S, '  | Per_crops s -> share', '  | Per_crops s when Bigint.equal (crops i.cropped w s y) 0Z -> 0Z\n  | Per_crops s -> share')], 'year_is'),
  'dry years do not count in the mean area': ([(S, '| Mean_area s -> look a (Area (s, y))', '| Mean_area s -> let v = look a (Area (Kharif, y)) in if more v 0Z then look a (Area (s, y)) else (-1Z)')], 'year_is'),
  'ratio 0 when kharif is dry': ([(S, '(sum_of i w a (Mean_area Kharif) i.years)\n  else (-1Z)', '(sum_of i w a (Mean_area Kharif) i.years)\n  else 0Z')], 'ratio_is'),
  'extent missing when one pixel has no data': ([(S, 'ever_seen x p n\n  | Lies', 'not (ever_seen x p n)\n  | Lies')], 'depth_of_is'),
  'left-over is never missing': ([(S, '  if any_missing i w t bodies 1 then', '  if w <> 0 && any_missing i w t bodies 1 then'), (K, '  if s.some_gone then', '  if w <> 0 && s.some_gone then')], 'shed_is'),
  'year missing with gaps 1 always': ([(S, 'else some i.years x b (Unseen y) (size x)', 'else true'), (K, 'else some_of i x b g (Unseen y)', 'else true')], 'body_is'),
  'mean needs two years': ([(S, 'if more (number_of i w a f i.years) 0Z', 'if more (number_of i w a f i.years) 1Z')], 'kharif_is_all'),
  'no share under 1 m2 of extent': ([(S, 'more part (-1Z) && more whole 0Z', 'more part (-1Z) && more whole 9_999Z')], 'share_range'),
  'code misses a year only when all pixels do': ([(K, 'else some_of i x b g (Unseen y)', 'else not (some_of i x b g (Seen y))')], 'total_of'),
  'watershed without a body has 0 for every bare': ([(S, 'else if w = 0 || i.bare = 1 || any_part i w bodies 1 then', 'else if true then'), (K, 'else if w = 0 || i.bare = 1 || s.some_part then', 'else if true then')], 'shed_is'),
  'a missing part counts as none': ([(S, '  if any_missing i w t bodies 1 then (-1Z)', '  if w <> 0 && any_missing i w t bodies 1 && false then (-1Z)'), (K, 'if s.some_gone then (-1Z)', 'if false then (-1Z)')], 'shed_is'),
 },
 'Length or outside': {
  'a year more than asked for': ([(S, 'let[@def] body_areas (i : input) (b : int) : areas =\n  { each = body_years i b 0;', 'let[@def] body_areas (i : input) (b : int) : areas =\n  { each = { kharif = (-1Z); rabi = (-1Z); zaid = (-1Z) } :: body_years i b 0;'), (K, '    let each = years_of i b g 0 in', '    let each = { kharif = (-1Z); rabi = (-1Z); zaid = (-1Z) } :: years_of i b g 0 in')], 'look_body'),
  'shares of a body in one year too few': ([(S, '  | a :: later ->\n    { kharif = share a.kharif extent;', '  | [_] -> []\n  | a :: later ->\n    { kharif = share a.kharif extent;')], 'shares_of_all_years'),
  'watersheds after the last': ([(S, '  else []\n[@@decreases let w : int = w in let n : int = i.watersheds in if w < n then Bigint', '  else if w = i.watersheds then [shed_result i 0 (shed_areas i bodies 0)] else []\n[@@decreases let w : int = w in let n : int = i.watersheds in if w < n then Bigint'), (K, '    shed_result i (w + 1) a :: sheds_of i gs l (w + 1)\n  else []', '    shed_result i (w + 1) a :: sheds_of i gs l (w + 1)\n  else if w = i.watersheds then [shed_result i 0 (shed_areas_of i gs l 0)] else []')], 'all_the_sheds'),
  'leaves out years of a watershed': ([(S, 'zaid = shed_total i bodies w (Area (Zaid, y)) } :: shed_years i bodies w (y + 1)', 'zaid = shed_total i bodies w (Area (Zaid, y)) } :: (if w = 0 then [] else shed_years i bodies w (y + 1))'), (K, '{ kharif; rabi; zaid } :: shed_years_of i gs l w (y + 1)', '{ kharif; rabi; zaid } :: (if w = 0 then [] else shed_years_of i gs l w (y + 1))')], 'year_of_shed'),
  'gives the watersheds in reverse': ([(S, 'shed_result i (w + 1) (shed_areas i bodies (w + 1)) ::', 'shed_result i (i.watersheds - w) (shed_areas i bodies (i.watersheds - w)) ::'), (K, 'let a = shed_areas_of i gs l (w + 1) in\n    shed_result i (w + 1) a', 'let a = shed_areas_of i gs l (i.watersheds - w) in\n    shed_result i (i.watersheds - w) a')], 'shed_stands'),
  'code gives one body too few': ([(K, 'bodies = body_results l;', 'bodies = (match body_results l with [] -> [] | _ :: r -> r);')], 'results_of'),
 },
 'Empty hypothesis': {
  'accepts only input without cropped land, so its laws are empty': ([(V, 'v = -1 || v = 0 || (10_000 <= v && v <= 100_000_000_000_000)', 'v = -1')], 'bad_table'),
  'takes an extent of 0 as given': ([(S, 'if 0 < item l.given (b - 1) then', 'if 0 <= item l.given (b - 1) then')], 'extent_is'),
  'extent recovered though one is given': ([(S, 'if 0 < item l.given (b - 1) then', 'if 0 < item l.given (b - 1) && cell l.area 0 (b - 1) = -1 then')], 'extent_is'),
  'the largest extent is refused, so no law speaks of it': ([(V, 'full l.given (Iarray.length i.lists) (-1) 100_000_000_000_000', 'full l.given (Iarray.length i.lists) (-1) 99_999_999_999_999')], 'layer_ok'),
 },
 'Claims too much': {
  'area of a layer is checked only when the extent is 1 km2': ([(V, 'item l.given (b - 1) <= 0 || cell', 'item l.given (b - 1) <= 10_000_000_000 || cell')], 'no_layer_fault'),
  'total area counts only some pixels': ([(V, 'Bigint.add (whole_area a (k - 1)) (Bigint.of_int (item a (k - 1)))', 'Bigint.add (whole_area a (k - 1)) (if k = 1 then 0Z else Bigint.of_int (item a (k - 1)))')], 'all_land_is'),
  'total of the extents is that of the largest': ([(V, 'then 0Z else layer_extent n l b)', 'then 0Z else if more (extents n l (b - 1)) (layer_extent n l b) then 0Z else Bigint.sub (layer_extent n l b) (extents n l (b - 1)))')], 'all_extents_is'),
  'total of the pixels is their number times the first': ([(V, 'not (more (whole_area x.ground (size x)) 100_000_000_000_000Z)', 'not (more (Bigint.mul (whole_area x.ground (if size x = 0 then 0 else 1)) (Bigint.of_int (size x))) 100_000_000_000_000Z)')], 'no_pixel_fault'),
  'does not compare the area with the share': ([(V, 'item l.given (b - 1) <= 0 || cell', 'true || cell')], 'no_layer_fault'),
 },
 'Unlinked argument': {
  'water of the year before': ([(S, '| Area (s, y) -> wet s (cell x.classes y p)', '| Area (s, y) -> wet s (cell x.classes (if y = 0 then 0 else y - 1) p)')], 'seasons_nest'),
  'watersheds 1 and 2 change places by pixels': ([(S, '| Held w -> item x.holder p = w', '| Held w -> item x.holder p = (if w = 1 then 2 else if w = 2 then 1 else w)')], 'held_step'),
  'watersheds 1 and 2 change places by list': ([(S, '(if item l (e - 1) = w then equal_part', '(if item l (e - 1) = (if w = 1 then 2 else if w = 2 then 1 else w) then equal_part')], 'by_shed_step'),
  'extent of a watershed is that of its water in the first year': ([(S, 'extent = shed_total i bodies w Extent', 'extent = shed_total i bodies w (Area (Kharif, 0))'), (K, 'shed_total_of i gs l w Extent', 'shed_total_of i gs l w (Area (Kharif, 0))')], 'look_shed'),
  'list of the body before': ([(S, 'if 1 <= b && b <= Iarray.length i.lists then\n    let j : {k : int | 0 <= k && k < Iarray.length i.lists} = b - 1 in', 'if 1 <= b && b <= Iarray.length i.lists then\n    let j : {k : int | 0 <= k && k < Iarray.length i.lists} = (if b = 1 then 0 else b - 2) in')], 'own_list'),
  'cropped land of watershed 1 for all': ([(S, 'shed_result i (w + 1) (shed_areas i bodies (w + 1))', 'shed_result i 1 (shed_areas i bodies (w + 1))'), (K, '    shed_result i (w + 1) a', '    shed_result i 1 a')], 'shed_stands'),
  'left-over is that of watershed 1': ([(S, 'left_over = shed_areas i (all_bodies i 1) 0', 'left_over = shed_areas i (all_bodies i 1) 1'), (K, 'let left_over = shed_areas_of i gs l 0 in', 'let left_over = shed_areas_of i gs l 1 in')], 'left_over_of'),
  'code takes the list of the next body': ([(K, 'then\n      let v = look a t in\n      let p = part_of i b g w t v in', 'then\n      let v = look a t in\n      let p = part_of i b g (w + 1) t v in')], 'pass'),
 },
}
# What two reviewers changed and Vox once accepted, here or in a copy with weaker contracts, with the
# law that has to fail. The number of the reviewer and of the change stands behind each.
REVIEWS = {
  'the left-over is that of watershed 1': ([(K, 'let left_over = shed_areas_of i gs l 0 in', 'let left_over = shed_areas_of i gs l 1 in')], 'results_of'),  # 1.1
  'the left-over is always empty': ([(K, 'let left_over = shed_areas_of i gs l 0 in', 'let left_over = { each = []; extent = 0Z } in')], 'results_of'),  # 1.2
  'a body without data gets size class 0': ([(K, 'let (results_of @ total)', 'let rec (made @ total) (l : areas list) : {r : body_result list | r === body_results l} =\n  ghost_ (body_results_def l);\n  match l with\n  | [] -> []\n  | a :: later -> { areas = a; shares = extent_shares a.extent a.each; class_ = (if gone a.extent then 0 else size_class a.extent) } :: made later\n\nlet (results_of @ total)'), (K, 'bodies = body_results l;', 'bodies = made l;')], 'made'),  # 1.3
  'a body without data gets shares of 0': ([(K, 'let (results_of @ total)', 'let rec (made @ total) (l : areas list) : {r : body_result list | r === body_results l} =\n  ghost_ (body_results_def l);\n  match l with\n  | [] -> []\n  | a :: later -> { areas = a; shares = (if gone a.extent then { kharif = 0Z; rabi = 0Z; zaid = 0Z } :: [] else extent_shares a.extent a.each); class_ = size_class a.extent } :: made later\n\nlet (results_of @ total)'), (K, 'bodies = body_results l;', 'bodies = made l;')], 'made'),  # 1.4
  'a body without a pixel is accepted': ([(K, 'then Accepted (results_of i gs) else Refused\n', 'then Accepted (results_of i gs) else Accepted (results_of i gs)\n')], 'answer_of'),  # 1.5
  'pixels outside the ranges, or outside the list of their body, are accepted': ([(K, 'Accepted (results_of i gs) else Refused\n      else Refused', 'Accepted (results_of i gs) else Refused\n      else Accepted (results_of i (pieces_of i))')], 'answer_of'),  # 1.6
  'a layer that must be refused is accepted': ([(K, 'then Accepted (results_of i (pieces_of i)) else Refused', 'then Accepted (results_of i (pieces_of i)) else Accepted (results_of i (pieces_of i))')], 'answer_of'),  # 1.7
  'a wrong list, argument, number of years or cropped area is accepted': ([(K, '(pieces_of i)) else Refused\n  else Refused', '(pieces_of i)) else Refused\n  else Accepted (results_of i (pieces_of i))')], 'answer_of'),  # 1.8
  'a half is rounded down': ([(S, '(Bigint.add (Bigint.mul 2Z a) b) (Bigint.mul 2Z b)', '(Bigint.sub (Bigint.add (Bigint.mul 2Z a) b) 1Z) (Bigint.mul 2Z b)'), (L, 'quotient (Bigint.add (Bigint.mul 2Z (Bigint.mul 1_000_000Z b)) b)', 'quotient (Bigint.sub (Bigint.add (Bigint.mul 2Z (Bigint.mul 1_000_000Z b)) b) 1Z)'), (L, 'quotient (Bigint.add (Bigint.mul 2Z (Bigint.mul 1_000_000Z n)) n)', 'quotient (Bigint.sub (Bigint.add (Bigint.mul 2Z (Bigint.mul 1_000_000Z n)) n) 1Z)')], 'nearest'),  # 1.21
  'with split = 1 each watershed gets the whole body': ([(S, 'sum i.years x b (Held w) t (size x)', 'sum i.years x b Everywhere t (size x)'), (K, 'sum_group i.years x b (Held w) t (size x)', 'sum_group i.years x b Everywhere t (size x)'), (K, 'sum_list i.years x (Held w) t g', 'sum_list i.years x Everywhere t g')], 'portions_held'),  # 1.22
  'with split = 1 the pixels outside every watershed are lost': ([(S, 'i.split = 1 && some i.years x b (Lies w) (size x)', 'false'), (K, 'i.split = 1 && some_of i x b g (Lies w)', 'false')], 'portions_held'),  # 1.23
  'the two values of gaps are exchanged': ([(S, '| Area (_, y) -> if i.gaps = 0', '| Area (_, y) -> if i.gaps = 1'), (K, '| Area (_, y) -> if i.gaps = 0', '| Area (_, y) -> if i.gaps = 1')], 'body_is'),  # 1.24
  'class 0 counts as data': ([(S, '1 <= c && c <= 13', '0 <= c && c <= 13')], 'depth_is'),  # 1.25
  'the size classes begin at 499, 999 and 4,999 m2, as in the code': ([(S, 'more 5_000_000Z extent', 'more 4_990_001Z extent'), (S, 'more 10_000_000Z extent', 'more 9_990_001Z extent'), (S, 'more 50_000_000Z extent', 'more 49_990_001Z extent')], 'class_is'),  # 1.26
  'the total area comes before the years when an extent is recovered': ([(S, 'else recovered l b n', 'else if 0 < item l.whole (b - 1) then Bigint.of_int (item l.whole (b - 1)) else recovered l b n')], 'extent_is'),  # 1.27
  'missing cropped land counts as 0, as in the code': ([(S, 'if one = -1 || two = -1 || three = -1 then (-1Z)', 'let one = if one = -1 then 0 else one in let two = if two = -1 then 0 else two in let three = if three = -1 then 0 else three in\n  if false then (-1Z)')], 'land_is'),  # 1.28
  'the ratio of 8d is a mean of yearly ratios': ([(S, 'rounded (Bigint.mul 10_000Z (sum_of i w a (Mean_area Rabi) i.years)) (sum_of i w a (Mean_area Kharif) i.years)', 'rounded (Bigint.mul 10_000Z (mean i w a (Water Rabi))) 1_000_000Z')], 'ratio_is'),  # 1.29
  'the extent is all land of the body that was ever seen, wet or not': ([(S, '| Extent -> ever_wet x p n', '| Extent -> ever_wet x p n || ever_seen x p n')], 'depth_of_is'),  # 1.32
  'class 5 is water in kharif too': ([(S, '| Kharif -> c = 2 || c = 3 || c = 4', '| Kharif -> c = 2 || c = 3 || c = 4 || c = 5')], 'depth_is'),  # 1.33
  'every table is read from the newest year to the oldest': ([(S, 'if 0 <= y && y < Iarray.length t then\n    let j : {i : int | 0 <= i && i < Iarray.length t} = y in', 'if 0 <= y && y < Iarray.length t then\n    let j : {i : int | 0 <= i && i < Iarray.length t} = Iarray.length t - 1 - y in')], 'in_line'),  # 1.35
  'base = 1 does as base = 0': ([(S, 'else a.extent)', 'else look a (Area (Kharif, y)))')], 'year_is'),  # 1.36
  'the mean area is over all years, with a missing year as 0': ([(S, 'then rounded (sum_of i w a f i.years) (number_of i w a f i.years)', 'then rounded (sum_of i w a f i.years) (match f with Mean_area _ -> Bigint.of_int i.years | _ -> number_of i w a f i.years)')], 'mean_is'),  # 1.37
  'a pixel may lie in a watershed outside the list of its body': ([(V, '\n  && holders_listed i x (size x)', '')], 'pixel_ok'),  # 1.38
  'a layer with more water in zaid than in rabi is accepted': ([(V, ' && cell l.krz y (b - 1) <= cell l.kr y (b - 1)', '')], 'layer_ok'),  # 1.39
  'the two values of bare are exchanged': ([(S, 'w = 0 || i.bare = 1 ||', 'w = 0 || i.bare = 0 ||'), (K, 'w = 0 || i.bare = 1 ||', 'w = 0 || i.bare = 0 ||')], 'shed_is'),  # 1.40
  'the water of a watershed with a missing part is 0, not missing': ([(S, 'if any_missing i w t bodies 1 then (-1Z)', 'if any_missing i w t bodies 1 then 0Z'), (K, 'if s.some_gone then (-1Z) else', 'if s.some_gone then 0Z else')], 'shed_is'),  # 1.41
  'rabi and zaid of a layer are exchanged': ([(S, '| Rabi -> big l.kr y (b - 1) | Zaid -> big l.krz y (b - 1)', '| Rabi -> big l.krz y (b - 1) | Zaid -> big l.kr y (b - 1)')], 'layer_is'),  # 1.42
  'the two mean areas are exchanged': ([(S, 'mean_kharif = mean i w a (Mean_area Kharif); mean_rabi = mean i w a (Mean_area Rabi)', 'mean_kharif = mean i w a (Mean_area Rabi); mean_rabi = mean i w a (Mean_area Kharif)')], 'figures_in_order'),  # 1.43
  'a watershed may be twice in a list': ([(V, 'item l (m - 1) = 0 || not (listed l (item l (m - 1)) (m - 1))', 'true')], 'no_repeat'),  # 1.44
  'the areas of all pixels may add up to any number': ([(V, '\n  && not (more (whole_area x.ground (size x)) 100_000_000_000_000Z)', '')], 'no_pixel_fault'),  # 1.45
  'inputs of more than 3 years are refused': ([(V, 'i.years <= 100', 'i.years <= 3')], 'find_common'),  # 1.46
  'rabi and zaid of a watershed are exchanged': ([(S, 'rabi = shed_total i bodies w (Area (Rabi, y));\n      zaid = shed_total i bodies w (Area (Zaid, y))', 'rabi = shed_total i bodies w (Area (Zaid, y));\n      zaid = shed_total i bodies w (Area (Rabi, y))'), (K, '{ kharif; rabi; zaid } :: shed_years_of', '{ kharif; rabi = zaid; zaid = rabi } :: shed_years_of')], 'year_of_shed'),  # 1.48
  'the share of rabi in the extent is the share in kharif': ([(S, 'rabi = share a.rabi extent;', 'rabi = share a.rabi a.kharif;')], 'share_in_year'),  # 1.49
  'a year of a layer without a share for zaid is not missing': ([(S, ' && cell l.krz y (b - 1) <> -1', '')], 'layer_is'),  # 1.50
  'with split = 1 a watershed also gets the pixels of those with a smaller number': ([(S, '| Held w -> item x.holder p = w', '| Held w -> item x.holder p <= w')], 'held_step'),  # 1.51
  'the checks of a published kharif area allow ten times the difference': ([(V, '(Bigint.add 1_000_000Z extent)', '(Bigint.mul 10Z (Bigint.add 1_000_000Z extent))')], 'no_layer_fault'),  # 1.52
  'the mean of 8b divides by one year too many when a year does not count': ([(S, 'then rounded (sum_of i w a f i.years) (number_of i w a f i.years)', 'then rounded (sum_of i w a f i.years) (match f with Per_crops _ -> Bigint.of_int i.years | _ -> number_of i w a f i.years)')], 'mean_is'),  # 1.53
  'an extent is recovered from the newest year only': ([(S, 'else recovered l b (y - 1)\n', 'else (-1Z)\n')], 'newest_is'),  # 1.57
  'the water against cropped land uses the water of kharif in every season': ([(S, '| Per_crops s -> share (look a (Area (s, y)))', '| Per_crops s -> share (look a (Area (Kharif, y)))')], 'year_is'),  # 1.58
  'a cropped area from 1 to 9,999 cm2 is accepted': ([(V, '(10_000 <= v &&', '(1 <= v &&')], 'table_ok'),  # 1.59
  'the figures of water against cropped land are those of the season before': ([(S, 'rabi = mean i w a (Per_crops Rabi);', 'rabi = mean i w a (Per_crops Kharif);')], 'printed_is_mean'),  # 1.60
  'a pixel of up to 3,000,000,000 cm2 is accepted': ([(V, '10_000 2_000_000_000', '10_000 3_000_000_000')], 'pixel_ok'),  # 1.61
  'every input is refused': ([(K, '  if good_common i then\n    match', '  if false then\n    match')], 'answer_of'),  # 2.1
  'split = 1 is refused': ([(K, '  if good_common i then\n    match', '  if good_common i && i.split = 0 then\n    match')], 'answer_of'),  # 2.2
  'no watershed is given': ([(K, '  if w < i.watersheds then\n    let a = shed_areas_of i gs l (w + 1) in\n', '  if w < 0 then\n    let a = shed_areas_of i gs l (w + 1) in\n')], 'sheds_of'),  # 2.3
  'the last watershed is left out': ([(K, '  if w < i.watersheds then\n    let a = shed_areas_of i gs l (w + 1) in\n', '  if w < i.watersheds && w <> i.watersheds - 1 then\n    let a = shed_areas_of i gs l (w + 1) in\n')], 'sheds_of'),  # 2.4
  'the extent of a watershed is 0': ([(K, '  if w < i.watersheds then\n    let a = shed_areas_of i gs l (w + 1) in\n', '  if w < i.watersheds then\n    let a = shed_areas_of i gs l (w + 1) in\n    let a = { each = a.each; extent = 0Z } in\n')], 'sheds_of'),  # 2.5
  'the extent of a watershed is its kharif area in the first year': ([(K, '  if w < i.watersheds then\n    let a = shed_areas_of i gs l (w + 1) in\n', '  if w < i.watersheds then\n    let a = shed_areas_of i gs l (w + 1) in\n    let a = { each = a.each; extent = (match a.each with [] -> 0Z | s :: _ -> s.kharif) } in\n')], 'sheds_of'),  # 2.6
  'only the first two watersheds are given': ([(K, '  if w < i.watersheds then\n    let a = shed_areas_of i gs l (w + 1) in\n', '  if w < i.watersheds && w < 2 then\n    let a = shed_areas_of i gs l (w + 1) in\n')], 'sheds_of'),  # 2.20
  'shares are rounded down': ([(S, 'then rounded (Bigint.mul 1_000_000Z part) whole else (-1Z)', 'then Bigint.div (Bigint.mul 1_000_000Z part) whole else (-1Z)'), (S, 'then share (big l.area (y - 1) (b - 1)) (big l.k (y - 1) (b - 1))', 'then rounded (Bigint.mul 1_000_000Z (big l.area (y - 1) (b - 1))) (big l.k (y - 1) (b - 1))')], 'percent_is'),  # 2.21
  'a mean is the value of the first year that counts': ([(S, '(if gone (value i w a f (y - 1)) then 0Z else 1Z)', '(if gone (value i w a f (y - 1)) || more (number_of i w a f (y - 1)) 0Z then 0Z else 1Z)'), (S, '(if gone (value i w a f (y - 1)) then 0Z else value i w a f (y - 1))', '(if gone (value i w a f (y - 1)) || more (number_of i w a f (y - 1)) 0Z then 0Z else value i w a f (y - 1))')], 'over_years_is'),  # 2.22
  'with two years or more the extent has every pixel with data': ([(S, '  | Extent -> ever_wet x p n\n', '  | Extent -> ever_wet x p n || (1 < n && ever_seen x p n)\n')], 'depth_of_is'),  # 2.23
  'zaid counts only when the year before had it too': ([(S, '  | Area (s, y) -> wet s (cell x.classes y p)\n', '  | Area (s, y) -> wet s (cell x.classes y p) && (match s with Zaid -> y = 0 || wet Zaid (cell x.classes (y - 1) p) | _ -> true)\n')], 'depth_of_is'),  # 2.24
  'the extent of a body without data is 0 when there are two years or more': ([(S, '  | Extent -> not (some i.years x b Ever_seen (size x))', '  | Extent -> i.years = 1 && not (some i.years x b Ever_seen (size x))'), (K, '| Extent -> not (some_of i x b g Ever_seen) in', '| Extent -> i.years = 1 && not (some_of i x b g Ever_seen) in')], 'body_is'),  # 2.25
  'a missing share of zaid in a layer counts as 0': ([(S, 'let[@def] layer_total ', 'let[@def transparent] two_shares (l : layer) (b : int) (y : int) =\n  three_shares l b y || (cell l.krz y (b - 1) = -1 && 0 <= cell l.kr y (b - 1) && cell l.kr y (b - 1) <= cell l.k y (b - 1))\n\nlet[@def] layer_total '), (S, 'if three_shares l b y && not (gone', 'if two_shares l b y && not (gone'), (S, 'Zaid -> big l.krz y (b - 1)))', 'Zaid -> if cell l.krz y (b - 1) = -1 then 0Z else big l.krz y (b - 1)))'), (F, 'if three_shares l b y && not (gone e)', 'if two_shares l b y && not (gone e)'), (F, 'let z = big l.krz y (b - 1) in', 'let z = (if cell l.krz y (b - 1) = -1 then 0Z else big l.krz y (b - 1)) in')], 'layer_is'),  # 2.26
  'only the first 0 of a list gets a part': ([(S, '(if item l (e - 1) = w then equal_part', '(if item l (e - 1) = w && not (listed l w (e - 1)) then equal_part')], 'by_shed_step'),  # 2.27
  'a body without data makes a watershed missing that it does not touch': ([(S, '(gone (look a t) && has_part i b w) || any_missing', '(gone (look a t) && (has_part i b w || any_part i w later (b + 1))) || any_missing'), (K, '    else s\n', '    else { some_part = s.some_part; some_gone = (gone (look a t) && s.some_part) || s.some_gone; parts = s.parts }\n')], 'together_is'),  # 2.28
  'with split = 1 a watershed of the list without a pixel has no part': ([(S, '  (match list_of i b with None -> false | Some l -> listed l w (Iarray.length l))\n  || (match i.source with Pixels x -> i.split = 1 && some i.years x b (Lies w) (size x) | Layer _ -> false)\n', '  (match i.source with\n   | Pixels x when i.split = 1 -> some i.years x b (Lies w) (size x)\n   | _ -> (match list_of i b with None -> false | Some l -> listed l w (Iarray.length l)))\n'), (K, '  (match list_of i b with None -> false | Some l -> listed l w (Iarray.length l))\n  || (match i.source with Pixels x -> i.split = 1 && some_of i x b g (Lies w) | Layer _ -> false)\n', '  (match i.source with\n   | Pixels x when i.split = 1 -> some_of i x b g (Lies w)\n   | _ -> (match list_of i b with None -> false | Some l -> listed l w (Iarray.length l)))\n')], 'touches_is'),  # 2.29
  'an area of cropped land from 1 to 9,999 is accepted': ([(V, 'let[@def] good_crops', 'let[@def] loose_table (i : input) (t : int iarray iarray) =\n  crop_table i t || (shape t i.years i.watersheds && lines_within t (-1) 100_000_000_000_000 i.years)\n\nlet[@def] good_crops'), (V, '  crop_table i i.cropped.only_kharif && crop_table i i.cropped.only_other\n  && crop_table i i.cropped.double && crop_table i i.cropped.triple\n', '  loose_table i i.cropped.only_kharif && loose_table i i.cropped.only_other\n  && loose_table i i.cropped.double && loose_table i i.cropped.triple\n'), (A, 'let (crops_ok @ total)', 'let (loose_ok @ total) (i : input) (t : {t : int iarray iarray | loose_table i t}) (w : {w : int | 1 <= w && w <= i.watersheds})\n    (y : {y : int | 0 <= y && y < i.years}) :\n    {u : unit | -1 <= cell t y (w - 1) && cell t y (w - 1) <= 100_000_000_000_000} =\n  loose_table_def i t;\n  if crop_table i t then table_ok i t w y else begin\n    shape_def t i.years i.watersheds;\n    let l = line_there t i.watersheds i.years y in\n    line_within t (-1) 100_000_000_000_000 i.years y l; at l (-1) 100_000_000_000_000 (Iarray.length l) (w - 1);\n    in_line t y (w - 1) l\n  end\n\nlet (crops_ok @ total)'), (A, '  table_ok i i.cropped.only_kharif w y; table_ok i i.cropped.only_other w y;\n  table_ok i i.cropped.double w y; table_ok i i.cropped.triple w y\n', '  loose_ok i i.cropped.only_kharif w y; loose_ok i i.cropped.only_other w y;\n  loose_ok i i.cropped.double w y; loose_ok i i.cropped.triple w y\n'), (W, '  good_common_def i; good_crops_def i;\n', '  good_common_def i; good_crops_def i;\n  loose_table_def i i.cropped.only_kharif; loose_table_def i i.cropped.only_other;\n  loose_table_def i i.cropped.double; loose_table_def i i.cropped.triple;\n')], 'crop_table_of'),  # 2.30
  'only land that was wet counts for the limit of 10^14': ([(V, '(* The bodies [b] and later have a pixel each. *)', 'let[@def] rec wet_area (n : int) (x : pixels) (k : int) : number =\n  if 0 < k then Bigint.add (wet_area n x (k - 1)) (if ever_wet x (k - 1) n then Bigint.of_int (item x.ground (k - 1)) else 0Z) else 0Z\n[@@decreases let k : int = k in if 0 < k then k else 0]\n\n(* The bodies [b] and later have a pixel each. *)'), (V, '  && not (more (whole_area x.ground (size x)) 100_000_000_000_000Z)\n', '  && not (more (wet_area i.years x (size x)) 100_000_000_000_000Z)\n'), (W, 'let (takes_pixels @ total)', 'let rec (wet_below @ total) (n : int) (x : pixels) (k : {k : count | within x.ground 10_000 2_000_000_000 k}) :\n    {u : unit | not (more (wet_area n x k) (whole_area x.ground k))} =\n  within_def x.ground 10_000 2_000_000_000 k; whole_area_def x.ground k; wet_area_def n x k;\n  if k = 0 then () else wet_below n x (k - 1)\n[@@decreases let k : int = k in k]\n\nlet rec (sum_below @ total) (n : int) (x : pixels) (b : int) (h : place)\n    (k : {k : count | within x.ground 10_000 2_000_000_000 k}) :\n    {u : unit | not (more (sum n x b h Extent k) (wet_area n x k))} =\n  within_def x.ground 10_000 2_000_000_000 k; sum_def n x b h Extent k; wet_area_def n x k;\n  if k = 0 then () else begin counts_def n x Extent (k - 1); sum_below n x b h (k - 1) end\n[@@decreases let k : int = k in k]\n\nlet (takes_pixels @ total)'), (W, '  accepted_def i; good_pixels_def i x; size_def x; shape_def', '  wet_below i.years x (Iarray.length x.body); accepted_def i; good_pixels_def i x; size_def x; shape_def'), (W, '      sum_in_whole i.years x b Everywhere Extent (size x)', '      sum_below i.years x b Everywhere (size x)'), (W, 'let rec (extents_are @ total)', 'let rec (wet_all_below @ total) (n : int) (x : pixels) (c : count) (k : {k : count | within x.ground 10_000 2_000_000_000 k}) :\n    {u : unit | not (more (wet_to n x k c) (wet_area n x k))} =\n  within_def x.ground 10_000 2_000_000_000 k; wet_area_def n x k;\n  if k = 0 then wet_none n x c else begin wet_all_below n x c (k - 1); wet_step n x k c; counts_def n x Extent (k - 1) end\n[@@decreases let k : int = k in k]\n\nlet rec (extents_are @ total)'), (W, '    wet_in_whole i.years x (Iarray.length i.lists) (size x)', '    wet_all_below i.years x (Iarray.length i.lists) (size x)')], 'no_pixel_fault'),  # 2.31
  'the total areas of a layer may have another number of bodies': ([(V, 'full l.whole (Iarray.length i.lists) (-1) 100_000_000_000_000', 'within l.whole (-1) 100_000_000_000_000 (Iarray.length i.lists)'), (A, '  full_def l.whole (Iarray.length i.lists) (-1) 100_000_000_000_000;\n', ''), (W, ';\n  full_def l.whole (Iarray.length i.lists) (-1) 100_000_000_000_000', '')], 'no_layer_fault'),  # 2.32
  'the published area is taken as the area of kharif, so the check against it says nothing': ([(S, 'let[@def] layer_total ', 'let[@def] season_of (n : int) (l : layer) (b : int) (s : season) (y : int) : number =\n  rounded (Bigint.mul (layer_extent n l b)\n    (match s with Kharif -> big l.k y (b - 1) | Rabi -> big l.kr y (b - 1) | Zaid -> big l.krz y (b - 1))) 1_000_000Z\n\nlet[@def] layer_total '), (S, '    if three_shares l b y && not (gone (layer_extent n l b)) then\n', '    if three_shares l b y && not (gone (layer_extent n l b)) then\n      if (match s with Kharif -> cell l.area y (b - 1) <> -1 && not (more (season_of n l b Rabi y) (big l.area y (b - 1)))\n            && not (more (big l.area y (b - 1)) (layer_extent n l b)) | _ -> false) then big l.area y (b - 1) else\n'), (F, '  let e = layer_extent n l b in\n', '  let e = layer_extent n l b in\n  season_of_def n l b Rabi y; big_def l.area y (b - 1);\n')], 'layer_is'),  # 2.33
  'a table of a layer may have other numbers of years and bodies': ([(V, 'let[@def] layer_table ', 'let[@def] rec cells (t : int iarray iarray) (low : int) (high : int) (n : int) (y : int) =\n  if 0 < y then (match line t (y - 1) with None -> low <= 0 && 0 <= high | Some l -> within l low high n) && cells t low high n (y - 1) else true\n[@@decreases let y : int = y in if 0 < y then y else 0]\n\nlet[@def] layer_table '), (V, 'shape t i.years (Iarray.length i.lists) && lines_within t (-1) high i.years', 'cells t (-1) high (Iarray.length i.lists) i.years || (shape t i.years (Iarray.length i.lists) && lines_within t (-1) high i.years)'), (A, 'let (cell_ok @ total)', 'let rec (cells_at @ total) (t : int iarray iarray) (low : int) (high : int) (n : int) (years : {k : int | cells t low high n k})\n    (y : {y : int | 0 <= y && y < years}) (j : {j : int | 0 <= j && j < n}) : {u : unit | low <= cell t y j && cell t y j <= high} =\n  cells_def t low high n years;\n  if y = years - 1 then begin\n    line_def t y; cell_def t y j;\n    match line t y with None -> () | Some l -> at l low high n j; in_line t y j l\n  end else cells_at t low high n (years - 1) y j\n[@@decreases let k : int = years in if 0 < k then k else 0]\n\nlet (cell_ok @ total)'), (A, '  layer_table_def i t high; shape_def t i.years (Iarray.length i.lists);\n  let l =', '  layer_table_def i t high; shape_def t i.years (Iarray.length i.lists);\n  if cells t (-1) high (Iarray.length i.lists) i.years then cells_at t (-1) high (Iarray.length i.lists) i.years y (b - 1) else\n  let l =')], 'no_layer_fault'),  # 2.44
  'a table of cropped land may have too few years, which then read as 0': ([(V, 'let[@def] good_crops', 'let[@def] loose_table (i : input) (t : int iarray iarray) = crop_table i t || Iarray.length t = 0\n\nlet[@def] good_crops'), (V, '  crop_table i i.cropped.only_kharif && crop_table i i.cropped.only_other\n  && crop_table i i.cropped.double && crop_table i i.cropped.triple\n', '  loose_table i i.cropped.only_kharif && loose_table i i.cropped.only_other\n  && loose_table i i.cropped.double && loose_table i i.cropped.triple\n'), (A, 'let (crops_ok @ total)', 'let (loose_ok @ total) (i : input) (t : {t : int iarray iarray | loose_table i t}) (w : {w : int | 1 <= w && w <= i.watersheds})\n    (y : {y : int | 0 <= y && y < i.years}) :\n    {u : unit | -1 <= cell t y (w - 1) && cell t y (w - 1) <= 100_000_000_000_000} =\n  loose_table_def i t; cell_def t y (w - 1);\n  if crop_table i t then table_ok i t w y else ()\n\nlet (crops_ok @ total)'), (A, '  table_ok i i.cropped.only_kharif w y; table_ok i i.cropped.only_other w y;\n  table_ok i i.cropped.double w y; table_ok i i.cropped.triple w y\n', '  loose_ok i i.cropped.only_kharif w y; loose_ok i i.cropped.only_other w y;\n  loose_ok i i.cropped.double w y; loose_ok i i.cropped.triple w y\n'), (W, '  good_common_def i; good_crops_def i;\n', '  good_common_def i; good_crops_def i;\n  loose_table_def i i.cropped.only_kharif; loose_table_def i i.cropped.only_other;\n  loose_table_def i i.cropped.double; loose_table_def i i.cropped.triple;\n')], 'crop_table_of'),  # 2.45
  'a watershed has 0 cm2 in a year when a body anywhere has no data in it': ([(S, '(* The left-over is that of [w] = 0. *)', 'let[@def] rec all_given (l : areas list) (t : total) =\n  match l with [] -> true | a :: later -> not (gone (look a t)) && all_given later t\n\n(* The left-over is that of [w] = 0. *)'), (S, 'any_part i w bodies 1 then add_parts i w t bodies 1', 'any_part i w bodies 1 then (if (match t with Extent -> true | _ -> all_given bodies t) then add_parts i w t bodies 1 else 0Z)'), (K, 's.some_part then s.parts else', 's.some_part then (if (match t with Extent -> true | _ -> all_given l t) then s.parts else 0Z) else'), (F, 'let (shed_nested @ total)', 'let rec (have_alike @ total) (i : {i : input | accepted i}) (y : {y : int | 0 <= y && y < i.years})\n    (b : {b : body | b <= Iarray.length i.lists + 1}) :\n    {u : unit | (let l = all_bodies i b in all_given l (Area (Zaid, y)) = all_given l (Area (Kharif, y))\n      && all_given l (Area (Rabi, y)) = all_given l (Area (Kharif, y)))} =\n  let l = all_bodies i b in\n  all_bodies_def i b; all_given_def l (Area (Zaid, y)); all_given_def l (Area (Rabi, y)); all_given_def l (Area (Kharif, y));\n  if b <= Iarray.length i.lists then begin\n    have_alike i y (b + 1); body_nested i b y;\n    look_body i b (Area (Zaid, y)); look_body i b (Area (Rabi, y)); look_body i b (Area (Kharif, y))\n  end else ()\n[@@decreases let b : int = b in Iarray.length i.lists + 1 - b]\n\nlet rec (have_there @ total) (l : areas list) (t : total) : {u : unit | all_given l t = all_there l t} =\n  all_given_def l t; all_there_def l t;\n  match l with [] -> () | _ :: later -> have_there later t\n\nlet (shed_nested @ total)'), (F, '  sheds_nested i w y 1;\n', '  sheds_nested i w y 1; have_alike i y 1;\n'), (F, '  results_to_def i l t w; all_sheds_def i t l 1 w;\n', '  results_to_def i l t w; all_sheds_def i t l 1 w; have_there l t;\n')], 'shed_is'),  # 2.46
  'the areas from a layer are rounded down when it has two years or more': ([(S, 'let[@def] layer_total ', 'let[@def transparent] other (n : int) (a : number) : number =\n  if n = 1 then rounded a 1_000_000Z else Bigint.div a 1_000_000Z\n\nlet[@def] layer_total '), (S, '      rounded (Bigint.mul (layer_extent n l b)\n        (match s with Kharif -> big l.k y (b - 1) | Rabi -> big l.kr y (b - 1) | Zaid -> big l.krz y (b - 1)))\n        1_000_000Z', '      other n (Bigint.mul (layer_extent n l b)\n        (match s with Kharif -> big l.k y (b - 1) | Rabi -> big l.kr y (b - 1) | Zaid -> big l.krz y (b - 1)))')], 'layer_is'),  # 2.47
  'a year of a layer without a published area is missing when there are two years or more': ([(S, 'if three_shares l b y && not (gone', 'if three_shares l b y && (n = 1 || cell l.area y (b - 1) <> -1) && not (gone')], 'layer_is'),  # 2.48
}
RUNNER = {
  'the reader gives a pixel the classes of the years in reverse': ([(R, 'do classes.(y).(p) <- int () done', 'do classes.(years - 1 - y).(p) <- int () done')], 'stops'),  # 1.20
  'the reader takes the list of a body in reverse': ([(R, 'lists.(b) <- line (int ())', 'lists.(b) <- Iarray.of_list (List.rev (Iarray.to_list (line (int ()))))')], 'stops'),  # 1.55
  'the reader takes the land with two crops for that with three': ([(R, 'cropped = { only_kharif; only_other; double; triple }', 'cropped = { only_kharif; only_other; double = triple; triple = double }')], 'stops'),
  'the reader leaves out the last pixel': ([(R, 'let ground = Array.make n 0', 'let n = max 0 (n - 1) in\n      let ground = Array.make n 0')], 'stops'),
  'the reader does not see a minus': ([(R, 'Some x -> Number x', 'Some x -> Number (abs x)')], 'other text'),
  'two words of the format change places': ([(R, '"kr", Kr_; "krz", Krz_', '"kr", Krz_; "krz", Kr_')], 'stops'),
  'the reader and the check of it take the classes in reverse': ([(R, 'do classes.(y).(p) <- int () done', 'do classes.(years - 1 - y).(p) <- int () done'), (T, '(number (cell t y p) w)', '(number (cell t (years - 1 - y) p) w)')], 'other text'),
  'a line of the output is left out': ([(R, 'print (rows i (Water_kernel.answer_of i))', 'print (match rows i (Water_kernel.answer_of i) with r :: _ :: l -> r :: l | l -> l)')], 'other text'),
  'the numbers of a line are printed in reverse': ([(R, 'r.numbers;', '(List.rev r.numbers);')], 'other text'),
}
KINDS['Sorted into groups'] = {
  'starts the things at 1': ([(B, 'if 0 < k then (k - 1) :: down (k - 1)', 'if 0 < k then k :: down (k - 1)')], 'each_once'),
  'puts a thing in the group of a larger key too': ([(B, 'if item key p = b then p :: group', 'if item key p <= b then p :: group')], 'group_half'),
  'takes a thing twice': ([(B, 'then p :: group key b later', 'then p :: p :: group key b later')], 'in_its_group'),
  'leaves out the first group': ([(B, 'group key low l :: groups key (low + 1) high l rest else', 'group key (low + 1) l :: groups key (low + 1) high l rest else')], 'groups_half'),
  'leaves out what comes after the groups': ([(B, 'groups key (low + 1) high l rest else rest', 'groups key (low + 1) high l rest else []')], 'groups_join'),
  'sorts the wrong half': ([(B, '(half key (mid - 1) true l) after\n', '(half key (mid - 1) false l) after\n')], 'sort'),
  'loses the group of a single key': ([(B, 'if low = high then rest else group key low l :: rest', 'if low = high then rest else rest')], 'sort'),
  'finds the value one place later': ([(B, 'if k = 0 then Some v', 'if k = 1 then Some v')], 'group_at'),
  # changes of the reviewer of the library, in definition and code
  'gives the places from 1,000 on in the other order': ([(B, 'let[@def] rec group (key', 'let[@def] rec snoc (l : int list) (p : int) : int list = match l with [] -> [p] | q :: later -> q :: snoc later p\nlet[@def] rec group (key'), (B, 'if item key p = b then p :: group key b later else', 'if item key p = b then (if p >= 1_000 then snoc (group key b later) p else p :: group key b later) else'), (B, '(* A thing is in the group of its key', 'let rec (times_snoc @ total) (l : int list) (q : int) (p : int) :\n    {u : unit | times (snoc l q) p === Bigint.add (if q = p then 1Z else 0Z) (times l p)} =\n  snoc_def l q; times_def l p; times_def (snoc l q) p; times_def [] p;\n  match l with [] -> () | _ :: later -> times_snoc later q p\n\n(* A thing is in the group of its key'), (B, 'match l with [] -> () | _ :: later -> in_its_group key b later p', 'match l with [] -> () | q :: later -> in_its_group key b later p; times_snoc (group key b later) q p'), (B, 'match l with [] -> true | p :: later -> p < top && falling later p', 'top > 1_000 || (match l with [] -> true | p :: later -> p < top && falling later p)'), (B, '  | p :: later -> group_falls key b later p; if', '  | p :: later -> if top > 1_000 then () else group_falls key b later p; if top > 1_000 then () else if')], 'below_top'),
  'finds the first value also at -4': ([(B, 'if k = 0 then Some v else nth', 'if k = 0 || k = -4 then Some v else nth')], 'places_of_a_list'),
  'gives no groups from key 1,000 on': ([(B, 'if low < high then group key low l :: groups key (low + 1) high l rest else rest', 'if low < high && low < 1_000 then group key low l :: groups key (low + 1) high l rest else rest'), (B, '  if high - low <= 1 then begin', '  if low >= 1_000 then begin ghost_ (groups_def key low high l rest); rest end else if high - low <= 1 then begin')], 'groups_join'),
}
KINDS['The text'] = {
  'the program prints rabi and kharif in each other\'s place': ([(T, 's.kharif :: s.rabi :: s.zaid :: later', 's.rabi :: s.kharif :: s.zaid :: later')], 'at_three'),  # 2.41
  'the program prints the mean area of rabi before that of kharif': ([(T, '(r.mean_kharif :: r.mean_rabi ::', '(r.mean_rabi :: r.mean_kharif ::')], 'shed_line'),  # 1.54
  'the program prints 8b before 8a': ([(T, '(three r.of_water (three r.of_crops', '(three r.of_crops (three r.of_water')], 'shed_line'),
  'the shares of a body come before its areas': ([(T, 'all_years r.areas.each (all_years r.shares [])', 'all_years r.shares (all_years r.areas.each [])')], 'body_line'),
  'the left-over comes before the watersheds': ([(T, '(shed_rows r.sheds 1 i.watersheds [left_row r.left_over])', '(left_row r.left_over :: shed_rows r.sheds 1 i.watersheds [])')], 'line_of_body'),
  'every watershed has the number of the first': ([(T, 'shed_row w r :: shed_rows rest (w + 1) last later', 'shed_row w r :: shed_rows rest w (last - 1) later')], 'shed_row_at'),
  'the line of the left-over has one number more': ([(T, 'numbers = a.extent :: all_years a.each []', 'numbers = a.extent :: all_years a.each [0Z]')], 'left_line'),
}

def vox(where, *what):
    r = subprocess.run([str(here.parent/'areas/voxc'), *what], cwd=where, capture_output=True, text=True, stdin=subprocess.DEVNULL)
    return r.returncode, r.stdout + r.stderr
def failed(text, out):
    """The law or function in which the first error is."""
    m = re.search(r'line (\d+)', out)
    names = re.findall(r'^let(?:\[@.*?\])?(?: rec)? \(?(\w+)', '\n'.join(text.split('\n')[:int(m.group(1))]), re.M) if m else []
    return names[-1] if names else '?'
def changed(places):
    files = {f: (here/f'{f}.ml').read_text() for f in [*PROVED, R]}
    for f, a, b in places:
        assert a in files[f], f'the text to change is not in {f}: {a}'
        files[f] = files[f].replace(a, b)
    return files
def proved(job):
    """What Vox says, and where. Files before the first change are taken as built. Those between it
    and the law that has to fail are compiled without their proofs, which can only hide other errors."""
    name, places, want = job; files = changed(places); first = min((PROVED.index(f) for f, *_ in places), default=0)
    aim = next((f for f in PROVED[first:] if re.search(rf'^let(?: rec)? \(?{want} ', files[f], re.M)), None) if want else None
    with tempfile.TemporaryDirectory() as t:
        t = pathlib.Path(t)
        for f in built.iterdir():
            if f.stem in ['values', 'rounding'] + PROVED[:first] and f.suffix != '.ml': shutil.copy(f, t)
        for f in PROVED[first:]:
            (t/f'{f}.ml').write_text(files[f])
            skip = ['-smt-assume-verified'] if aim and PROVED.index(f) < PROVED.index(aim) else []
            bad, out = vox(t, *skip, '-c', f + '.ml')
            if bad: return ('rejected' if 'could not be proved' in out else 'other error'), failed(files[f], out), f + ': ' + ' '.join(out.split())[:300]
    return 'accepted', '', ''
def runs(job):
    """What a changed runner does with a few inputs of test.py: it stops, or it prints other text."""
    name, places, _ = job; files = changed(places)
    with tempfile.TemporaryDirectory() as t:
        t = pathlib.Path(t)
        for f in built.iterdir():
            if f.suffix != '.ml' and f.stem not in (R, 'edges'): shutil.copy(f, t)
        todo = [f for f, *_ in places]
        for f in [*(PROVED[PROVED.index(T):] if T in todo else []), R]:
            (t/f'{f}.ml').write_text(files[f]); bad, out = vox(t, '-c', f + '.ml')
            if bad: return 'other error', '', out[:300]
        bad, out = vox(t, *(f + '.cmx' for f in ['values', 'rounding', *PROVED, R]), '-o', 'water')
        if bad: return 'other error', '', out[:300]
        stops = other = 0
        for text, want in CASES:
            (t/'case').write_text(text + '\n'); r = subprocess.run([str(t/'water'), str(t/'case')], capture_output=True, text=True)
            if r.returncode == 2: stops += 1
            elif r.stdout.strip() != want: other += 1
    return ('other text' if other else 'stops' if stops else 'same text'), '', f'{stops} of {len(CASES)} not read, {other} with other text'
spec = importlib.util.spec_from_file_location('water_test', here/'test.py'); test = importlib.util.module_from_spec(spec)
sys.dont_write_bytecode = True; spec.loader.exec_module(test)
random_ = random.Random(1); CASES = [(test.text(c), test.answer(c)) for c in (test.case(random_) for _ in range(40))]
word = sys.argv[1] if len(sys.argv) > 1 else ''; wrong = 0
with ThreadPoolExecutor(3) as pool:
    assert proved(('', [], None))[0] == 'accepted' and runs(('', [], None))[0] == 'same text', 'the unchanged files do not pass'
    print('unchanged: accepted, and the text is right')
    for kind, table in {**KINDS, 'Changes of the reviewers': REVIEWS, 'The runner': RUNNER}.items():
        table = {n: c for n, c in table.items() if word in n}; good = 0; print(f'-- {kind}')
        runner = kind == 'The runner'
        for (name, (_, want)), (got, law, out) in zip(table.items(), pool.map(runs if runner else proved, [(n, *c) for n, c in table.items()])):
            ok = got == want if runner else got == 'rejected' and want == law
            good += ok; wrong += not ok; print(f'{got:10} {law:20} {name}', '' if ok else f'  <-- NOT EXPECTED, {want}: ' + out)
        print(f'{good} of {len(table)} as expected')
sys.exit(wrong > 0)
