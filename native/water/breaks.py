"""Deliberate mistakes, one at a time, in the code, in the definition, or the same one in both. Vox
has to reject each with a proof that fails. They are grouped by the kind of hole in a contract
that would let them through. Needs build.sh first; about a minute and a half with 4 workers."""
import pathlib, shutil, subprocess, sys, tempfile
from concurrent.futures import ThreadPoolExecutor
here = pathlib.Path(__file__).resolve().parent; built = here.parent/'build/water/obj'
PROVED = ['water_spec', 'water_valid', 'water_laws', 'water_accept', 'water_figures', 'water_whole', 'water_kernel']
S, V, L, A, F, W, K = PROVED
REJECTED = {
 # code
 'gives 0 for a missing total of a body': (K, 'if gone then (-1Z) else sum_list', 'if gone then 0Z else sum_list'),
 'swaps the two values of gaps': (K, 'if i.gaps = 0 then not (some_of', 'if i.gaps = 1 then not (some_of'),
 'takes the pixels of one body for another': (K, 'let after = sort body mid high (half body (mid - 1) false l) rest', 'let after = sort body mid high (half body (mid - 1) true l) rest'),
 'loses a body at the middle': (K, 'sort body low mid (half body (mid - 1) true l) after', 'sort body low (mid - 1) (half body (mid - 1) true l) after'),
 'skips the last body': (K, 'sort x.body 1 (Iarray.length i.lists + 1)', 'sort x.body 1 (Iarray.length i.lists)'),
 'skips the last pixel': (K, 'sort x.body 1 (Iarray.length i.lists + 1) (down (size x)) []', 'sort x.body 1 (Iarray.length i.lists + 1) (down (size x - 1)) []'),
 'swaps rabi and zaid': (K, 'let zaid = total_of i b g (Area (Zaid, y)) in', 'let zaid = total_of i b g (Area (Rabi, y)) in'),
 'counts all pixels for each watershed': (K, 'sum_list i.years x (Held w) t g', 'sum_list i.years x Everywhere t g'),
 'counts a missing part as 0': (K, 'some_gone = gone v || s.some_gone', 'some_gone = s.some_gone'),
 'has 0 for a watershed without a body': (K, 'else if w = 0 || i.bare = 1 || s.some_part then s.parts', 'else if true then s.parts'),
 'gives each watershed the areas of the one before': (K, 'let a = shed_areas_of i gs l (w + 1) in', 'let a = shed_areas_of i gs l w in'),
 'forgets the last year': (K, '  if y < i.years then\n    let kharif = total_of', '  if y < i.years - 1 then\n    let kharif = total_of'),
 'accepts a body without a pixel': (K, 'some_of i x b g Exists && all', 'all'),
 'does not check the pixels': (K, 'if good_pixels i x then', 'if true then'),
 'does not check a layer': (K, 'if good_layer i l then', 'if true then'),
 'asks only the first pixel whether a body has data': (K, 'some_list i.years x q g', '(match g with p :: _ -> holds i.years x q p | [] -> false)'),
 'asks for the areas of the next body': (K, 'let each = years_of i b g 0 in', 'let each = years_of i (b + 1) g 0 in'),
 'puts the largest body number in no group': (K, '(mid - 1) false mid high l rest', '(mid - 1) true mid high l rest'),
 'keeps the extent of a body for its watershed': (K, 'let extent = shed_total_of i gs l w Extent in', 'let extent = shed_total_of i gs l w (Area (Kharif, 0)) in'),
 # definition, seen by a law
 'definition divides a part by the number of watersheds': (S, 'then equal_part t (Iarray.length l) (e - 1)', 'then equal_part t (1 + Iarray.length l) (e - 1)'),
 'definition takes the oldest year for the extent of a layer': (S, 'then share (big l.area (y - 1) (b - 1)) (big l.k (y - 1) (b - 1))', 'then (if 1 < y && 0 < cell l.area 0 (b - 1) && 0 < cell l.k 0 (b - 1) then share (big l.area 0 (b - 1)) (big l.k 0 (b - 1)) else share (big l.area (y - 1) (b - 1)) (big l.k (y - 1) (b - 1)))'),
 'refuses a list with two 0s': (V, '(item l (m - 1) = 0 || not (listed l (item l (m - 1)) (m - 1)))', 'not (listed l (item l (m - 1)) (m - 1))'),
 'refuses a number at its limit': (V, 'item a (k - 1) <= high', 'item a (k - 1) < high'),
 'refuses a pixel in 0 that its body does not list': (V, '(item x.holder (k - 1) = 0\n     || (match', '((match'),
 'accepts rabi above kharif': (V, 'cell l.kr y (b - 1) <= cell l.k y (b - 1)', 'true'),
 'accepts any body number': (V, 'full x.body (size x) 1 (Iarray.length i.lists)', 'full x.body (size x) 0 (Iarray.length i.lists)'),
 'allows no difference between area and share': (V, '(Bigint.add 1_000_000Z extent)', '0Z'),
 'definition rounds a half down': (S, 'Bigint.div (Bigint.add (Bigint.mul 2Z a) b) (Bigint.mul 2Z b)', 'Bigint.div (Bigint.sub (Bigint.add (Bigint.mul 2Z a) b) 1Z) (Bigint.mul 2Z b)'),
 'definition has water in zaid only for class 3': (S, '| Rabi -> c = 3 || c = 4', '| Rabi -> c = 3'),
 'definition leaves the last year out of the extent': (S, '| Extent -> ever_wet x p n', '| Extent -> ever_wet x p (n - 1)'),
 'definition loses what the division leaves': (S, '(Bigint.sub (Bigint.add t (Bigint.of_int m)) (Bigint.of_int (1 + e)))', 't'),
 'definition gives nothing for pixels in 0 outside the list': (S, 'i.split = 1 && some i.years x b (Lies w) (size x)', 'false'),
 'accepts split 1 for a layer': (V, 'i.split = 0\n  && full l.given', 'full l.given'),
 'swaps the two values of gaps in the definition and the code': (None, 'i.gaps = 0', 'i.gaps = 1'),
 'puts 500 m2 in the lowest class': (S, 'more 5_000_000Z extent', 'more 5_000_001Z extent'),
 'swaps the two values of bare': (None, 'i.bare = 1', 'i.bare = 0'),
 'takes a total area of 0 for an extent': (S, 'else if 0 < item l.whole (b - 1) then', 'else if true then'),
 'accepts a watershed twice in a list': (V, 'item l (m - 1) = 0 || not (listed l (item l (m - 1)) (m - 1))', 'true'),
 'counts class 0 as data': (S, 'has_data (c : int) = 1 <= c', 'has_data (c : int) = 0 <= c'),
}
# Eight kinds of hole that a contract can have, each with changes that would get through it. A list
# of files with a list of changes is the same mistake in the definition and in the code.
KINDS = {
 'Refuses everything': {
  'allows a little less than the difference of section 5': (V, '(Bigint.add 1_000_000Z extent)', '(Bigint.add 999_999Z extent)'),
  'layer must have a total area': (V, 'full l.whole (Iarray.length i.lists) (-1)', 'full l.whole (Iarray.length i.lists) 0'),
  'takes only a body of one watershed': (V, 'Iarray.length l <= 100', 'Iarray.length l <= 1'),
  'refuses everything': (V, '  1 <= i.years && i.years <= 100', '  false && 1 <= i.years && i.years <= 100'),
  'refuses more than 50 years': (V, 'i.years <= 100', 'i.years <= 50'),
  'refuses more than 1,000 bodies': (V, '  1 <= i.years && i.years <= 100', '  Iarray.length i.lists <= 1_000 && 1 <= i.years && i.years <= 100'),
  'refuses gaps 1': (V, '&& zero_or_one i.gaps', '&& i.gaps = 0'),
  'code refuses everything': (K, '  if good_common i then\n', '  if false && good_common i then\n'),
  'refuses a pixel of the largest area': (V, 'full x.ground (size x) 10_000 2_000_000_000', 'full x.ground (size x) 10_000 1_999_999_999'),
 },
 'Empty after a refusal': {
  'no figures of 8b when one table has a gap': (S, 'let[@def] shed_result (i : input) (w : int) (a : areas) : shed_result =\n  { water = a;', 'let[@def] shed_result (i : input) (w : int) (a : areas) : shed_result =\n  { water = (if cell i.cropped.triple 0 (w - 1) = -1 then { each = []; extent = a.extent } else a);'),
  'one missing body anywhere empties every watershed': ([S, K], [('(gone (look a t) && has_part i b w)', 'gone (look a t)'), ('    else s\n', '    else { s with some_gone = s.some_gone || gone (look a t) }\n')]),
  'refused layer gives empty results': (K, '(pieces_of i)) else Refused', '(pieces_of i)) else Accepted { bodies = []; sheds = []; left_over = { each = []; extent = 0Z } }'),
  'shares of a body empty when one year is missing': (S, '{ areas = a; shares = extent_shares a.extent a.each;', '{ areas = a; shares = (if gone (in_year a.each Kharif 0) then [] else extent_shares a.extent a.each);'),
  'code gives no watersheds when there is no body': (K, 'let sheds = sheds_of i gs l 0 in', 'let sheds = (match l with [] -> [] | _ -> sheds_of i gs l 0) in'),
  'a missing extent empties the years of a body': (K, '    { each; extent } :: bodies_of', '    { each = (if gone extent then [] else each); extent } :: bodies_of'),
 },
 'Same mistake twice': {
  'counts land with two crops twice': (S, 'Bigint.add (Bigint.of_int one) (Bigint.add (Bigint.of_int two)', 'Bigint.add (Bigint.add (Bigint.of_int one) (Bigint.of_int two)) (Bigint.add (Bigint.of_int two)'),
  'compares water of kharif with the land of each season': (S, '| Per_crops s -> share (look a (Area (s, y)))', '| Per_crops s -> share (look a (Area (Kharif, y)))'),
  'gives the share of kharif for rabi': (S, '| Water s -> share (look a (Area (s, y)))', '| Water s -> share (look a (Area ((match s with Rabi -> Kharif | _ -> s), y)))'),
  'field of rabi has the share of kharif': (S, 'rabi = mean i w a (Water Rabi)', 'rabi = mean i w a (Water Kharif)'),
  'mean area of rabi is that of kharif': (S, 'mean_rabi = mean i w a (Mean_area Rabi)', 'mean_rabi = mean i w a (Mean_area Kharif)'),
  'compares with kharif for both values of base': (S, 'if i.base = 0 then look a (Area (Kharif, y)) else a.extent', 'if i.base <= 1 then look a (Area (Kharif, y)) else a.extent'),
  'rounds the ratio down': (S, '    rounded (Bigint.mul 10_000Z (sum_of i w a (Mean_area Rabi) i.years)) (sum_of i w a (Mean_area Kharif) i.years)', '    Bigint.div (Bigint.mul 10_000Z (sum_of i w a (Mean_area Rabi) i.years)) (sum_of i w a (Mean_area Kharif) i.years)'),
  'rounds the mean down': (S, 'then rounded (sum_of i w a f i.years) (number_of i w a f i.years)', 'then Bigint.div (sum_of i w a f i.years) (number_of i w a f i.years)'),
  'swaps the two values of base': (S, 'if i.base = 0 then look', 'if i.base = 1 then look'),
  'swaps the two values of split': ([S, K, S, K], [('i.split = 1 && some i.years', 'i.split = 0 && some i.years'), ('i.split = 1 && some_of i x b g (Lies w)', 'i.split = 0 && some_of i x b g (Lies w)'), ('Pixels x when i.split = 1 -> sum', 'Pixels x when i.split = 0 -> sum'), ('Pixels x when i.split = 1 ->\n    ghost_', 'Pixels x when i.split = 0 ->\n    ghost_')]),
  'takes cropped land of kharif for rabi': (S, '| Rabi -> cell c.only_other y (w - 1)', '| Rabi -> cell c.only_kharif y (w - 1)'),
  'divides kharif by rabi': (S, '(sum_of i w a (Mean_area Rabi) i.years)) (sum_of i w a (Mean_area Kharif) i.years)', '(sum_of i w a (Mean_area Kharif) i.years)) (Bigint.add 1Z (sum_of i w a (Mean_area Rabi) i.years))'),
  'has class 3 for water in kharif only': (S, '| Rabi -> c = 3 || c = 4', '| Rabi -> c = 2 || c = 4'),
  'class 5 is water in kharif': (S, '| Kharif -> c = 2 ||', '| Kharif -> c = 5 || c = 2 ||'),
  'ratio in millionths': (S, 'Bigint.mul 10_000Z (sum_of', 'Bigint.mul 1_000_000Z (sum_of'),
  'swaps rabi and zaid in 8a': (S, 'rabi = mean i w a (Water Rabi); zaid = mean i w a (Water Zaid)', 'rabi = mean i w a (Water Zaid); zaid = mean i w a (Water Rabi)'),
 },
 'One direction': {
  'a year without cropped land counts as 0': (S, '  | Per_crops s -> share', '  | Per_crops s when Bigint.equal (crops i.cropped w s y) 0Z -> 0Z\n  | Per_crops s -> share'),
  'dry years do not count in the mean area': (S, '| Mean_area s -> look a (Area (s, y))', '| Mean_area s -> let v = look a (Area (Kharif, y)) in if more v 0Z then look a (Area (s, y)) else (-1Z)'),
  'ratio 0 when kharif is dry': (S, '(sum_of i w a (Mean_area Kharif) i.years)\n  else (-1Z)', '(sum_of i w a (Mean_area Kharif) i.years)\n  else 0Z'),
  'extent missing when one pixel has no data': (S, 'ever_seen x p n\n  | Lies', 'not (ever_seen x p n)\n  | Lies'),
  'left-over is never missing': ([S, K], [('  if any_missing i w t bodies 1 then', '  if w <> 0 && any_missing i w t bodies 1 then'), ('  if s.some_gone then', '  if w <> 0 && s.some_gone then')]),
  'year missing with gaps 1 always': ([S, K], [('else some i.years x b (Unseen y) (size x)', 'else true'), ('else some_of i x b g (Unseen y)', 'else true')]),
  'mean needs two years': (S, 'if more (number_of i w a f i.years) 0Z', 'if more (number_of i w a f i.years) 1Z'),
  'missing cropped land counts as 0': (S, 'if one = -1 || two = -1 || three = -1 then (-1Z)', 'if one = -1 && two = -1 then (-1Z)'),
  'no share under 1 m2 of extent': (S, 'more part (-1Z) && more whole 0Z', 'more part (-1Z) && more whole 9_999Z'),
  'code misses a year only when all pixels do': (K, 'else some_of i x b g (Unseen y)', 'else not (some_of i x b g (Seen y))'),
  'watershed without a body has 0 for every bare': ([S, K], [('else if w = 0 || i.bare = 1 || any_part i w bodies 1 then', 'else if true then'), ('else if w = 0 || i.bare = 1 || s.some_part then', 'else if true then')]),
  'a missing part counts as none': ([S, K], [('  if any_missing i w t bodies 1 then (-1Z)', '  if w <> 0 && any_missing i w t bodies 1 && false then (-1Z)'), ('if s.some_gone then (-1Z)', 'if false then (-1Z)')]),
 },
 'Length or outside': {
  'a year more than asked for': ([S, K], [('let[@def] body_areas (i : input) (b : int) : areas =\n  { each = body_years i b 0;', 'let[@def] body_areas (i : input) (b : int) : areas =\n  { each = { kharif = (-1Z); rabi = (-1Z); zaid = (-1Z) } :: body_years i b 0;'), ('    let each = years_of i b g 0 in', '    let each = { kharif = (-1Z); rabi = (-1Z); zaid = (-1Z) } :: years_of i b g 0 in')]),
  'shares of a body in one year too few': (S, '  | a :: later ->\n    { kharif = share a.kharif extent;', '  | [_] -> []\n  | a :: later ->\n    { kharif = share a.kharif extent;'),
  'watersheds after the last': ([S, K], [('  else []\n[@@decreases let w : int = w in let n : int = i.watersheds in if w < n then Bigint', '  else if w = i.watersheds then [shed_result i 0 (shed_areas i bodies 0)] else []\n[@@decreases let w : int = w in let n : int = i.watersheds in if w < n then Bigint'), ('    shed_result i (w + 1) a :: sheds_of i gs l (w + 1)\n  else []', '    shed_result i (w + 1) a :: sheds_of i gs l (w + 1)\n  else if w = i.watersheds then [shed_result i 0 (shed_areas_of i gs l 0)] else []')]),
  'leaves out years of a watershed': ([S, K], [('zaid = shed_total i bodies w (Area (Zaid, y)) } :: shed_years i bodies w (y + 1)', 'zaid = shed_total i bodies w (Area (Zaid, y)) } :: (if w = 0 then [] else shed_years i bodies w (y + 1))'), ('{ kharif; rabi; zaid } :: shed_years_of i gs l w (y + 1)', '{ kharif; rabi; zaid } :: (if w = 0 then [] else shed_years_of i gs l w (y + 1))')]),
  'gives the watersheds in reverse': ([S, K], [('shed_result i (w + 1) (shed_areas i bodies (w + 1)) ::', 'shed_result i (i.watersheds - w) (shed_areas i bodies (i.watersheds - w)) ::'), ('let a = shed_areas_of i gs l (w + 1) in\n    shed_result i (w + 1) a', 'let a = shed_areas_of i gs l (i.watersheds - w) in\n    shed_result i (i.watersheds - w) a')]),
  'code gives one body too few': (K, 'bodies = body_results l;', 'bodies = (match body_results l with [] -> [] | _ :: r -> r);'),
  'left-over has one year': (K, 'let left_over = shed_areas_of i gs l 0 in', 'let left_over = (let a = shed_areas_of i gs l 0 in match a.each with y :: _ -> { a with each = [y] } | [] -> a) in'),
 },
 'Empty hypothesis': {
  'accepts only input without cropped land, so its laws are empty': (V, 'v = -1 || v = 0 || (10_000 <= v && v <= 100_000_000_000_000)', 'v = -1'),
  'takes an extent of 0 as given': (S, 'if 0 < item l.given (b - 1) then', 'if 0 <= item l.given (b - 1) then'),
  'extent recovered though one is given': (S, 'if 0 < item l.given (b - 1) then', 'if 0 < item l.given (b - 1) && cell l.area 0 (b - 1) = -1 then'),
  'the largest extent is refused, so no law speaks of it': (V, 'full l.given (Iarray.length i.lists) (-1) 100_000_000_000_000', 'full l.given (Iarray.length i.lists) (-1) 99_999_999_999_999'),
 },
 'Claims too much': {
  'area of a layer is checked only when the extent is 1 km2': (V, 'item l.given (b - 1) <= 0 || cell', 'item l.given (b - 1) <= 10_000_000_000 || cell'),
  'total area counts only some pixels': (V, 'Bigint.add (whole_area a (k - 1)) (Bigint.of_int (item a (k - 1)))', 'Bigint.add (whole_area a (k - 1)) (if k = 1 then 0Z else Bigint.of_int (item a (k - 1)))'),
  'total of the extents is that of the largest': (V, 'then 0Z else layer_extent n l b)', 'then 0Z else if more (extents n l (b - 1)) (layer_extent n l b) then 0Z else Bigint.sub (layer_extent n l b) (extents n l (b - 1)))'),
  'total of the pixels is their number times the first': (V, 'not (more (whole_area x.ground (size x)) 100_000_000_000_000Z)', 'not (more (Bigint.mul (whole_area x.ground (if size x = 0 then 0 else 1)) (Bigint.of_int (size x))) 100_000_000_000_000Z)'),
  'allows twice the difference': (V, '(Bigint.add 1_000_000Z extent)', '(Bigint.add 2_000_000Z (Bigint.mul 2Z extent))'),
  'does not compare the area with the share': (V, 'item l.given (b - 1) <= 0 || cell', 'true || cell'),
 },
 'Unlinked argument': {
  'water of the year before': (S, '| Area (s, y) -> wet s (cell x.classes y p)', '| Area (s, y) -> wet s (cell x.classes (if y = 0 then 0 else y - 1) p)'),
  'watersheds 1 and 2 change places by pixels': (S, '| Held w -> item x.holder p = w', '| Held w -> item x.holder p = (if w = 1 then 2 else if w = 2 then 1 else w)'),
  'watersheds 1 and 2 change places by list': (S, '(if item l (e - 1) = w then equal_part', '(if item l (e - 1) = (if w = 1 then 2 else if w = 2 then 1 else w) then equal_part'),
  'extent of a watershed is that of its water in the first year': ([S, K], [('extent = shed_total i bodies w Extent', 'extent = shed_total i bodies w (Area (Kharif, 0))'), ('shed_total_of i gs l w Extent', 'shed_total_of i gs l w (Area (Kharif, 0))')]),
  'list of the body before': (S, 'if 1 <= b && b <= Iarray.length i.lists then\n    let j : {k : int | 0 <= k && k < Iarray.length i.lists} = b - 1 in', 'if 1 <= b && b <= Iarray.length i.lists then\n    let j : {k : int | 0 <= k && k < Iarray.length i.lists} = (if b = 1 then 0 else b - 2) in'),
  'cropped land of watershed 1 for all': ([S, K], [('shed_result i (w + 1) (shed_areas i bodies (w + 1))', 'shed_result i 1 (shed_areas i bodies (w + 1))'), ('    shed_result i (w + 1) a', '    shed_result i 1 a')]),
  'left-over is that of watershed 1': ([S, K], [('left_over = shed_areas i (all_bodies i 1) 0', 'left_over = shed_areas i (all_bodies i 1) 1'), ('let left_over = shed_areas_of i gs l 0 in', 'let left_over = shed_areas_of i gs l 1 in')]),
  'total of 10^14 not checked': (V, 'not (more (whole_area x.ground (size x)) 100_000_000_000_000Z)', 'true'),
  'code takes the list of the next body': (K, 'then\n      let v = look a t in\n      let p = part_of i b g w t v in', 'then\n      let v = look a t in\n      let p = part_of i b g (w + 1) t v in'),
  'class of a body comes from its first year': (S, 'class_ = size_class a.extent }', 'class_ = size_class (in_year a.each Kharif 0) }'),
 },
}
def changes(change):
    """(file, old, new) for each place."""
    part, *rest = change
    if part is None: return [(f, *rest) for f in (S, K) if rest[0] in (here/f'{f}.ml').read_text()]
    if isinstance(part, str): return [(part, *rest)]
    return [(f, *c) for f, c in zip(part, *rest)]
def compile_with(change):
    """Files before the first change are taken as built."""
    with tempfile.TemporaryDirectory() as t:
        t = pathlib.Path(t); text = {f: (here/f'{f}.ml').read_text() for f in PROVED}
        todo = changes(change) if change else []; assert todo or not change, change
        for f, a, b in todo:
            assert a in text[f], f'the text to change is not in {f}: {a}'
            text[f] = text[f].replace(a, b) if change[0] is None else text[f].replace(a, b, 1)
        first = min((PROVED.index(f) for f, *_ in todo), default=0)
        for f in built.iterdir():
            if f.stem in ['values', 'rounding'] + PROVED[:first] and f.suffix != '.ml': shutil.copy(f, t)
        for f in PROVED: (t/f'{f}.ml').write_text(text[f])
        shutil.copy(here/'edges.ml', t); voxc = str(here.parent/'areas/voxc')
        for f in PROVED[first:]:
            r = subprocess.run([voxc, '-c', f + '.ml'], cwd=t, capture_output=True, text=True, stdin=subprocess.DEVNULL)
            if r.returncode: return 'rejected' if 'could not be proved' in r.stdout + r.stderr else 'other error', f + ': ' + ' '.join((r.stdout + r.stderr).split())[:300]
        if change: return 'accepted', ''
        r = subprocess.run([voxc, *(f + '.cmx' for f in ['values', 'rounding'] + PROVED), 'edges.ml', '-o', 'edges'], cwd=t, capture_output=True, text=True, stdin=subprocess.DEVNULL)
        if r.returncode: return 'other error', r.stderr[:400]
        r = subprocess.run([str(t/'edges')], capture_output=True, text=True)
        return ('examples agree' if r.returncode == 0 else 'example fails'), r.stdout[:200] + r.stderr[:200]
bad = 0
with ThreadPoolExecutor(4) as pool:
    assert compile_with(None)[0] == 'examples agree', 'the unchanged files do not pass'
    print('unchanged: accepted, and all examples agree')
    for kind, table in {'Other mistakes': REJECTED, **KINDS}.items():
        good = 0; print(f'-- {kind}')
        for name, (got, out) in zip(table, pool.map(compile_with, table.values())):
            ok = got == 'rejected'; good += ok; bad += not ok
            print(f'{got:14} {name}', '' if ok else '  <-- NOT EXPECTED ' + out)
        print(f'{good} of {len(table)} rejected')
sys.exit(bad > 0)
