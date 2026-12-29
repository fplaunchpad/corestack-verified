"""Apply one deliberate mistake at a time. Vox has to reject it, or else the examples have to find it.

Run build.sh first. breaks.py [WORDS] runs only the mistakes with WORDS in their line. Kinds: code, definition, both, runner, text.
"runner" is in job.ml, which has no proof, so only an example can tell. "text" is a way round warning 228, and the search
in build.sh has to stop it before anything is compiled.
"both" is the same mistake in the definition and in the code, so that only the second statement or an example can tell.
"everywhere" is in the second statement too, so that only an example can tell."""
import pathlib, re, shutil, subprocess, sys, tempfile, os
from concurrent.futures import ThreadPoolExecutor
here = pathlib.Path(__file__).parent.resolve(); out = here.parent/'build'/'completions'; voxc = here.parent/'areas'/'voxc'
os.environ.setdefault('VOX', str(here.parent.parent/'.tools/vox/_install/bin/ocamlopt'))
PACK = {'distances': 'plant', 'to_target': 'plant', 'to_feature': 'plant', 'density': 'forest', 'position_index': 'relief'}
ORDER = ['two_codes', 'trees', 'single', 'sown_percent', 'curve_number', 'distances', 'to_target', 'to_feature', 'density', 'position_index']
B = [
 ('-', 'nothing changed', 'code', [('trees', 'open Values', 'open Values'), ('distances', 'open Spec', 'open Spec'), ('density', 'open Values', 'open Values'), ('position_index', 'open Ring', 'open Ring')]),
 ('106', 'adds the classes 6 and 12', 'code', [('trees', 'both s 6 13 p', 'both s 6 12 p')]),
 ('106', 'is defined with 6 and 12', 'definition', [('trees', 'is_figure 6 13 p f &&', 'is_figure 6 12 p f &&')]),
 ('106', 'classes 6 and 12', 'both', [('trees', '6 13', '6 12'), ('trees', '(6, 13)', '(6, 12)')]),
 ('106', 'square metres rounded down', 'both', [('two_codes', 'Rounding.Nearest', 'Rounding.Down')]),
 ('106', 'class 13 alone', 'code', [('two_codes', 'let cm2 = x + y in', 'let cm2 = y in')]),
 ('106', 'refuses everything', 'code', [('trees', 'let o = both s 6 13 p in', 'let o = None in')]),
 ('116', 'adds the classes 8 and 10', 'code', [('single', 'both s 8 9 p', 'both s 8 10 p')]),
 ('116', 'is defined with 8 and 10', 'definition', [('single', 'is_figure 8 9 p f &&', 'is_figure 8 10 p f &&')]),
 ('116', 'classes 8 and 10', 'both', [('single', '8 9', '8 10'), ('single', '(8, 9)', '(8, 10)')]),
 ('116', 'land without data is not said', 'code', [('two_codes', 'let f = { cm2; m2; unknown } in', 'let f = { cm2; m2; unknown = 0 } in')]),
 ('58', 'counts class 9 for 10', 'code', [('sown_percent', 'w = 8 || w = 10 || w = 11', 'w = 8 || w = 9 || w = 11')]),
 ('58', 'land without data in the season is compared', 'code', [('sown_percent', '1 <= v && v <= 13 && check_data i r k 8)', 'check_data i r k 8)')]),
 ('58', 'land without data in the season is compared', 'both', [('sown_percent', '1 <= v && v <= 13 && check_data i r k 8)', 'check_data i r k 8)'), ('sown_percent', 'data_before i r k 8 && has_data (value_at i i.season r k)', 'data_before i r k 8')]),
 ('58', 'data in the season alone is enough', 'both', [('sown_percent', '1 <= v && v <= 13 && check_data i r k 8)', '1 <= v && v <= 13)'), ('sown_percent', 'data_before i r k 8 && has_data (value_at i i.season r k)', 'has_data (value_at i i.season r k)')]),
 ('58', 'data in seven of the eight years is enough', 'both', [('sown_percent', 'check_data i r k 8)', 'check_data i r k 7)'), ('sown_percent', 'data_before i r k 8 && has_data (value_at i i.season r k)', 'data_before i r k 7 && has_data (value_at i i.season r k)')]),
 ('58', 'data in all maps up to the season is asked', 'both', [('sown_percent', 'check_data i r k 8)', 'check_data i r k (if i.season < 8 then 8 else i.season))'), ('sown_percent', 'data_before i r k 8 && has_data (value_at i i.season r k)', 'data_before i r k (if i.season < 8 then 8 else i.season) && has_data (value_at i i.season r k)')]),
 ('58', 'class 13 is no data', 'both', [('sown_percent', 'let[@def] has_data (v : int) = 1 <= v && v <= 13', 'let[@def] has_data (v : int) = 1 <= v && v <= 12'), ('sown_percent', '1 <= v && v <= 13 && check_data i r k (n - 1)', '1 <= v && v <= 12 && check_data i r k (n - 1)'), ('sown_percent', '1 <= v && v <= 13 && check_data i r k 8)', '1 <= v && v <= 12 && check_data i r k 8)')]),
 ('58', 'value 0 is data', 'both', [('sown_percent', 'let[@def] has_data (v : int) = 1 <= v && v <= 13', 'let[@def] has_data (v : int) = 0 <= v && v <= 13'), ('sown_percent', '1 <= v && v <= 13 && check_data i r k (n - 1)', '0 <= v && v <= 13 && check_data i r k (n - 1)'), ('sown_percent', '1 <= v && v <= 13 && check_data i r k 8)', '0 <= v && v <= 13 && check_data i r k 8)')]),
 ('58', 'the land sown is taken on all land', 'code', [('sown_percent', '    v = 1 && (let w', '    (let w')]),
 ('58', 'the land sown is taken on all land', 'both', [('sown_percent', '    v = 1 && (let w', '    (let w'), ('sown_percent', '  | Sown j -> is_common i r k && is_kharif', '  | Sown j -> is_kharif')]),
 ('58', 'all land without the pixels that have no data', 'both', [('sown_percent', '  | All -> 0 <= value_at i i.season r k', '  | All -> has_data (value_at i i.season r k)'), ('sown_percent', '0 <= value i i.season r k))', 'let v = value i i.season r k in ghost_ (has_data_def v); 1 <= v && v <= 13))')]),
 ('58', 'the common land given as all land', 'code', [('sown_percent', 'let l = { common; all = all_area space i } in', 'let l = { common; all = common } in')]),
 ('58', 'the common and all land are exchanged', 'both', [('sown_percent', 'let l = { common; all = all_area space i } in', 'let l = { common = all_area space i; all = common } in'), ('sown_percent', 'l.common = part_area i Common && l.all = part_area i All && is', 'l.all = part_area i Common && l.common = part_area i All && is')]),
 ('58', 'no common land is never', 'both', [('sown_percent', 'if common = 0 then begin ghost_ (is_found_def i No_common); No_common end', 'if common = 0 then begin ghost_ (is_found_def i Never); Never end'), ('sown_percent', '  | No_common -> part_area i Common = 0', '  | No_common -> false'), ('sown_percent', '  | Never -> 0 < part_area i Common && all_fit', '  | Never -> part_area i Common = 0 || all_fit')]),
 ('58', 'a least area of the common land is asked', 'both', [('sown_percent', 'if common = 0 then begin', 'if common <= 1000 then begin'), ('sown_percent', '  | No_common -> part_area i Common = 0', '  | No_common -> part_area i Common <= 1000')]),
 ('58', 'the first year is left out', 'code', [('sown_percent', 'eight_years space i c 0 0', 'eight_years space i c 1 0')]),
 ('58', 'the mean of seven years', 'definition', [('sown_percent', 'f.eight = sown_in i 8 &&', 'f.eight = sown_in i 7 &&')]),
 ('58', 'the sum of eight years for their mean', 'both', [('sown_percent', 'of_int q * of_int all <= 80_000Z * of_int s && 80_000Z * of_int s <', 'of_int q * of_int all <= 10_000Z * of_int s && 10_000Z * of_int s <'), ('sown_percent', 'let top = Bigint.mul 80_000Z', 'let top = Bigint.mul 10_000Z')]),
 ('58', 'classes 8, 9 and 11', 'both', [('sown_percent', 'let[@def] is_kharif (v : int) = v = 8 || v = 10 || v = 11', 'let[@def] is_kharif (v : int) = v = 8 || v = 9 || v = 11'), ('sown_percent', 'w = 8 || w = 10 || w = 11', 'w = 8 || w = 9 || w = 11')]),
 ('58', 'the class of the sum and not of the mean', 'both', [('sown_percent', 'sown_level (8 * f.now) f.eight', 'sown_level f.now f.eight'), ('sown_percent', 'sown_land (8 * now) eight', 'sown_land now eight')]),
 ('7', 'reads the next bin of slope', 'code', [('curve_number', 'let bin = if steep then 10 else 9 in', 'let bin = if steep then 11 else 9 in')]),
 ('7', 'water without a number runs off', 'code', [('curve_number', 'else if cover >= 6 && not runs then begin', 'else if cover >= 6 && runs then begin')]),
 ('7', 'the group is not looked at', 'definition', [('curve_number', 'else if g < 0 || g > 3 then (match a with No_group', 'else if g < 0 then (match a with No_group')]),
 ('7', 'crops on A have 65', 'both', [('curve_number', 'of_group g 64 75 82 85', 'of_group g 65 75 82 85'), ('curve_number', 'of_group_def g 64', 'of_group_def g 65'), ('curve_number', 'of_group_def h 64', 'of_group_def h 65')]),
 ('7', 'grass on C has 47', 'both', [('curve_number', '| 1 | 2 -> of_group g 39 61 74 80', '| 1 -> of_group g 39 61 47 80 | 2 -> of_group g 39 61 74 80')]),
 ('7', 'water has 0', 'both', [('curve_number', '| _ -> 100\n', '| _ -> 0\n')]),
 ('7', 'grass and crops are exchanged', 'both', [('curve_number', '2 -> 1 | 3 -> 6 | 4 -> 4', '2 -> 4 | 3 -> 6 | 4 -> 1')]),
 ('193', 'lost and counted are exchanged', 'code', [('density', 'times_area l a else', 'times_area a l else')]),
 ('193', 'the rate of the first region for all', 'code', [('density', 'let d = get rates r in', 'let d = get rates 0 in')]),
 ('193', '0 for a pixel that is not known', 'definition', [('density', 'item s.before i = 0 then d = 0 else d = -1', 'item s.before i = 0 then d = 0 else d = 0')]),
 ('193', 'a tenth of the area', 'both', [('density', '<= 625_000_000Z * of_int lost && 625_000_000Z * of_int lost <', '<= 62_500_000Z * of_int lost && 62_500_000Z * of_int lost <'), ('density', 'yn = 625_000_000Z', 'yn = 62_500_000Z')]),
 ('193', '0 where the region has no rate', 'both', [('density', '| None -> d = -2)', '| None -> d = 0)'), ('density', '| None -> d = -2\n', '| None -> d = 0\n'), ('density', '(prediction_of_def s r (-2)); -2', '(prediction_of_def s r 0); 0')]),
 ('193', 'the application learns from the test', 'both', [('density', '= application_stage m far 0', '= test_stage m far 0'), ('density', 'application_stage_def', 'test_stage_def'), ('density', 'Risk.application_clean', 'Risk.test_clean')]),
 ('193', 'the threshold 25 m farther', 'code', [('density', 'let far = threshold.far in\n      let c', 'let far = threshold.far + 25 in\n      let c')]),
 ('203', 'the upper end of the root', 'code', [('distances', '(Exact.is_root_def x low); low end', '(Exact.is_root_def x low); high end')]),
 ('203', 'zero without a target', 'code', [('distances', '(is_distance_def l s h w y x (-1)); -1 end', '(is_distance_def l s h w y x (-1)); 0 end')]),
 ('203', 'the width for its square', 'definition', [('distances', 'Side w -> of_int w * of_int w |', 'Side w -> of_int w |')]),
 ('203', 'the width for its square', 'both', [('distances', 'Side w -> of_int w * of_int w |', 'Side w -> of_int w |'), ('distances', 'let w = Bigint.of_int w in Bigint.mul w w', 'Bigint.of_int w')]),
 ('203', 'the value above the target', 'both', [('to_target', 'high = i.target', 'high = i.target + 1')]),
 ('203', 'the value for no data is a target', 'both', [('to_target', 'gap = i.gap }', 'gap = None }')]),
 ('222', 'orders 3 to 6', 'code', [('to_feature', 'let z = mask { low = 3; high = 7; gap = None } m', 'let z = mask { low = 3; high = 6; gap = None } m')]),
 ('222', 'orders from 2', 'definition', [('to_feature', 'Marked z -> is_mask { low = 3;', 'Marked z -> is_mask { low = 2;')]),
 ('222', 'orders from 2', 'both', [('to_feature', '{ low = 3;', '{ low = 2;')]),
 ('222', 'a metre has 100 squares of a centimetre', 'both', [('distances', 'Ground a -> 100Z * of_int', 'Ground a -> 1Z * of_int'), ('distances', 'Bigint.mul 100Z (', 'Bigint.mul 1Z (')]),
 ('222', 'any road value from 1', 'both', [('to_feature', '{ low = 1; high = 1;', '{ low = 1; high = 9;')]),
 ('222', 'the lowest class in every tie', 'both', [('to_feature', 'Built_up (tie\', years\') -> tie === tie\'', 'Built_up (tie\', years\') -> tie\' === Lowest'), ('to_feature', 'Built_up (tie, years) in', 'Built_up (Lowest, years) in')]),
 ('121', 'the sums of the other scale', 'code', [('position_index', 'indexes f.large_position f.large_sums in', 'indexes f.large_position f.small_sums in')]),
 ('121', 'one thousandth higher', 'code', [('position_index', '4_000_000_001 + 500 in', '4_000_000_001 + 501 in')]),
 ('121', 'half a point without rounding', 'definition', [('position_index', '(Root.far s.n s.sum t) (q - 500)\n\nlet[@def] cell_is', '(Root.far s.n s.sum t) (q - 5)\n\nlet[@def] cell_is')]),
 ('121', 'no half', 'both', [('position_index', '(Root.far s.n s.sum t) (q - 500)\n\nlet[@def] cell_is', '(Root.far s.n s.sum t) q\n\nlet[@def] cell_is'), ('position_index', '4_000_000_001 + 500 in', '4_000_000_001 in')]),
 ('121', 'tens for hundreds', 'both', [('position_index', '100_000Z * (n * of_int t - sum)\nend', '10_000Z * (n * of_int t - sum)\nend')]),
 ('121', '0 where all positions are equal', 'both', [('position_index', '<= 0 then q = none ()', '<= 0 then q = (if t = none () then none () else 500)'), ('position_index', 'if Bigint.compare v 0Z <= 0 then none ()', 'if Bigint.compare v 0Z <= 0 then 500'), ('position_index', '(is_index_def s (at p r i) (none ()));', '(is_index_def s (at p r i) (none ()); is_index_def s (at p r i) 500);')]),

 # the changes that the first review found, and more of the same kinds
 ('106', 'raises on a map of more than 3 rows', 'code', [('trees', 'let o = both s 6 13 p in', 'if Iarray.length p.values > 3 then raise Exit;\n  let o = both s 6 13 p in')]),
 ('106', 'the area without data is always 0', 'both', [('two_codes', 'f.unknown = area No_data p n && Rounding', 'f.unknown = 0 && Rounding'), ('two_codes', 'let f = { cm2; m2; unknown } in', 'let _ = unknown in let f = { cm2; m2; unknown = 0 } in')]),
 ('106', 'values down to -9 are outside', 'both', [('two_codes', '(v : int) = -1 <= v', '(v : int) = -9 <= v'), ('two_codes', 'ghost_ (value_fits_def k x); -1 <= x', 'ghost_ (value_fits_def k x); -9 <= x')]),
 ('106', 'at most 39,999 columns', 'both', [('two_codes', 'n <= 40_000 && width p.values <= 40_000', 'n <= 40_000 && width p.values <= 39_999'), ('two_codes', 'n <= 40_000 && w <= 40_000', 'n <= 40_000 && w <= 39_999')]),
 ('106', 'at most 39,999 rows', 'both', [('two_codes', 'n <= 40_000 && width p.values', 'n <= 39_999 && width p.values'), ('two_codes', 'n <= 40_000 && w <= 40_000', 'n <= 39_999 && w <= 40_000')]),
 ('116', 'a pixel above 1,000,000 cm2 is refused', 'both', [('two_codes', '(a : int) = 1 <= a && a <= 2_000_000_000', '(a : int) = 1 <= a && a <= 1_000_000'), ('two_codes', 'ghost_ (ground_fits_def i a); 1 <= a && a <= 2_000_000_000', 'ghost_ (ground_fits_def i a); 1 <= a && a <= 1_000_000')]),
 ('116', 'refused when a pixel has no data', 'both', [('single', 'match o with None -> not (good p) | Some f', 'match o with None -> not (good p) || 0 < area No_data p (Iarray.length p.values) | Some f'),
   ('single', 'Rounding.Exact.nearest_def f.cm2 10_000 f.m2);\n  o', 'Rounding.Exact.nearest_def f.cm2 10_000 f.m2);\n  match o with Some f when f.unknown > 0 -> ghost_ (is_single_def p None; right_def 8 9 p (Some f); is_figure_def 8 9 p f); None | _ -> o')]),
 ('58', 'the season before the eight years', 'code', [('sown_percent', '    match eight_years space i c 0 0 with', '    let y = sown_area space i c i.season in\n    if y > 50_000_000_000_000 then begin ghost_ (fits_def i i.season; is_found_def i (Large i.season); turn_def i i.season); Large i.season end else\n    match eight_years space i c 0 0 with')]),
 ('58', 'the last of the eight years first', 'code', [('sown_percent', '    match eight_years space i c 0 0 with', '    let z = sown_area space i c 7 in\n    if z > 50_000_000_000_000 then begin ghost_ (fits_def i 7; is_found_def i (Large 7); turn_def i 7); Large 7 end else\n    match eight_years space i c 0 0 with')]),
 ('58', 'never before the season is looked at', 'code', [('sown_percent', '      if now > 50_000_000_000_000 then begin', '      if eight = 0 then begin ghost_ (is_found_def i Never); Never end else\n      if now > 50_000_000_000_000 then begin')]),
 ('58', 'never before the season is looked at', 'both', [('sown_percent', '      if now > 50_000_000_000_000 then begin', '      if eight = 0 then begin ghost_ (is_found_def i Never); Never end else\n      if now > 50_000_000_000_000 then begin'), ('sown_percent', 'all_fit i 8 && fits i i.season && sown_in i 8 = 0', 'all_fit i 8 && sown_in i 8 = 0')]),
 ('58', 'large is looked at on the whole maps', 'definition', [('sown_percent', 'let[@def] fits (i : input) (j : int) = sown i j <= 50_000_000_000_000', 'let[@def] fits (i : input) (j : int) = part_area i All <= 50_000_000_000_000')]),
 ('58', 'large before no common land', 'code', [('sown_percent', 'if common = 0 then begin ghost_ (is_found_def i No_common); No_common end', 'if false then No_common')]),
 ('58', 'raises when the season is one of the eight', 'code', [('sown_percent', '  if check_accepted i then begin\n', '  if i.season < 7 then raise Exit;\n  if check_accepted i then begin\n')]),
 ('58', 'other pixels outside are accepted', 'both', [('sown_percent', 'Iarray.length row = Iarray.length a && Fill.every (like a) row 0 (Iarray.length row)\n', 'Iarray.length row = Iarray.length a\n'), ('sown_percent', 'Iarray.length row = Iarray.length a && is_like a row end', 'Iarray.length row = Iarray.length a end')]),
 ('58', 'large from 500 square kilometres', 'both', [('sown_percent', 'sown i j <= 50_000_000_000_000', 'sown i j <= 5_000_000_000_000'), ('sown_percent', 'if a > 50_000_000_000_000', 'if a > 5_000_000_000_000'), ('sown_percent', 'if now > 50_000_000_000_000', 'if now > 5_000_000_000_000')]),
 ('58', 'nine maps are needed', 'both', [('sown_percent', '8 <= n && 0 <= i.season', '9 <= n && 0 <= i.season')]),
 ('58', 'a season after 2027 is refused', 'both', [('sown_percent', '8 <= n && 0 <= i.season', '8 <= n && i.season <= 10 && 0 <= i.season')]),
 ('58', 'the season of 2026 needs data in 2025 too', 'everywhere', [('sown_percent', '1 <= v && v <= 13 && check_data i r k 8)', '1 <= v && v <= 13 && check_data i r k 8 && (if i.season = 9 then (let w = value i 8 r k in ghost_ (has_data_def w); 1 <= w && w <= 13) else true))'),
  ('sown_percent', 'data_before i r k 8 && has_data (value_at i i.season r k)', 'data_before i r k 8 && has_data (value_at i i.season r k) && (i.season <> 9 || has_data (value_at i 8 r k))'),
  ('sown_percent', '&& is_class i 7 r k && is_class i i.season r k', '&& is_class i 7 r k && is_class i i.season r k && (i.season <> 9 || is_class i 8 r k)'),
  ('sown_percent', 'is_common_def i r k; same_class i i.season r k;', 'is_common_def i r k; same_class i i.season r k; (if i.season = 9 then same_class i 8 r k else ());')]),
 ('58', 'the season cannot be the first year', 'both', [('sown_percent', '8 <= n && 0 <= i.season', '8 <= n && 1 <= i.season')]),
 ('58', 'the two areas are exchanged', 'both', [('sown_percent', 'f.now = sown i i.season && f.eight = sown_in i 8 && 0 < f.eight && 0 <= f.percent\n    && Exact.is_percent f.now f.eight f.percent && f.level = Drought_spec.sown_level (8 * f.now) f.eight', 'f.eight = sown i i.season && f.now = sown_in i 8 && 0 < f.now && 0 <= f.percent\n    && Exact.is_percent f.eight f.now f.percent && f.level = Drought_spec.sown_level (8 * f.eight) f.now'), ('sown_percent', 'let f = { now; eight; percent; level } in', 'let f = { now = eight; eight = now; percent; level } in')]),
 ('7', 'snow is bare ground', 'both', [('curve_number', '| 6 -> 5 | 7 -> 3 | _ -> -1', '| 6 -> 5 | 7 | 8 -> 3 | _ -> -1')]),
 ('7', 'the switch for water the wrong way round', 'both', [('curve_number', '= answer_of runs (cover_of_label label)', '= answer_of (not runs) (cover_of_label label)'), ('curve_number', 'look_up runs (cover_of_label label)', 'look_up (not runs) (cover_of_label label)')]),
 ('7', 'the switch the wrong way round everywhere', 'both', [('curve_number', 'cover >= 6 && not runs then', 'cover >= 6 && runs then')]),
 ('7', 'the class is read in the next season', 'both', [('curve_number', 'else answer_of runs (Join_spec.cover kind season)', 'else answer_of runs (Join_spec.cover kind (season + 1))'), ('curve_number', 'look_up runs (Join_kernel.cover_of kind season)', 'look_up runs (Join_kernel.cover_of kind (season + 1))')]),
 ('7', 'season 3 is accepted', 'both', [('curve_number', 'if season < 0 || season > 2 then', 'if season < 0 || season > 3 then')]),
 ('7', 'soils 11 to 14 are D', 'both', [('curve_number', '(cover_of_label label) (Join_spec.group soil) a\n', '(cover_of_label label) (if 11 <= soil && soil <= 14 then 3 else Join_spec.group soil) a\n'), ('curve_number', '(cover_of_label label) (Join_kernel.group_of soil)', '(cover_of_label label) (if 11 <= soil && soil <= 14 then 3 else Join_kernel.group_of soil)')]),
 ('7', 'soil without a code has no group', 'both', [('curve_number', '(cover_of_label label) (Join_spec.group soil) a\n', '(cover_of_label label) (if soil = 0 then -1 else Join_spec.group soil) a\n'), ('curve_number', '(cover_of_label label) (Join_kernel.group_of soil)', '(cover_of_label label) (if soil = 0 then -1 else Join_kernel.group_of soil)')]),
 ('7', 'units: water that holds all rain is -1', 'both', [('curve_number', 'Number n -> n | Holds_all -> 0 | No_cover', 'Number n -> n | Holds_all -> -1 | No_cover')]),
 ('7', 'units: other lengths are accepted', 'both', [('curve_number', 's <= 2 && Iarray.length l.soil = Iarray.length l.kind in', 's <= 2 in'), ('curve_number', 's <= 2 && Iarray.length l.soil = Iarray.length l.kind then', 's <= 2 then')]),
 ('7', 'always differs', 'both', [('curve_number', 'let fit : bool = fits (steeper runs cover g) (flatter runs cover g) (number cover g) in', 'let fit : bool = false in'), ('curve_number', 'if fits (entry runs cover g true) (entry runs cover g false) n then Number n else Differs', 'Differs')]),
 ('193', 'the choice 2 of the gap is refused', 'both', [('density', '| Bad_maps -> not (valid m)', '| Bad_maps -> not (valid m) || m.gap = 2'), ('density', 'if not (Threshold.is_valid m) then', 'if not (Threshold.is_valid m) || m.gap = 2 then')]),
 ('193', 'no classes when one pixel was lost', 'both', [('density', '| No_classes -> valid m && losses m.inside m.s1 m.s3 (size m) = 0', '| No_classes -> valid m && losses m.inside m.s1 m.s3 (size m) <= 1'), ('density', 'if all = 0 then begin', 'if all <= 1 then begin')]),
 ('193', 'the bad input has no classes', 'both', [('density', '| No_classes -> valid m && losses', '| No_classes -> not (valid m) || losses'), ('density', 'ghost_ (defined_def m Bad_maps); Bad_maps end', 'ghost_ (defined_def m No_classes); No_classes end')]),
 ('193', 'the threshold is not that of the losses', 'both', [('density', '&& is_threshold m b.threshold\n', '\n'), ('density', 'let b = { threshold; test; application } in', 'let b = { threshold = { threshold with low = 0 }; test; application } in')]),
 ('193', 'fitted and predicted are exchanged', 'both', [('density', 'Fill.every (fitted_is s) d.fitted 0 n && Fill.every (predicted_is s) d.predicted 0 n', 'Fill.every (fitted_is s) d.predicted 0 n && Fill.every (predicted_is s) d.fitted 0 n'), ('density', 'let d = { fitted; predicted } in', 'let d = { fitted = predicted; predicted = fitted } in')]),
 ('203', 'raises when there is no target', 'code', [('to_target', '    let r = { mask; distances } in', '    if Iarray.length distances = 1 && w = 1 then raise Exit;\n    let r = { mask; distances } in')]),
 ('203', 'a pixel wider than 100 m is refused', 'both', [('distances', '| Side w -> 1 <= w && w <= 1_000_000', '| Side w -> 1 <= w && w <= 100_000')]),
 ('203', '0 without a target', 'both', [('distances', '= nowhere then d = -1', '= nowhere then d = 0'), ('distances', '(is_distance_def l s h w y x (-1)); -1 end', '(is_distance_def l s h w y x 0); 0 end')]),
 ('203', 'at most 999,999 rows', 'both', [('distances', 'Iarray.length m <= 1_000_000 && columns_in m', 'Iarray.length m <= 999_999 && columns_in m'), ('distances', 'Iarray.length m <= 1_000_000 && w', 'Iarray.length m <= 999_999 && w')]),
 ('203', 'the mask has 2 at the targets', 'both', [('distances', 'then 1 else 0)', 'then 2 else 0)'), ('distances', 'v <> g) then 1 else 0 in', 'v <> g) then 2 else 0 in')]),
 ('222', 'raises on settlements', 'code', [('to_feature', '      | Settlements (tie, years) -> Built_up (tie, years) in\n', '      | Settlements (_, _) -> raise Exit in\n')]),
 ('222', 'years with other columns are accepted', 'both', [('to_feature', 'Iarray.length c = Iarray.length a\n    && columns_in b = columns_in a && columns_in c = columns_in a', 'Iarray.length c = Iarray.length a'), ('to_feature', 'Iarray.length c = Iarray.length a\n    && count_columns b = count_columns a && count_columns c = count_columns a', 'Iarray.length c = Iarray.length a')]),
 ('222', 'years with other rows are accepted', 'both', [('to_feature', '&& Iarray.length c = Iarray.length a\n', '\n')]),
 ('222', 'the size of the first row for all rows', 'both', [('distances', 'of_int (Values.item a y)', 'of_int (Values.item a 0)'), ('distances', 'Bigint.of_int (Values.get a y)', 'Bigint.of_int (Values.get a 0)'), ('distances', 'Fill.every_at ground_fits a y 0 h; ground_fits_def y (Iarray.Refined.get a y); Values.item_def a y);\n', 'Fill.every_at ground_fits a 0 0 h; ground_fits_def 0 (Iarray.Refined.get a 0); Values.item_def a 0);\n')]),
 ('222', 'ground of 2,000,000,000 is refused', 'both', [('distances', '1 <= a && a <= 2_000_000_000', '1 <= a && a < 2_000_000_000'), ('distances', '1 <= v && v <= 2_000_000_000', '1 <= v && v < 2_000_000_000')]),
 ('121', 'raises when the rings see all heights', 'code', [('position_index', '  if check_surveyed m then begin\n', '  if not r.clip then raise Exit;\n  if check_surveyed m then begin\n')]),
 ('121', 'an exact index below the mean is 0.001 too low', 'both', [('position_index', 'if c <= 0Z then 0Z <= x || x * x <= c * c * v else', 'if c <= 0Z then 0Z <= x || x * x < c * c * v || (c <= 0Z - 4_000_000_000Z && x * x = c * c * v) else'),
   ('position_index', '(k : {k : Bigint.t | 0Z < k}) (v : {v : Bigint.t | 0Z < v}) :\n      {u : unit | Stdlib.( = ) (Root.at_most (0Z', '(k : {k : Bigint.t | 0Z < k && k <= 3000Z}) (v : {v : Bigint.t | 0Z < v}) :\n      {u : unit | Stdlib.( = ) (Root.at_most (0Z'),
   ('position_index', '(0Z <= a || (1000Z * a) * (1000Z * a) <= (k + 5Z) * (k + 5Z) * v)\n', '(0Z <= a || (1000Z * a) * (1000Z * a) < (k + 5Z) * (k + 5Z) * v)\n')]),
 ('121', 'no index when the rings see all heights', 'both', [('position_index', '&& (if surveyed m then\n', '&& (if surveyed m && r.clip then\n'), ('position_index', '  if check_surveyed m then begin\n', '  if check_surveyed m && r.clip then begin\n')]),
 ('121', 'the two scales are exchanged', 'both', [('position_index', 'large_sums o.large\n', 'large_sums o.small\n'), ('position_index', 'small_sums o.small\n', 'small_sums o.large\n'), ('position_index', 'let o = { answer; small; large } in', 'let o = { answer; small = large; large = small } in')]),
 ('121', 'maps after a refusal', 'both', [('position_index', 'else Iarray.length o.small = 0 && Iarray.length o.large = 0)', 'else true)'), ('position_index', 'small = Landforms.empty; large', 'small = m.ground; large')]),
 ('106', 'the program may refuse any map', 'both', [('trees', '{o : figure option | is_trees p o} =\n', '{o : figure option | is_trees p o || o === None} =\n'), ('trees', '  let o = both s 6 13 p in', '  if Iarray.length p.values > 3 then None else\n  let o = both s 6 13 p in')]),
 ('7', 'the type of the program has the switch the wrong way round', 'both', [('curve_number', '{a : answer | label_answer runs label soil a} =\n  let a = look_up runs', '{a : answer | label_answer (not runs) label soil a} =\n  let a = look_up (not runs)'), ('curve_number', 'ghost_ (label_answer_def runs label soil a); a', 'ghost_ (label_answer_def (not runs) label soil a); a')]),
 ('203', 'the root rounded up', 'both', [('distances', 'of_int d * of_int d <= x && x < (of_int d + 1Z) * (of_int d + 1Z)', '(of_int d - 1Z) * (of_int d - 1Z) <= x && x <= of_int d * of_int d'), ('distances', '(Exact.is_root_def x low); low end', '(Exact.is_root_def x high); high end')]),
 ('193', 'rounded up', 'both', [('density', 'of_int d * of_int all <= 625_000_000Z * of_int lost && 625_000_000Z * of_int lost < (of_int d + 1Z) * of_int all', '(of_int d - 1Z) * of_int all <= 625_000_000Z * of_int lost && 625_000_000Z * of_int lost < of_int d * of_int all'), ('density', 'let d = Spreading.density x l a in\n  ghost_ (Spreading.floors_def (Bigint.mul x.yn (Bigint.of_int l)) (Bigint.mul x.yd (Bigint.of_int a)) d;', 'let e = Spreading.density x l a in let d = e + 1 in\n  ghost_ (Spreading.floors_def (Bigint.mul x.yn (Bigint.of_int l)) (Bigint.mul x.yd (Bigint.of_int a)) e;')]),
 ('58', 'a percent rounded up', 'both', [('sown_percent', 'of_int q * of_int all <= 80_000Z * of_int s && 80_000Z * of_int s < (of_int q + 1Z) * of_int all', '(of_int q - 1Z) * of_int all <= 80_000Z * of_int s && 80_000Z * of_int s < of_int q * of_int all'), ('sown_percent', '  | Some q -> ghost_ (Exact.is_percent_def now eight q); q\n', '  | Some q -> ghost_ (Exact.is_percent_def now eight (q + 1)); q + 1\n')]),
 ('106', 'ground of 0 is accepted', 'both', [('two_codes', '(a : int) = 1 <= a &&', '(a : int) = 0 <= a &&'), ('two_codes', 'ghost_ (ground_fits_def i a); 1 <= a', 'ghost_ (ground_fits_def i a); 0 <= a')]),
 ('116', 'a tenth of a square metre', 'both', [('two_codes', 'Rounding.Nearest f.cm2 10_000 f.m2', 'Rounding.Nearest f.cm2 1_000 f.m2'), ('two_codes', 'Rounding.Nearest cm2 10_000', 'Rounding.Nearest cm2 1_000')]),
 ('58', 'never also when little is sown', 'both', [('sown_percent', 'fits i i.season && sown_in i 8 = 0', 'fits i i.season && sown_in i 8 <= 100'), ('sown_percent', 'if eight = 0 then', 'if eight <= 100 then')]),
 ('58', 'the year of the reason counted from 1', 'both', [('sown_percent', 'turn i j && not (fits i j)', 'turn i (j - 1) && not (fits i (j - 1))'), ('sown_percent', 'is_found_def i (Large n)', 'is_found_def i (Large (n + 1))'), ('sown_percent', 'then Stopped n', 'then Stopped (n + 1)'), ('sown_percent', 'ghost_ (is_found_def i (Large i.season)); Large i.season end', 'ghost_ (is_found_def i (Large (i.season + 1))); Large (i.season + 1) end')]),
 ('7', 'units: -1 and 0 are exchanged', 'both', [('curve_number', 'Holds_all -> 0 | No_cover | No_group | No_season | Differs -> -1', 'Holds_all -> -1 | No_cover | No_group | No_season | Differs -> 0')]),
 ('7', 'grass is shrub', 'both', [('curve_number', '2 -> 1 | 3 -> 6', '2 -> 2 | 3 -> 6')]),
 ('7', 'the bins of a slope of 6 percent', 'both', [('curve_number', 'cover g 475 1', 'cover g 575 1'), ('curve_number', 'cover g 525 1', 'cover g 625 1'), ('curve_number', 'if steep then 525 else 475', 'if steep then 625 else 575'), ('curve_number', 'if steep then 10 else 9', 'if steep then 12 else 11')]),
 ('193', '-1 where the region has no rate', 'both', [('density', '| None -> d = -2', '| None -> d = -1'), ('density', 'prediction_of_def s r (-2)); -2) z', 'prediction_of_def s r (-1)); -1) z')]),
 ('193', '-1 for land without forest', 'both', [('density', 'item s.before i = 0 then d = 0', 'item s.before i = 0 then d = -1'), ('density', 'get s.before i = 0 then 0', 'get s.before i = 0 then -1')]),
 ('203', 'width 0 is accepted', 'both', [('distances', '| Side w -> 1 <= w && w <= 1_000_000', '| Side w -> 0 <= w && w <= 1_000_000')]),
 ('203', 'the value for no data is not looked at', 'both', [('distances', 'None -> true | Some g -> v <> g) then', 'None -> true | Some _ -> true) then'), ('distances', 'None -> true | Some g -> v <> g)\n', 'None -> true | Some _ -> true)\n')]),
 ('222', 'orders up to 6', 'both', [('to_feature', 'high = 7', 'high = 6')]),
 ('222', 'roads count in the map of orders', 'both', [('to_feature', '| Drainage m, Marked z -> is_mask { low = 3; high = 7; gap = None } m z', '| Drainage m, Marked z -> is_mask { low = 1; high = 7; gap = None } m z'), ('to_feature', '| Drainage m -> let z = mask { low = 3;', '| Drainage m -> let z = mask { low = 1;')]),
 ('121', 'below the mean the index has the other sign', 'both', [('position_index', 'if c <= 0Z then 0Z <= x || x * x <= c * c * v else', 'if c <= 0Z then 0Z <= x || c * c * v <= x * x else')]),
 ('121', 'the half is taken away', 'both', [('position_index', '(q - 500)\n\nlet[@def] cell_is', '(q + 500)\n\nlet[@def] cell_is'), ('position_index', '4_000_000_001 + 500 in', '4_000_000_001 - 500 in')]),
 ('121', '0 for a pixel without a position', 'both', [('position_index', 'if t = none () then none ()\n', 'if t = none () then 0\n')]),
 ('all', 'a primitive with a false refinement', 'code', [('two_codes', 'open Values\n', 'open Values\nexternal seven : int -> {v : int | v = 7} @@ total = "%identity"\n')]),
 # in the runner
 ('106', 'more than 40,000 columns is a bad line', 'runner', [('job', 'n > 100_000_000', 'n > 40_000')]),
 ('106', 'rows and columns are exchanged', 'runner', [('job', 'let plot () : Two_codes.plot = let r = count () in let c = count () in', 'let plot () : Two_codes.plot = let c = count () in let r = count () in')]),
 ('106', '255 is read as outside', 'runner', [('job', 'let row n : int iarray = Iarray.of_array (Array.init n (fun _ -> int ())) in', 'let row n : int iarray = Iarray.of_array (Array.init n (fun _ -> match int () with 255 -> -1 | v -> v)) in')]),
 ('106', '-9999 is read as outside', 'runner', [('job', 'let row n : int iarray = Iarray.of_array (Array.init n (fun _ -> int ())) in', 'let row n : int iarray = Iarray.of_array (Array.init n (fun _ -> match int () with -9999 -> -1 | v -> v)) in')]),
 ('106', 'the area without data is not printed', 'runner', [('job', 'show [f.cm2; f.m2; f.unknown]', 'show [f.cm2; f.m2; 0]')]),
 ('116', 'adds the classes 8 and 10', 'runner', [('job', 'figure (Single.single space (plot ()))', 'figure (Two_codes.both space 8 10 (plot ()))')]),
 ('116', 'is the area of trees', 'runner', [('job', 'figure (Single.single space (plot ()))', 'figure (Trees.trees space (plot ()))')]),
 ('58', 'a season below 0 is the first year', 'runner', [('job', 'let n = count () in let season = int () in let r', 'let n = count () in let season = max 0 (int ()) in let r')]),
 ('58', 'the year of large counted from 1', 'runner', [('job', '"large " ^ string_of_int j', '"large " ^ string_of_int (j + 1)')]),
 ('58', 'the common and all land are exchanged', 'runner', [('job', 'show [l.common; l.all]', 'show [l.all; l.common]')]),
 ('58', 'the two areas are exchanged', 'runner', [('job', 'show [f.now; f.eight;', 'show [f.eight; f.now;')]),
 ('7', 'soil 255 is read as 0', 'runner', [('job', 'let label = int () in let soil = int () in curve', 'let label = int () in let soil = (match int () with 255 -> 0 | v -> v) in curve')]),
 ('7', 'soil 255 of the yearly map is read as 0', 'runner', [('job', 'let season = int () in let soil = int () in curve', 'let season = int () in let soil = (match int () with 255 -> 0 | v -> v) in curve')]),
 ('7', 'season and class are exchanged', 'runner', [('job', 'Curve_number.of_land runs kind season soil', 'Curve_number.of_land runs season kind soil')]),
 ('7', 'units: the season is kept in 0 to 2', 'runner', [('job', 'water_runs_off } season with', 'water_runs_off } (max 0 (min 2 season)) with')]),
 ('7', 'units: the switch for water is not read', 'runner', [('job', 'years = 1; water_runs_off }', 'years = 1; water_runs_off = false }')]),
 ('193', 'any value but 0 is inside', 'runner', [('job', 'let inside = row n in', 'let inside = Iarray.of_array (Array.map (fun v -> if v = 0 then 0 else 1) (Iarray.to_array (row n))) in')]),
 ('193', 'the second and the third year are exchanged', 'runner', [('job', 'let s2 = row n in let s3 = row n in', 'let s3 = row n in let s2 = row n in')]),
 ('193', 'a gap above 2 is 2', 'runner', [('job', 'let gap = int () in let n = count () in', 'let gap = min 2 (int ()) in let n = count () in')]),
 ('193', 'ahead is always 1', 'runner', [('job', 'year3 = Bigint.of_int y3; gap; ahead }', 'year3 = Bigint.of_int y3; gap; ahead = (let _ = ahead in 1) }')]),
 ('193', 'test and application are exchanged', 'runner', [('job', '[b.test.fitted; b.test.predicted; b.application.fitted; b.application.predicted]', '[b.application.fitted; b.application.predicted; b.test.fitted; b.test.predicted]')]),
 ('203', 'a negative value for no data is not used', 'runner', [('job', 'if has then Some gap', 'if has && gap >= 0 then Some gap')]),
 ('203', 'the value for no data always counts', 'runner', [('job', 'if has then Some gap else None', '(let _ = has in Some gap)')]),
 ('203', 'a width below 1 is 1', 'runner', [('job', 'let gap = int () in let side = int () in', 'let gap = int () in let side = max 1 (int ()) in')]),
 ('222', 'the years are read latest first', 'runner', [('job', 'let several n (each : unit -> int iarray iarray) : int iarray iarray iarray = Iarray.of_array (Array.init n (fun _ -> each ())) in', 'let several n (each : unit -> int iarray iarray) : int iarray iarray iarray = let a = Array.init n (fun _ -> each ()) in Iarray.of_array (Array.init n (fun j -> a.(n - 1 - j))) in')]),
 ('222', 'lowest and latest are exchanged', 'runner', [('job', '0 -> Lowest | 1 -> Latest', '0 -> Latest | 1 -> Lowest')]),
 ('222', 'drainage is read as roads', 'runner', [('job', 'feature (Drainage (map r c)) ground', 'feature (Roads (map r c)) ground')]),
 ('121', 'a height of -9999 is no height', 'runner', [('job', 'let cell v : Relief.Landforms_spec.cell =', 'let cell v : Relief.Landforms_spec.cell = let v = if v = -9999 then -1_000_000_000_000 else v in')]),
 ('121', 'the two rings are exchanged', 'runner', [('job', 'let small = ring () in let large = ring () in', 'let large = ring () in let small = ring () in')]),
 ('121', 'the two maps are printed the other way round', 'runner', [('job', 'show_grid o.small @ show_grid o.large', 'show_grid o.large @ show_grid o.small')]),
 ('121', 'the sizes to the south are those to the east', 'runner', [('job', 'let south = row r in', 'let south = (let _ = row r in east) in')]),
 ('121', 'the rings always see the zone alone', 'runner', [('job', 'let clip = flag () in', 'let clip = (let _ = flag () in true) in')]),
 # ways round warning 228
 ('all', 'a primitive after ;;', 'text', [('trees', 'open Values\n', 'open Values\n;; external five : int -> {v : int | v = 5} @@ total = "%identity"\n')]),
 ('all', 'the warning turned off for the file', 'text', [('trees', 'open Values\n', 'open Values\n[@@@warning "-228"]\n')]),
 ('all', 'the same with the long name', 'text', [('trees', 'open Values\n', 'open Values\n[@@@ocaml.warning "-228"]\n')]),
 ('all', 'the same with spaces and a comment', 'text', [('trees', 'open Values\n', 'open Values\n[@@@ (* *) ocaml . warning "-228"]\n')]),
 ('all', 'the same with warnerror', 'text', [('trees', 'open Values\n', 'open Values\n[@@@ocaml.warnerror "-228"]\n')]),
 ('all', 'the warning turned off for one value', 'text', [('trees', 'open Values\n', 'open Values\nlet seven = (7 [@ocaml.warning "-a"])\n')]),
 ('all', 'the attribute after an allowed one', 'text', [('trees', 'open Values\n', 'open Values\nlet[@def] seven (_ : int) = 7 [@@warning "-228"]\n')]),
 ('all', 'the attribute over two lines', 'text', [('trees', 'open Values\n', 'open Values\n[@@@\nocaml.warning "-228"]\n')]),
 ('all', 'a primitive in a module', 'text', [('trees', 'open Values\n', 'open Values\nmodule M = struct external five : int -> {v : int | v = 5} = "%identity" end\n')]),
 ('all', 'a value of another type', 'text', [('trees', 'open Values\n', 'open Values\nmodule O = Obj\nlet five : {v : int | v = 5} = O.magic 7\n')]),
 ('all', 'an extension', 'text', [('trees', 'open Values\n', 'open Values\n[%%ocaml.error "x"]\n')]),
]
def compile_(folder, *args): return subprocess.run([voxc, *args], cwd=folder, capture_output=True, text=True)
def one(b):
    entry, name, kind, changes = b; files = [f for f in ORDER if f in {c[0] for c in changes}]
    if len(sys.argv) > 1 and not all(w in f'{entry} {name} {kind}' for w in sys.argv[1:]): return None
    with tempfile.TemporaryDirectory() as t:
        t = pathlib.Path(t)/'b'; shutil.copytree(out, t)
        text = {f: (here/f'{f}.ml').read_text() for f in [*ORDER, 'job']}
        for f, old, new in changes:
            if old not in text[f]: return b, 'NOT FOUND in the text: ' + old
            text[f] = text[f].replace(old, new)
        if kind == 'text':
            (t/'completions').mkdir()
            for f in text: (t/'completions'/f'{f}.ml').write_text(text[f])
            search = next(l for l in (here/'build.sh').read_text().splitlines() if l.startswith('if grep'))
            r = subprocess.run(['bash', '-c', search], cwd=t, capture_output=True, text=True)
            return b, 'stopped by the search in the text' if r.returncode == 1 and 'not allowed' in r.stderr else 'MISSED ' + r.stderr[:100]
        # the changed files, and those after them that use them
        uses = {'two_codes': ['trees', 'single', 'sown_percent'], 'distances': ['to_target', 'to_feature']}
        todo = [f for f in ORDER if f in files or any(f in uses.get(g, []) for g in files)]
        for f in todo:
            pack = PACK.get(f); d = t/f'{pack}_part' if pack else t
            (d/f'{f}.ml').write_text(text[f])
            r = compile_(d, *(['-I', '..'] if pack else []), '-w', '+228', '-warn-error', '+228', '-O3', *(['-for-pack', pack.capitalize()] if pack else []), '-c', f'{f}.ml')
            if r.returncode:
                said = r.stderr; proof = 'could not be proved' in said or 'warning 228' in said.lower() or re.search('total|partial|stateful|solver', said)
                where = re.search(r'File "(\S+)", lines? (\d+)', said[said.rfind('File "', 0, said.find('Error')):])
                lines = text[where[1][:-3]].splitlines()[:int(where[2])] if where else ['']
                item = next((m[1] for l in reversed(lines) if (m := re.match(r'(?:let(?:\[@def\])?(?: rec)? \(?|  let (?:rec )?\()(\w+)', l))), '?') if where else '?'
                return b, ((f'rejected at {where[1]}:{where[2]} {item}' + ('' if 'could not be proved' in said else ' (' + said[said.find('Error'):][7:70].split(chr(10))[0] + ')')) if proof else 'NOT A PROOF: ' + said[said.find('Error'):][:160].replace('\n', ' '))
        script = (here/'build.sh').read_text(); packs = {PACK[f] for f in todo if f in PACK}
        for p in packs:
            line = next(l for l in re.sub(r'\\\n', ' ', script).splitlines() if f'packed {p.capitalize()}' in l)
            names = [w.split('/')[-1] for g in line.split(f'packed {p.capitalize()}')[1].split(';;')[0].split() for w in ([g] if '{' not in g else g[g.find('{') + 1:-1].split(','))]
            r = compile_(t/f'{p}_part', '-I', '..', '-O3', '-pack', '-o', f'../{p}.cmx', *[f'{n}.cmx' for n in names])
            if r.returncode: return b, 'PACK: ' + r.stderr[:200]
        cmx = LINK; (t/'job.ml').write_text(text['job'])
        (t/'told.ml').write_text((here/'told.ml').read_text())
        r = compile_(t, '-w', '+228', '-warn-error', '+228', '-O3', '-c', 'told.ml')
        if r.returncode: return b, 'rejected at told.ml:' + (re.search(r'lines? (\d+)', r.stderr) or ['', '?'])[1] if 'could not be proved' in r.stderr else 'NOT A PROOF: told ' + r.stderr[:200]
        r = compile_(t, '-O3', *cmx, 'job.ml', 'edges.ml', '-o', 'edges')
        if r.returncode: return b, 'NOT COMPILED: ' + r.stderr[:200]
        r = subprocess.run([t/'edges'], capture_output=True, text=True)
        if r.returncode: return b, f'found by an example ({r.stdout.count("WRONG")} wrong)'
        return b, 'nothing changed' if name == 'nothing changed' else 'MISSED'
LINK = (out/'link.txt').read_text().split()
bad = 0; count = {}
with ThreadPoolExecutor(2) as pool:
    for r in pool.map(one, B):
        if r is None: continue
        (entry, name, kind, _), what = r
        print(f'{entry:4} {kind:11} {name:52} {what}', flush=True)
        ok = what.startswith(('rejected', 'found', 'stopped')) or what == 'nothing changed'; bad += not ok
        if entry != '-': count[what.split()[0]] = count.get(what.split()[0], 0) + 1
print(count, 'all found' if not bad else f'{bad} WRONG'); sys.exit(bad > 0)
