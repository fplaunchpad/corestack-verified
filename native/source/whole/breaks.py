"""Deliberate mistakes, in the code alone, in the definition alone, and the same one in both. Vox has to reject
each. Those under FOUND and RUNNER are of code that no proof speaks of: there the program is built, and the edge
cases or the figures of Chintamani have to find it. Needs build.sh and test.py first. Usage: breaks.py [WORKERS] [WORD OF A NAME...]"""
import os, pathlib, re, shutil, subprocess, sys, tempfile, time; sys.dont_write_bytecode = True
from concurrent.futures import ThreadPoolExecutor
here = pathlib.Path(__file__).resolve().parent; native = here.parents[1]; built = native/'build/source_whole'
ORDER = [m for m in (here/'order.txt').read_text().split()]; ALL = (built/'names').read_text().split()
# source_facts.ml has no mistake of its own: it finds those in what the contract says.
L, K, P, S, W = 'source_layers', 'source_kernel', 'source_laws', 'source_spec', 'shared_whole'
CHANGES = {
 # the kinds of hole of a contract
 'refuses everything': [(K, '    match Outline_kernel.outline s.grid s.region with', '    if true then refused (Not Bins) else\n    match Outline_kernel.outline s.grid s.region with')],
 'refuses good names': [(K, 'if not (holds Names i) then', 'if holds Names i then')],
 'refuses with a window that is right': [(K, '    | Outline w ->', '    | Outline w when w.height = 7 -> refused (No_window (Outline w))\n    | Outline w ->')],
 'r1-18, r2-17: refuses with a row that has an area': [(K, 'No_area (w, w.row + k)', 'No_area (w, w.row)')],
 'figures although the names differ': [(K, 'if not (holds Names i) then Some Names else if', 'if')],
 'figures although the maps have other grids': [(K, 'else if not (holds Frames i) then Some Frames', '')],
 'figures although a map has too few bytes': [(K, 'else if not (holds Bytes i) then Some Bytes', '')],
 'figures although a year is left out': [(K, 'if not (holds Years i) then Some Years', 'if false then Some Years')],
 'figures although a number is rounded': [(K, 'if not (holds Numbers i) then Some Numbers', 'if false then Some Numbers')],
 'figures although the bins are out of order': [(K, 'else if not (holds Bins i) then Some Bins', '')],
 'figures without an area for a row': [(K, '       | Some k -> let f', '       | Some k when k > 0 -> let f'), (K, '       | None ->\n', '       | _ ->\n')],
 'compares the names one way only, in both': [(S, '1 <= Outline_map.size a && Outline_map.size a = Outline_map.size b &&', 'Outline_map.size a <= Outline_map.size b &&'), (K, 'if not (holds Names i) then Some Names else if', 'if')],
 'the caller can switch the figures off': [(S, 'Some d, None -> dry_right i cm2 d', 'Some d, None -> Iarray.length i.climate.et = 0 || dry_right i cm2 d')],
 'the contract says nothing of the runoff': [(S, '&& holds_days w.runoff s cm2 wet rain 0 (14 * f) ', '')],
 'the contract says nothing of the grids': [(S, 'holds Years i && holds Frames i', 'holds Years i')],
 'the contract says nothing of the areas of the rows': [(S, ' && all_areas i.ground f.extent.row f.extent.height', '')],
 'a proof about days that is given only for no day': [(P, '    {u : unit | holds_days q h.scene cm2 h.pixels.water_runs_off rain k n} =', '    {u : unit | holds_days q h.scene cm2 h.pixels.water_runs_off rain k 40_000} =')],
 # code alone
 'soil and slope exchanged': [(K, 'layer Soil s s.soil w', 'layer Soil s s.slope w')],
 'gradient in the place of soil': [(K, '{ maps; ground; soil; gradient; water_runs_off }', '{ maps; ground; soil = gradient; gradient = soil; water_runs_off }')],
 'on and off exchanged': [(K, 'let f = {\n      extent;', 'let waters = (match waters with Both (a, b) -> Both (b, a) | l -> l) in let f = {\n      extent;')],
 'one map for every year': [(L, 'let z = Outline_map.map s.grid s.region t.raster w in', 'let z = Outline_map.map s.grid s.region (match s.covers with [] -> t | t :: _ -> t).raster w in')],
 'maps in the other order': [(L, 'Outline_map.copy (map_list s w s.covers) n', 'Outline_map.copy (List.rev (map_list s w s.covers)) n')],
 'areas of the row below': [(K, '= area_of g (w.row + k) in', '= area_of g (w.row + k + 1) in')],
 'areas that do not begin at the window': [(K, '= area_of g (w.row + k) in', '= area_of g k in')],
 'cells of a window one row off': [(L, 'value l s.grid w row_of col_of source target i c in', 'value l s.grid w row_of col_of source target 0 c in')],
 'an array that is not checked': [(L, 'if check_layer q s a w.row w.height w.col w.width value w.height then a else wrong ()', 'a')],
 'the edge between two cells to the west': [(L, 'Regrid.take First', 'Regrid.take Last')],
 'source lists with the other edge': [(L, 'Regrid.sure_sources First source.rows', 'Regrid.sure_sources Last source.rows')],
 'north for south in the rows': [(L, 'of_int row * (2Z * h) - g.north', 'of_int row * (2Z * h) + g.north')],
 'a whole pixel for a half': [(L, 'origin = of_int col * (2Z * h) + g.west; step = 2Z * h', 'origin = of_int col * h + g.west; step = h')],
 'a slope without a bin': [(L, 'match q with Soil -> v | Gradient -> bin s.bins v in', 'v in')],
 'days beyond the maps': [(K, ' || 14 * f + 5 > Join_kernel.first_of (m - 1) 3\n', '\n')],
 'the wrong extent': [(K, '  { row = w.row; col = w.col; height = w.height; width = w.width }\n', '  { row = w.row; col = w.col; height = w.height - 1; width = w.width }\n')],
 # the definition alone
 'pixels by the corner and not the centre': [(W, '(Bigint.mul 2Z (Outline_spec.centre_x g c))', '(Bigint.mul 2Z (Bigint.sub (Outline_spec.centre_x g c) g.half_width))')],
 'values of the next column': [(S, 'Outline_map.value_at t.raster r c)', 'Outline_map.value_at t.raster r (c + 1))')],
 'every value counted, also outside': [(S, 'Zone.meaning (Outline_spec.belongs s.grid s.region r c) (', 'Zone.meaning true (')],
 'a sum that misses the last column': [(S, 'let at = share m s j in Shared_sums.sum times at cm2', 'let at = share m s j in Shared_sums.over times at cm2 (-1_000_000_000_000) 2_000_000_000_000 (-1_000_000_000_000) 1_000_000_000_010')],
 'the gap is not in the zone': [(S, 'y.zone = total Land_spec.Land s cm2 j + class_ s cm2 j 0', 'y.zone = total Land_spec.Land s cm2 j')],
 'the common land without the year of the season': [(S, 'data_before s 8 r c && Pixel_spec.has_data (code s j r c)', 'data_before s 8 r c')],
 'the common land of the year of the season alone': [(S, 'data_before s 8 r c && Pixel_spec.has_data (code s j r c)', 'Pixel_spec.has_data (code s j r c)')],
 'the common land of the first seven years': [(S, 'data_before s 8 r c && Pixel_spec.has_data (code s j r c)', 'data_before s 7 r c && Pixel_spec.has_data (code s j r c)')],
 'the data of the pixel beside it': [(S, 'data_before s 8 r c && Pixel_spec.has_data (code s j r c)', 'data_before s 8 r c && Pixel_spec.has_data (code s j r (c + 1))')],
 'a common land that misses the last column': [(S, 'let at = part_share q s j in Shared_sums.sum times at cm2', 'let at = part_share q s j in Shared_sums.over times at cm2 (-1_000_000_000_000) 2_000_000_000_000 (-1_000_000_000_000) 1_000_000_000_010')],
 'the areas sown on all land': [(S, 'is_common s j r c && (match q with Common -> true | Sown k -> Pixel_spec.is_kharif (code s k r c))', 'match q with Common -> is_common s j r c | Sown k -> Pixel_spec.is_kharif (code s k r c)')],
 'the crops of the year of the season in all eight': [(S, 'Sown k -> Pixel_spec.is_kharif (code s k r c)', 'Sown _ -> Pixel_spec.is_kharif (code s j r c)')],
 'the usual area of 7 years': [(S, '<= 0 then -1 else sown_years s cm2 j 8', '<= 0 then -1 else sown_years s cm2 j 7')],
 'the usual area of the common land of 2017': [(S, '<= 0 then -1 else sown_years s cm2 j 8', '<= 0 then -1 else sown_years s cm2 0 8')],
 'the area sown not taken 8 times': [(S, 'then -1 else 8 * part_area s cm2 j (Sown j)', 'then -1 else part_area s cm2 j (Sown j)')],
 'an area sown of 0 without common land': [(S, '<= 0 then -1 else 8 *', '<= 0 then 0 else 8 *')],
 'the common land given as all land': [(S, 'a.common = part_area s cm2 j Common', 'a.common = zone_of s cm2 j')],
 'the contract does not say how much was compared': [(S, '\n  && are_compared d.compared s cm2 0 m', '')],
 'no list of what was compared': [(K, 'compared = d.compared }', 'compared = [] }')],
 'the year in place of the season': [(S, 'day_in s cm2 wet rain j (Join_spec.season_of d j) d', 'day_in s cm2 wet rain j j d')],
 'runoff a day late': [(S, 'day s cm2 wet rain (k + 5) && holds_days', 'day s cm2 wet rain (k + 6) && holds_days')],
 'the share of all land and not of land with data': [(S, '      (total Land_spec.Land s cm2 j)\n', '      (total Land_spec.Land s cm2 j + class_ s cm2 j 0)\n')],
 'the list of gaps begins a year late': [(S, 'a = class_ s cm2 j 0 && are_gaps', 'a = class_ s cm2 (j + 1) 0 && are_gaps')],
 # the same mistake in the definition and in the code, which uses it: a law about it fails
 'a number is rounded, in both': [(W, '    && 0Z < below x && units x * below x = above x * degree ()', '    && 0Z < below x')],
 'one unit too many, in both': [(W, 'above x * degree () / below x else 0Z', 'above x * degree () / below x + 1Z else 0Z')],
 'the nearest cell line and not the cell, in both': [(W, '(Bigint.div (Bigint.sub twice (Bigint.mul 2Z a.origin)) (Bigint.mul 2Z a.step))', '(Bigint.div (Bigint.add (Bigint.sub twice (Bigint.mul 2Z a.origin)) a.step) (Bigint.mul 2Z a.step))')],
 'the bin after, in both': [(S, 'Join_spec.cell b.starts (k + 1) <= slope then', 'Join_spec.cell b.starts (k + 1) - 1 <= slope then')],
 'a sheet that begins a row late, in both': [(W, '{ origin = Bigint.add origin (Bigint.mul (Bigint.of_int first) step); step; size }', '{ origin = Bigint.add origin (Bigint.mul (Bigint.add (Bigint.of_int first) 1Z) step); step; size }')],
 'counts from the south, in both': [(W, 'strip (Bigint.neg (units s.frame.top))', 'strip (units s.frame.top)')],
}
# Changes with the numbers that two reviewers gave them, and some beside them.
REVIEWS = {
 # code alone
 'r1-1, r2-1: the extent has a column too many': [(K, 'let extent = extent_of w in', 'let extent = { (extent_of w) with width = (if w.width < 40_000 && w.col + w.width < 999_999_999_999 && Outline_answer.all_framed s.grid w.row w.col w.height (w.width + 1) (Outline_answer.corners s.region) then w.width + 1 else w.width) } in')],
 'r1-2: never any crops': [(K, '  if not (Season_join.weather_is_good x m) then begin', '  if true then begin')],
 'r2-3: figures without any figure': [(K, 'dry = (match dry with Given d -> Some d | Missing _ -> None)', 'dry = None')],
 'figures without any figure and without a reason': [(K, 'dry = (match dry with Given d -> Some d | Missing _ -> None);\n      no_dry = (match dry with Given _ -> None | Missing l -> Some l)', 'dry = None; no_dry = None')],
 'r1-3: no runoff for a day of more than 100 mm': [(K, 'if not (Join_kernel.all_within rain (-1) 2_000_000 0)', 'if not (Join_kernel.all_within rain (-1) 100_000 0)')],
 'r2-6: no water when a day of rain is missing': [(K, 'if not (Join_kernel.all_within rain (-1) 2_000_000 0)', 'if not (Join_kernel.all_within rain 0 2_000_000 0)')],
 'never gives water': [(K, '  | None ->\n    match water i cm2 true on with', '  | None ->\n    if true then Lack Days else match water i cm2 true on with')],
 'only one form of the runoff': [(K, 'off = (match waters with Both (_, b) -> Some b | Lack _ -> None)', 'off = None')],
 'r2-26: too many kinds of land, when there are 1,000': [(K, 'if longer l 1_000_000 && are_kinds on l', 'if longer l 1_000 && are_kinds on l')],
 'too many kinds of land, not looked at': [(K, 'if longer l 1_000_000 && are_kinds on l', 'if longer l 1_000_000')],
 'r1-4, r2-2: a drought that is not marked as worked out': [(S, '  d.ok && is_season', '  is_season')],
 'r1-5, r1-41, r2-71: soil and slope are not looked at': [(K, 'match unknown h h.window.height with', 'match (None : no_water option) with')],
 'r1-6: more than 200 km2': [(K, 'match large_land cm2 h areas m with', 'match (None : int option) with')],
 'more than 200 km2 in the first year alone': [(K, 'large_land cm2 h areas (n - 1)\n', '(if n = 1 then None else large_land cm2 h areas (n - 1))\n'), (K, 'if 2_000_000_000_000 < up', 'if n > 1 && 2_000_000_000_000 < up')],
 'r1-7: 2,801 fortnights': [(K, 'if f > 2_800 ||', 'if f > 2_801 ||')],
 'r1-8, r1-43, r2-72: 2.5 m of rain': [(K, 'if not (Join_kernel.all_within rain (-1) 2_000_000 0)', 'if not (Join_kernel.all_within rain (-1) 2_500_000 0)')],
 'the last pixel of a row may have no soil': [(K, 'let rec (unknown_in @ total)', 'let rec (unknown_in @ total)'), (K, 'unknown_in h (n - 1) h.window.width', 'unknown_in h (n - 1) (if h.window.width = 0 then 0 else h.window.width - 1)')],
 'the reason names the pixel beside': [(K, 'let l = No_soil (r, k) in', 'let l = No_soil (r, k + 1) in')],
 'the contract does not ask for soil': [(S, '  known_lines s e.row e.height e.col e.width && land_fits s cm2 m', '  land_fits s cm2 m')],
 'the contract asks for soil in the first row alone': [(S, '  known_lines s e.row e.height e.col e.width &&', '  known_lines s e.row (if e.height < 1 then e.height else 1) e.col e.width &&')],
 'the contract asks for at most 200 km2 in the first year alone': [(S, ' && land_fits s cm2 m &&', ' && land_fits s cm2 (if m < 1 then m else 1) &&')],
 'the contract asks nothing of the rain': [(S, 'land_fits s cm2 m && good_rain i.climate.rain', 'land_fits s cm2 m')],
 'the contract asks no reason': [(S, '| None, Some l -> lacks_dry i cm2 l |', '| None, Some _ -> true |')],
 'the contract asks no reason for no water': [(S, '| None, None, Some l -> lacks_water i cm2 l', '| None, None, Some _ -> true')],
 'the contract allows a larger extent': [(S, '\n  && Outline_answer.smallest s.grid s.region { row = e.row; col = e.col; height = e.height; width = e.width; rows = [] }', '')],
 'the same land twice counts as two kinds': [(S, "Land_tree.before (land_of s p) (land_of s q)) && kinds", "true) && kinds")],
 'r1-13, r2-9: the gradient from the map of soil': [(K, 'layer Gradient s s.slope w', 'layer Gradient s s.soil w')],
 'r1-14: the first row is not looked at for an area': [(K, '(match without g w.row w.height with', '(match without g (w.row + 1) (if w.height < 1 then 0 else w.height - 1) with')],
 'r1-17: the land without data is not reported': [(K, 'no_data = b.no_data;', 'no_data = [];')],
 'r2-15: land without data in the wrong order': [(K, 'no_data = b.no_data;', 'no_data = List.rev b.no_data;')],
 'r2-14: rain and runoff exchanged': [(K, 'daily_rain = b.rain; runoff = b.runoff;', 'daily_rain = b.runoff; runoff = b.rain;')],
 'r1-19: the last map is left out': [(K, 'maps s w (years_of s.covers) in', 'maps s w (years_of s.covers - 1) in')],
 'r1-20: soil from the row to the south': [(L, 'let t = Regrid.take First source target (-1) l.cells row_of col_of i c in', 'let t = Regrid.take First source target (-1) l.cells row_of col_of (if i + 1 < w.height then i + 1 else i) c in')],
 # definition and code together
 'r1-21: east for north in the corners': [(S, '{ x = units x; y = units y } :: ring_of rest', '{ x = units y; y = units x } :: ring_of rest')],
 'corners in the other order after the first': [(S, '{ x = units x; y = units y } :: ring_of rest', '{ x = units x; y = units y } :: (match ring_of rest with a :: b :: l -> b :: a :: l | l -> l)')],
 'r1-22, r2-34: leaves out holes': [(S, 'match l with [] -> [] | r :: rest -> ring_of r :: part_of rest', 'match l with [] -> [] | r :: _ -> [ring_of r]')],
 'leaves out parts': [(S, 'match l with [] -> [] | p :: rest -> part_of p :: region_of rest', 'match l with [] -> [] | p :: _ -> [part_of p]')],
 'r2-49: parts cut out of each other': [(S, 'let[@def] rec region_of (l : outline) : Outline_spec.region =\n  match l with [] -> [] | p :: rest -> part_of p :: region_of rest', 'let[@def] rec both_rings (a : Outline_spec.part) (b : Outline_spec.part) : Outline_spec.part =\n  match a with [] -> b | p :: rest -> p :: both_rings rest b\nlet[@def] rec one_part (l : outline) : Outline_spec.part = match l with [] -> [] | p :: rest -> both_rings (part_of p) (one_part rest)\nlet[@def] region_of (l : outline) : Outline_spec.region = [one_part l]')],
 'r1-23, r2-32: the corner of the maps for the centre of a pixel': [(W, '{ west = units f.left; north = units f.top;', '{ west = Bigint.sub (units f.left) (half (units f.wide)); north = Bigint.add (units f.top) (half (units f.high));')],
 'r2-33: width and height exchanged': [(W, 'half_width = half (units f.wide); half_height = half (units f.high) }', 'half_width = half (units f.high); half_height = half (units f.wide) }')],
 'r1-24: a whole width for a half': [(W, 'if 0Z < v / 2Z then v / 2Z else 1Z', 'if 0Z < v then v else 1Z'), (W, 'Bigint.mul 2Z (half (units f.wide))', 'Bigint.mul 1Z (half (units f.wide))'), (W, 'Bigint.mul 2Z (half (units f.high))', 'Bigint.mul 1Z (half (units f.high))')],
 'r1-25: 39 * 2^1 is read as 39': [(W, 'if 0Z <= of_int e then of_int m * Outline_exact.power 2Z e else of_int m', 'of_int m')],
 'r1-26, r2-39: the size of a pixel is not compared': [(S, 'Bigint.( = ) (units a.wide) (units b.wide) && Bigint.( = ) (units a.high) (units b.high)', 'true')],
 'the height of a pixel is not compared': [(S, ' && Bigint.( = ) (units a.high) (units b.high)', '')],
 'only the first two maps are compared with the grid': [(S, '  | t :: rest -> same_frame t.frame f && t.raster.across = across && t.raster.down = down && one_frame rest f across down', '  | t :: rest -> same_frame t.frame f && t.raster.across = across && t.raster.down = down && (match rest with [] -> true | u :: _ -> same_frame u.frame f)')],
 'takes maps of two sizes': [(S, 't.raster.across = across && t.raster.down = down && one_frame', 'one_frame')],
 'r1-27: the length and the first byte of the names': [(S, 'same_bytes a b (Outline_map.size a)', 'same_bytes a b 1')],
 'r2-38: the names without the last byte': [(S, 'same_bytes a b (Outline_map.size a)', 'same_bytes a b (Outline_map.size a - 1)')],
 'names in capitals differ from themselves': [(S, '  1 <= Outline_map.size a && Outline_map', '  1 <= Outline_map.size a && byte_of a 0 <> 65 && Outline_map')],
 'r1-28: the years after 2020 are not compared': [(S, 't.year = year && years_from', '(t.year = year || 2020 < year) && years_from')],
 'r2-40: the years are not compared': [(S, 't.year = year && years_from', 'years_from')],
 'years left out': [(S, 't.year = year && years_from', 'year <= t.year && years_from')],
 'refuses maps of 2030': [(S, 'year <= 2096 && t.year = year', 'year <= 2029 && t.year = year')],
 'r1-29, r2-37: the area of the row to the south': [(S, 'Join_spec.cell g.cm2 (r - g.first)', 'Join_spec.cell g.cm2 (r - g.first + 1)'), (L, 'Join_kernel.get g.cm2 (r - g.first)', 'Join_kernel.get g.cm2 (r - g.first + 1)')],
 'r1-30: the start of a bin for its gradient': [(S, 'then Join_spec.cell b.middles (bin_from b slope 0) else -1', 'then Join_spec.cell b.starts (bin_from b slope 0) else -1')],
 'r2-35: the gradient of the next bin': [(S, 'Join_spec.cell b.middles (bin_from b slope 0) else -1', 'Join_spec.cell b.middles (let k = bin_from b slope 0 in if k + 1 < Iarray.length b.middles then k + 1 else k) else -1')],
 'r1-31: a missing slope is flat ground': [(S, '(bin_from b slope 0) else -1', '(bin_from b slope 0) else 0')],
 'r2-36: no slope above 45 degrees': [(S, '0 <= slope && slope <= 9_000', '0 <= slope && slope <= 4_500')],
 'r2-31: soil and slope exchanged in the scene': [(S, 'soil = layer_of i.soil;\n    slope = layer_of i.slope;', 'soil = layer_of i.slope;\n    slope = layer_of i.soil;')],
 'r1-32: soil and slope exchanged in the pixel': [(S, 'soil = under s.soil s.grid r c; gradient =\n    gradient s.bins (under s.slope s.grid r c)', 'soil = under s.slope s.grid r c; gradient =\n    gradient s.bins (under s.soil s.grid r c)'), (P, 'Soil -> under s.soil s.grid r c | Gradient -> gradient s.bins (under s.slope s.grid r c)', 'Soil -> under s.slope s.grid r c | Gradient -> gradient s.bins (under s.soil s.grid r c)'),
   (L, 'Soil -> s.soil | Gradient -> s.slope', 'Soil -> s.slope | Gradient -> s.soil'), (K, 'layer Soil s s.soil w', 'layer Soil s s.slope w'), (K, 'layer Gradient s s.slope w', 'layer Gradient s s.soil w'),
   (K, 'v = under h.scene.soil h.scene.grid (h.window.row', 'v = under h.scene.slope h.scene.grid (h.window.row'), (K, '(under h.scene.slope h.scene.grid (h.window.row', '(under h.scene.soil h.scene.grid (h.window.row'),
   (S, 'Join_spec.group (under s.soil s.grid r c)', 'Join_spec.group (under s.slope s.grid r c)'), (S, 'Join_spec.slope (gradient s.bins (under s.slope s.grid r c))', 'Join_spec.slope (gradient s.bins (under s.soil s.grid r c))')],
 'r1-39: only the first two bins are compared': [(S, '&& rising a (i + 1) else true', 'else true')],
 'r2-41: two bins that begin alike': [(S, 'Join_spec.cell a (i - 1) < Join_spec.cell a i &&', 'Join_spec.cell a (i - 1) <= Join_spec.cell a i &&')],
 'r2-42: a bin without a gradient': [(S, ' && Join_spec.within b.middles 0 1_000_000_000 0', '')],
 'r2-44: rows of a sheet that are too short': [(S, 'sized s && Land_spec.has_shape s.cells (Iarray.length s.cells) s.across 0', 'sized s')],
 'r2-46: an area of 0': [(S, 'let[@def] is_area (a : int) = 1 <= a', 'let[@def] is_area (a : int) = 0 <= a')],
 'r2-54: an area of the row below is enough': [(S, 'is_area ((ground_at g) (row + (n - 1))) && all_areas', '(is_area ((ground_at g) (row + (n - 1))) || is_area ((ground_at g) (row + n))) && all_areas')],
 'r2-43: rain on water runs off in the form in which it stays': [(S, '&& holds_days w.runoff s cm2 wet rain 0 (14 * f)', '&& holds_days w.runoff s cm2 (not wet) rain 0 (14 * f)'), (K, 'h.pixels.water_runs_off = wet\n', 'h.pixels.water_runs_off = not wet\n'), (K, 'match water i cm2 true on with', 'match water i cm2 true off with'), (K, 'match water i cm2 false off with', 'match water i cm2 false on with')],
 'r2-51: rain on water runs off in both forms': [(S, '&& holds_days w.runoff s cm2 wet rain 0 (14 * f)', '&& holds_days w.runoff s cm2 true rain 0 (14 * f)'), (K, 'h.pixels.water_runs_off = wet\n', 'h.pixels.water_runs_off = true\n'), (K, 'match water i cm2 false off with', 'match water i cm2 false on with')],
 'r2-47: the balance takes rain for runoff': [(S, '(Join_spec.fortnights w.daily_rain w.runoff i.climate.et', '(Join_spec.fortnights w.runoff w.daily_rain i.climate.et'), (K, '    let w = { no_data = b.no_data; daily_rain = b.rain; runoff = b.runoff; periods = b.periods } in', '    let f = Iarray.length et in if f > 2_800 then None else\n    let n : Balance_spec.days = 14 * f in ghost_ (Join_spec.fortnights_def b.runoff b.rain et f);\n    let periods = Balance_kernel.run b.runoff b.rain et n 14 0 0 true 0 in\n    let w = { no_data = b.no_data; daily_rain = b.rain; runoff = b.runoff; periods } in'), (K, 'same_itself b.periods;', 'same_itself periods;')],
 'r2-56: the balance without the last fortnight': [(S, 'i.climate.et (Iarray.length i.climate.et))', 'i.climate.et (Iarray.length i.climate.et - 1))'), (K, '    let w = { no_data = b.no_data; daily_rain = b.rain; runoff = b.runoff; periods = b.periods } in', '    let f = Iarray.length et in if f < 1 || f > 2_800 then None else\n    let n : Balance_spec.days = 14 * (f - 1) in ghost_ (Join_spec.fortnights_def b.rain b.runoff et (f - 1));\n    let periods = Balance_kernel.run b.rain b.runoff et n 14 0 0 true 0 in\n    let w = { no_data = b.no_data; daily_rain = b.rain; runoff = b.runoff; periods } in'), (K, 'same_itself b.periods;', 'same_itself periods;')],
 'r2-53: vegetation and moisture exchanged': [(S, 'are_droughts d.drought x s cm2 0 m', 'are_droughts d.drought { x with vci = x.mai; mai = x.vci } s cm2 0 m'), (K, 'let d = Pixel_kernel.droughts maps ground x areas 0 in', 'let y : Season_spec.weather = { x with vci = x.mai; mai = x.vci } in\n    let d = Pixel_kernel.droughts maps ground y areas 0 in'), (K, 'droughts_same cm2 h x d.years 0 m;', 'droughts_same cm2 h y d.years 0 m;')],
}
# The same in the definition and the code of a finished stage. Its own contract is changed too, so only this folder can notice.
JS, JK, WJ, SS, SJ = 'join_spec', 'join_kernel', 'water_join', 'season_spec', 'season_join'
PK, PS, PL = 'pixel_kernel', 'pixel_spec', 'pixel_laws'
YEAR, EIGHT = '(if v = 8 || v = 10 || v = 11 then sown + p else sown) (eight', 'else if v = 8 || v = 10 || v = 11 then a + p else a'
# Class 9 for class 8 in the area sown, in the definition, the code and the laws.
NINE = [(PS, 'code = 8 || code = 10', 'code = 9 || code = 10'), (PK, YEAR, YEAR.replace('v = 8', 'v = 9')), (PK, EIGHT, EIGHT.replace('v = 8', 'v = 9')),
  *[(PL, a, a.replace(' 8 ', ' 9 ').replace(' 8;', ' 9;')) for a in ('= Zone.part row p 8 n + Zone.part row p 10 n', 'Zone.part_def row p 8 n;', '= Zone.area z ground 8 n + Zone.area z ground 10 n',
    'Zone.area_def z ground 8 n;', 'Zone.in_row_def z ground 8 r;', '= land_of maps ground k 8 + land_of maps ground k 10', 'land_of_def maps ground k 8;', 'class_of_hold areas maps ground k 14 8;')]]
SEVEN = [(PK, a, a.replace('8', '7')) for a in ('{a : int | a = row_years maps j r p c 8}', 't.#eight = row_years maps j r p n 8', 'one_pixel maps j r p (c + 1) 8;', '{a : int | a = rows_years maps ground j r 8}',
  't.#eight = rows_years maps ground j n 8', 'no_pixel maps j r p 8;', 'one_row maps ground j (r + 1) 8)', 't.#eight = sown_years maps ground j 8', 'no_row maps ground j 8;', 'all_rows maps ground j 8;')]
FINISHED = {
 'r1-33: classes 8 and 9 exchanged at every stage': [(S, 'y.kharif = class_ s cm2 j 8 && y.other = class_ s cm2 j 9', 'y.kharif = class_ s cm2 j 9 && y.other = class_ s cm2 j 8'), (SS, 'y.kharif = class_area areas j 8 && y.other = class_area areas j 9', 'y.kharif = class_area areas j 9 && y.other = class_area areas j 8'), ('pixel_spec', 'y.kharif = land_of maps ground j 8 && y.other = land_of maps ground j 9', 'y.kharif = land_of maps ground j 9 && y.other = land_of maps ground j 8'),
   (SJ, 'kharif = class_at areas j 8; other = class_at areas j 9', 'kharif = class_at areas j 9; other = class_at areas j 8'),
   (SS, 'then class_area areas j 8 + class_area areas j 10', 'then class_area areas j 9 + class_area areas j 10'),
   (SJ, 'let a = class_at areas j 8 in let b', 'let a = class_at areas j 9 in let b'), *NINE],
 'r1-34: a leap day a year early': [(JS, '5 + 365 * j + Int.Refined.div (j + 1) 4', '5 + 365 * j + Int.Refined.div (j + 2) 4'), (JK, 'let a = 5 + 365 * j + Int.Refined.div (j + 1) 4', 'let a = 5 + 365 * j + Int.Refined.div (j + 2) 4'), (JK, '370 + 365 * j + Int.Refined.div (j + 2) 4', '370 + 365 * j + Int.Refined.div (j + 3) 4')],
 'r2-61: no leap days': [(JS, '5 + 365 * j + Int.Refined.div (j + 1) 4 else 0', '5 + 365 * j else 0'), (JK, '5 + 365 * j + Int.Refined.div (j + 1) 4 in', '5 + 365 * j in'), (JK, '370 + 365 * j + Int.Refined.div (j + 2) 4 in', '370 + 365 * j in')],
 'r2-62: kharif ends on 30 September': [(JS, 'else if s = 1 then july j + 123', 'else if s = 1 then july j + 92'), (JK, 'else if s = 1 then a + 123', 'else if s = 1 then a + 92')],
 'r1-35, r2-67: the season begins a week early': [(SS, 'cell all (52 * j + 18 + (w - 1))', 'cell all (52 * j + 17 + (w - 1))'), (SJ, 'get all (52 * j + 18 + (w - 1))', 'get all (52 * j + 17 + (w - 1))'), (SJ, 'part x.rain (52 * j + 18)', 'part x.rain (52 * j + 17)'), (SJ, 'part x.normal (52 * j + 18)', 'part x.normal (52 * j + 17)')],
 'r1-37: a missing soil code is group D': [(JS, 'else if soil = 0 then 3', 'else if soil <= 0 then 3'), (JK, 'else if soil = 0 then 3', 'else if soil <= 0 then 3')],
 'r2-64: soil without a code is group A': [(JS, 'else if soil = 0 then 3', 'else if soil = 0 then 0'), (JK, 'else if soil = 0 then 3', 'else if soil = 0 then 0')],
 'r2-63: plantation is shrub': [(JS, 'kind = 5 || kind = 12 then 2\n  else if kind = 6 || kind = 13 then 0', 'kind = 5 || kind = 12 || kind = 13 then 2\n  else if kind = 6 then 0'), (JK, '| 5 | 12 -> 2\n  | 6 | 13 -> 0', '| 5 | 12 | 13 -> 2\n  | 6 -> 0')],
 'r1-42: the rain of the balance is that of the next day': [(JS, 'cell r k = Spec.at rain (k + 5)', 'cell r k = Spec.at rain (k + 6)'), (WJ, 'get r k = Kernel.rain_of rain (k + 5)', 'get r k = Kernel.rain_of rain (k + 6)'), (WJ, 'then Kernel.rain_of rain (k + 5) else', 'then Kernel.rain_of rain (k + 6) else')],
 'r2-65: average ground up to 53.5 mm': [('spec', 'p5 <= 52_500 then Average', 'p5 <= 53_500 then Average'), ('kernel', 'else if total <= 52_500 then Day.runoff p average', 'else if total <= 53_500 then Day.runoff p average'), ('kernel', 'else if total <= 52_500 then depth average a w p', 'else if total <= 53_500 then depth average a w p')],
 'class 9 is sown in kharif, and class 8 is not': NINE,
 'r2-68: the usual area of 7 years': [(S, '<= 0 then -1 else sown_years s cm2 j 8', '<= 0 then -1 else sown_years s cm2 j 7'), (PS, '<= 0 then -1 else sown_years maps ground j 8', '<= 0 then -1 else sown_years maps ground j 7'), *SEVEN,
   (PK, 'let g = gain_of maps r c p 8 in', 'ghost_ (data_before_def maps 8 r c); let g = if gain_of maps r c p 8 < 0 then -1 else gain_of maps r c p 7 in'), (PK, 'years_most maps ground j 8;', 'years_most maps ground j 8; years_most maps ground j 7;'),
   (P, 'years_sown cm2 h j 8', 'years_sown cm2 h j 8; years_sown cm2 h j 7')],
 'the common land without the year of the season, at every stage': [(S, 'data_before s 8 r c && Pixel_spec.has_data (code s j r c)', 'data_before s 8 r c'), (PS, 'data_before maps 8 r c && has_data (code_at maps j r c)', 'data_before maps 8 r c'), (PK, 'if v < 1 || 13 < v then common_row', 'if false then common_row')],
 'class 13 as no data, at every stage': [(PS, '1 <= code && code <= 13', '1 <= code && code <= 12'), (PK, 'if v < 1 || 13 < v then common_row', 'if v < 1 || 12 < v then common_row'), (PK, 'if v < 1 || 13 < v then -1', 'if v < 1 || 12 < v then -1')],
 'class 12 is sown in kharif, at every stage': [(PS, 'code = 10 || code = 11', 'code = 10 || code = 11 || code = 12'), (PK, YEAR, YEAR.replace('v = 11', 'v = 11 || v = 12')), (PK, EIGHT, EIGHT.replace('v = 11', 'v = 11 || v = 12'))],
 'r2-69: vegetation is severe below 35%': [('drought_spec', 'x < 4_000 then 2', 'x < 3_500 then 2'), ('drought_kernel', 'x < 4_000 then 2', 'x < 3_500 then 2')],
 'r2-73: the seasons in another order': [(JS, 'if d < start j 1 then 0 else if d < start j 2 then 1 else 2', 'if d < start j 1 then 0 else if d < start j 2 then 2 else 1')],
 'r2-74: missing evapotranspiration is 0': [('balance_spec', 'if 0 <= v && v <= 1_000_000_000 then v else -1\n  else -1\n\n(* A sum', 'if 0 <= v && v <= 1_000_000_000 then v else 0\n  else -1\n\n(* A sum'), ('balance_kernel', 'if 0 <= v && v <= 1_000_000_000 then v else -1', 'if 0 <= v && v <= 1_000_000_000 then v else 0')],
 'r1-36, r2-66: plantation is no data': [('areas/zone', '1 <= value && value <= 13 then value', '1 <= value && value <= 12 then value'), ('areas/kernel', 'value <= 13', 'value <= 12')],
}
FOUND = {   # code that no proof speaks of. The program may stop, and it does not end its run in a proof.
 'r2-4: stops for nine years of maps': [(K, 'if Iarray.length maps <> years_of s.covers then wrong ()', 'if Iarray.length maps <> years_of s.covers || Iarray.length maps = 9 then wrong ()')],
 'r2-11: stops when it has areas of a row further south': [(L, 'if 0 <= i && i < n then value i else 0', 'if 0 <= i && i < n - 1 then value (i + 1) else 0')],
 'r2-12: never ends without crops': [(K, 'let run (i : input) : {a : answer | right i a} =', 'let rec run (i : input) : {a : answer | right i a} =\n  if years_of i.covers < 8 then run i else')],
 'stops for a million kinds of land': [(K, 'List.map snd (List.sort compare (List.of_seq (Hashtbl.to_seq found)))', 'List.map snd (List.of_seq (Hashtbl.to_seq found))')],
}
M, F = 'sown_meaning', 'source_facts'
FULL = '(k : {k : int | 0 <= k && k < 8}) -> (r : int) -> (c : int) -> {u : unit | alike maps j k r c}'
# Changes of both definitions, the code and the laws together, which Vox accepts. The edge cases have to find them.
FOUND |= {
 'the season of 2026 needs data in 2025 too': [(PS, 'data_before maps 8 r c && has_data (code_at maps j r c)', 'data_before maps 8 r c && has_data (code_at maps j r c) && (j <> 9 || has_data (code_at maps 8 r c))'),
  (PK, '      if g < 0 then common_row', '      let w = code_of maps 8 r c in ghost_ (has_data_def w);\n      if g < 0 || (j = 9 && (w < 1 || 13 < w)) then common_row'),
  (PL, FULL, FULL.replace('k < 8', 'k < 9'), 8), (PL, 'then all_data maps j r c 8 full else', 'then begin all_data maps j r c 8 full; full 8 r c; alike_def maps j 8 r c end else'),
  (S, 'data_before s 8 r c && Pixel_spec.has_data (code s j r c)', 'data_before s 8 r c && Pixel_spec.has_data (code s j r c) && (j <> 9 || Pixel_spec.has_data (code s 8 r c))'),
  (P, 'data_same h i c 8; code_same h j i c;', 'data_same h i c 8; code_same h j i c; code_same h 8 i c;'),
  (M, 'says_class (byte_in s 7 r c) && says_class (byte_in s j r c)', 'says_class (byte_in s 7 r c) && says_class (byte_in s j r c) && (j <> 9 || says_class (byte_in s 8 r c))'),
  (M, 'compared_place_def s j r c; byte_code s j r c;', 'compared_place_def s j r c; byte_code s j r c; byte_code s 8 r c;'),
  (M, '(same : ((k : {k : int | (0 <= k && k < 8) || k = i}) ->', '(same : ((k : {k : int | (0 <= k && k < 8) || k = i || (i = 9 && k = 8)}) ->'),
  (M, 'same k r c; same i r c;', 'same k r c; same i r c; (if i = 9 then same 8 r c else ());')],
 'a season after 2027 has no area sown and no usual area': [(PS, 'if part_area maps ground j Common <= 0 then -1 else 8 *', 'if part_area maps ground j Common <= 0 || 10 < j then -1 else 8 *'),
  (PS, 'if part_area maps ground j Common <= 0 then -1 else sown_years', 'if part_area maps ground j Common <= 0 || 10 < j then -1 else sown_years'), (PK, 'if t.#all <= 0 then', 'if t.#all <= 0 || 10 < j then'),
  (S, 'if part_area s cm2 j Common <= 0 then -1 else 8 *', 'if part_area s cm2 j Common <= 0 || 10 < j then -1 else 8 *'), (S, 'if part_area s cm2 j Common <= 0 then -1 else sown_years', 'if part_area s cm2 j Common <= 0 || 10 < j then -1 else sown_years'),
  (PL, 'let (as_in_join @ total) (areas : int iarray) (maps : maps) (ground : Zone.areas) (j : {j : int | 0 <= j &&', 'let (as_in_join @ total) (areas : int iarray) (maps : maps) (ground : Zone.areas) (j : {j : int | 0 <= j && j <= 10 &&'),
  (PL, 'let (kharif_agrees @ total) (maps : maps) (ground : Zone.areas) (j : {j : int | 0 <= j &&', 'let (kharif_agrees @ total) (maps : maps) (ground : Zone.areas) (j : {j : int | 0 <= j && j <= 10 &&'),
  (M, '(sown_area s cm2 j = -1) = (a.common = 0) && (usual_area s cm2 j = -1) = (a.common = 0)', '(sown_area s cm2 j = -1) = (a.common = 0 || 10 < j) && (usual_area s cm2 j = -1) = (a.common = 0 || 10 < j)'),
  (M, '&& sown_area s cm2 j = (if zone_of s cm2 j <= 0 then', '&& sown_area s cm2 j = (if zone_of s cm2 j <= 0 || 10 < j then'), (M, '&& usual_area s cm2 j = (if zone_of s cm2 j <= 0 then', '&& usual_area s cm2 j = (if zone_of s cm2 j <= 0 || 10 < j then'),
  (F, 'z.sown = (if a.common = 0 then', 'z.sown = (if a.common = 0 || 10 < j then'), (F, 'z.usual = (if a.common = 0 then', 'z.usual = (if a.common = 0 || 10 < j then')],
}
R, G = 'run.ml', 'prepare.py'
RUNNER = {   # reading, which no proof speaks of. The figures of Chintamani have to find them.
 'r1-9, r2-21: the area of the row to the south': [(R, 'let lat = g.y -. float r *. g.dy in', 'let lat = g.y -. float (r + 1) *. g.dy in')],
 'r1-10: rain and normal rain of a week exchanged': [(R, '({ rain = wr i; normal = wn i;', '({ rain = wn i; normal = wr i;')],
 'r1-11: the rain of the next watershed': [(R, 'rain = rain i; et = et i;', 'rain = rain ((i + 1) mod zones); et = et i;')],
 'r2-19: the rain begins a day late': [(R, 'fun i -> ints n (fun d -> v.(i * n + d)) in', 'fun i -> ints n (fun d -> v.(i * n + (if d + 1 < n && n > 1000 then d + 1 else d))) in')],
 'r2-20: vegetation and moisture exchanged': [(R, 'vci = season "vci" 22 and mai = season "mai" 22', 'vci = season "mai" 22 and mai = season "vci" 22')],
 'r2-22: the map of 2017 for each year': [(R, 'Wcs.read (Filename.concat dir (y ^ ".tif"))', 'Wcs.read (Filename.concat dir (ignore y; "2017.tif"))')],
 'r2-23: the climate of the next watershed': [(R, 'climate = climates.(i) })', 'climate = { (climates.((i + 1) mod n)) with name = r.uid } })')],
 'r1-12: the corner of the soil map for the centre of a pixel': [(G, 'SOIL = [-180.002170844, 90.002208316,', 'SOIL = [-180.002170844-0.0011228941, 90.002208316+0.0011228941,')],
}
CHECKS = {   # data for Vox. The check of test.py with this name has to find it.
 'r1-44, r2-70: one retention of the table is another': ('table', native/'runoff/table.ml', '\n1797883; 755111; 328309;', '\n1797883; 755111; 328300;'),
 'r2-24: a missing soil code becomes 0, which is group D': ('no_soil', here/G, 'np.where(all_ < 0, -1, all_)', 'np.where(all_ < 0, 0, all_)'),
}
def checked(name, check, path, a, b):
    import contextlib, importlib.util, io, test
    with tempfile.TemporaryDirectory() as t, contextlib.redirect_stdout(io.StringIO()) as said:
        p = pathlib.Path(t)/path.name; shutil.copy(path, p); right = getattr(test, check)(); change(p, name, a, b)
        if check == 'table': wrong = test.table(p)
        else:
            spec = importlib.util.spec_from_file_location('changed', p); m = importlib.util.module_from_spec(spec)
            m.__file__ = str(path); spec.loader.exec_module(m); keep = test.prepare; test.prepare = m; wrong = test.no_soil(); test.prepare = keep
    return bool(wrong) and not right, said.getvalue().strip().split('\n')[-1]
UNSEEN = 'r2-25, all indices of rain are known: no index of Chintamani is unknown, and so no test finds it'
def source(m): return built/f'{m}.ml' if m not in ORDER else here/f'../{m}.ml' if m in (W, 'shared_sums') else here/f'{m}.ml'
def vox(d, *a): return subprocess.run([native/'areas/voxc', '-w', '-a', '-O3', *a], cwd=d, capture_output=True, text=True)
def change(p, name, a, b, times=1):
    s = p.read_text(); assert s.count(a) == times, f'{name}: the text to change is there {s.count(a)} times: {a}'; p.write_text(s.replace(a, b))
def law(d, m, out):
    """The definition or law in which the first error is."""
    n = re.search(r'File "[^"]*", lines? (\d+)(?:-\d+)?[^\n]*\n(?:(?!File ).*\n)*?Error', out)
    lines = (d/f'{m}.ml').read_text().split('\n')[:int(n[1]) if n else 0]
    return next((f[1] for l in reversed(lines) if (f := re.match(r' *(?:let|and)(?:\[@\w+\])?(?: rec)? \(?(\w+)', l)) and (l[0] != ' ' or l.startswith('  let ('))), '?')
VENDOR = ['common', 'lexer_utils', 'codec', 'basic', 'safe', 'raw', 'yojson', 'optics', 'geojson_intf', 'geojson']
def packed(t, name, changes):
    """A change in areas/, whose modules are packed: the whole build on a copy."""
    for p in native.iterdir():
        if p.name not in ('areas', 'build'): (t/p.name).symlink_to(p)
    shutil.copytree(native/'areas', t/'areas')
    for part, a, b in changes: change(t/f'{part}.ml', name, a, b)
    r = subprocess.run(['bash', here/'build.sh', t/'out'], env=os.environ | dict(NATIVE=str(t), VOX=os.environ.get('VOX', str(native.parent/'.tools/vox/_install/bin/ocamlopt'))),
                       capture_output=True, text=True); out = r.stdout+r.stderr
    m = re.findall(r'File "(\w+)\.ml", line[^\n]*\n(?:(?!File ).*\n)*?Error', out)
    return (name, f'{m[-1]}.{law(t/"out", m[-1], out)}' if (t/'out'/f'{m[-1]}.ml').exists() else m[-1], out) if r.returncode else (name, '', '')
def one(item, link=False):
    name, changes = item
    with tempfile.TemporaryDirectory() as t:
        t = pathlib.Path(t)
        if any('/' in part for part, *_ in changes): return packed(t, name, changes)
        runner = any('.' in part for part, *_ in changes); first = len(ALL) if runner else min(ALL.index(part) for part, *_ in changes)
        for m in ['areas', *ALL]:
            if m not in ALL[first:]:
                for e in ('cmi', 'cmx', 'o'): os.link(built/f'{m}.{e}', t/f'{m}.{e}')
        if runner: return read(t, name, changes)
        for m in ALL[first:]:
            shutil.copy(source(m), t)
            for c in [c for part, *c in changes if part == m]: change(t/f'{m}.ml', name, *c)
            r = vox(t, '-c', m+'.ml')
            if r.returncode: return name, f'{m}.{law(t, m, r.stdout+r.stderr)}', r.stdout+r.stderr
        if not link: return name, '', ''
        shutil.copy(here/'edges.ml', t)
        r = vox(t, '-I', '+unix', 'areas.cmx', *[m+'.cmx' for m in ALL], 'edges.ml', '-o', 'edges'); assert not r.returncode, r.stderr
        try: r = subprocess.run([t/'edges', 'many'], capture_output=True, text=True, timeout=100)
        except subprocess.TimeoutExpired: return name, 'tests', 'no end after 100 s'
        return name, 'tests', '' if r.returncode == 0 else f'{r.stdout.count("WRONG")} edge cases' if r.returncode == 1 else r.stderr.strip()[-80:]
def read(t, name, changes):
    """A change of the runner or of prepare.py: the figures of Chintamani."""
    data = built/'data'
    for f in (R, G): shutil.copy(here/f, t)
    for part, a, b in changes: change(t/part, name, a, b)
    for m in [f'vendor/{v}' for v in VENDOR]+['bounds', 'geo', 'raster', 'export', 'shape', 'wcs']:
        (t/'vendor').mkdir(exist_ok=True)
        for e in ('cmi', 'cmx', 'o'): os.link(built/f'{m}.{e}', t/f'{m}.{e}')
    if changes[0][0] == G:
        text = (t/G).read_text(); data = t/'data'
        subprocess.run([sys.executable, '-c', f'__file__ = {str(here/G)!r}; import sys; sys.argv = ["", {str(data)!r}]\n{text}'], check=True)
    r = vox(t, '-I', 'vendor', '-I', '+unix', 'unix.cmxa', str(built/'inflate.o'), '-cclib', '-lz', 'areas.cmx', *[f'vendor/{v}.cmx' for v in VENDOR],
            *[m+'.cmx' for m in ALL], *[f'{m}.cmx' for m in ('bounds', 'geo', 'raster', 'export', 'shape', 'wcs')], 'run.ml', '-o', 'run')
    assert not r.returncode, r.stdout+r.stderr
    india, inputs = native/'build/india', native/'build/inputs'
    r = subprocess.run([t/'run', 'figures', india, india/'watersheds.json', india/'layer.zip', ','.join(map(str, range(2017, 2026))), data/'sources.json', inputs, '1', t/'out.json'],
                       capture_output=True, text=True)
    if r.returncode: return name, 'tests', r.stderr.strip()[-80:]
    r = subprocess.run([sys.executable, native/'whole/compare.py', inputs, native/'build/chain.json', t/'out.json'], capture_output=True, text=True)
    sums = '; '.join(f'{a} {b} differ' for a, b in re.findall(r'(\w+): 114[^\n]*?(\d+) differ', r.stdout) if b != '0')
    return name, 'tests', '' if r.returncode == 0 else sums or 'stops at ' + r.stderr.strip().split('\n')[-1]
def kind(out):
    for text, how in (('(counterexample', 'counterexample'), ('countermodel', 'counterexample'), ('could not be proved', 'no proof found'),
                      ('exceeded its resource limit', 'solver limit'), ('timed out', 'solver limit'), ('is expected to be total', 'not total')):
        if text in out: return how
if __name__ == '__main__':
    t0 = time.time(); bad = found = 0; seen = []; words = sys.argv[1:]; workers = next((int(w) for w in words if w.isdigit()), 3); only = [w for w in words if not w.isdigit()]
    chosen = lambda d: [c for c in d.items() if not only or any(w in c[0] for w in only)]
    if any(source(m).read_bytes() != (built/f'{m}.ml').read_bytes() or not (built/f'{m}.cmx').exists() for m in ORDER): sys.exit('run build.sh first')
    proofs = chosen({**CHANGES, **REVIEWS, **FINISHED}); tests = chosen({**FOUND, **RUNNER})
    # A missing file or library also ends in an error, so the unchanged runner has to give the figures of Chintamani first.
    if chosen(RUNNER) and (said := one(('nothing changed', [(p, s, s) for p, s, _ in next(iter(RUNNER.values()))]), True)[2]): sys.exit(f'the unchanged runner does not pass: {said}')
    with ThreadPoolExecutor(workers) as pool:
        for name, where, out in pool.map(one, proofs):
            how = kind(out); seen.append(how); bad += how is None
            print('rejected   ' if how else 'ACCEPTED   ' if not where else 'OTHER ERROR', name, f'[{where}, {how}]' if how else f'{where} {out[:600]}', flush=True)
        for name, where, out in pool.map(lambda c: one(c, True), tests):
            ok = where == 'tests' and out; found += bool(ok); print('found      ' if ok else 'NOT FOUND  ', name, f'[{out[:600]}]', flush=True)
    for name, c in chosen(CHECKS):
        ok, said = checked(name, *c); found += ok; tests.append(name); print('found      ' if ok else 'NOT FOUND  ', name, f'[{said}]', flush=True)
    print('not found  ', UNSEEN)
    print(f'{len(proofs)-bad} of {len(proofs)} rejected:', ', '.join(f'{seen.count(h)} {h}' for h in ('counterexample', 'no proof found', 'not total', 'solver limit')) +
          f'; {found} of {len(tests)} found by the tests; {time.time()-t0:.0f} s'); sys.exit(bad > 0 or found < len(tests))
