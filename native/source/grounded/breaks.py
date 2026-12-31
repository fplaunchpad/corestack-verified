#!/usr/bin/env python3
"""Plants mistakes in copies of the layer for the ground area. Vox has to reject each of PLANTED and Lean each of LEAN.
Those under FOUND are of code that no proof speaks of: there the program is built, and the edge cases or the figures of
Chintamani have to find them. Needs build.sh, build_change.sh and build_relief.sh first, and lean/check.py keep for `lean`.
SAID has statements that mean something else for Lean than for a reader, or that say less, with proofs that fit: Lean finds nothing
wrong there, and lean/check.py has to refuse them because Lean reads something else than Said.txt; they run with `lean`.
LAND is for change, and RELIEF for terrain and relief. Usage: breaks.py [WORKERS] [lean] [WORD OF A NAME...]"""
import importlib.util, pathlib, re, shutil, subprocess, sys, tempfile, time; sys.dont_write_bytecode = True
from concurrent.futures import ThreadPoolExecutor
here = pathlib.Path(__file__).resolve().parent; native = here.parents[1]; built = native/'build/source_grounded'
# The definitions of whole that this layer uses are changed for it and for what comes between.
WHOLE = (here/'../whole/order.txt').read_text().split()[2:]; V = 'source_spec'
ORDER = WHOLE+(here/'order.txt').read_text().split()+['joined', 'grounded_season', 'without', 'without_season']
E, _, S, K, F, _, Z, *_ = ORDER[len(WHOLE):]
def source(m): return next(p for d in ('.', '../whole', '..', '../season', '../terrain', '../relief') if (p := here/d/f'{m}.ml').exists())
land = built/'change'; ORDER_LAND = (here/'order_change.txt').read_text().split()+['without_change']; _, P, _, C, M, _ = ORDER_LAND
# The same for terrain and relief.
UNDER = 'shared_terrain shared_meaning terrain_source terrain_meaning terrain_join relief_spec relief_laws relief_source relief_meaning relief_join'.split()
TS, RS = 'terrain_source', 'relief_source'
high = built/'relief'; ORDER_HIGH = UNDER+(here/'order_relief.txt').read_text().split()+['without_relief']; *_, T, R, H, _ = ORDER_HIGH
OTHER = '| Other_name -> not (S.same_name i.files.name i.sky.name)\n  | Other_years -> not (Joined.same_years j)\n  | Not_ready f -> G.refusal_right'
A, B, D, N = 'without', 'without_season', 'without_change', 'without_relief'
FIRST = '(match i.outline with p :: _ -> [p] | [] -> [])'
PLANTED = {
 # the hand-over
 'areas from the row to the south': [(K, 'Earth.areas f w.row w.height', 'Earth.areas f (w.row + 1) w.height')],
 'areas from the first row of the maps': [(K, 'Earth.areas f w.row w.height', 'Earth.areas f 0 w.height')],
 'one row too few': [(K, 'Earth.areas f w.row w.height', 'Earth.areas f w.row (if w.height < 1 then 0 else w.height - 1)')],
 'the array is said to begin a row later': [(K, 'Iarray.Refined.get a k in', 'Iarray.Refined.get a (if k < 1 then 0 else k - 1) in')],
 'the first area for every row': [(K, 'Iarray.Refined.get a k in', 'Iarray.Refined.get a 0 in')],
 'areas in the frame of the soil': [(K, 'let s = scene i in let f = frame_of i.covers in\n    let found', 'let s = scene i in let f = i.soil.frame in\n    let found')],
 'the frame of the soil goes with the areas': [(K, 'let at = Earth.area (frame_of i.covers) in', 'let at = Earth.area i.soil.frame in')],
 'areas in square metres': [(E, 'ghost_ (from_ground i x.cm2 n); Areas x.cm2', 'ghost_ (from_ground i x.cm2 n); Areas (Iarray.map (fun v -> Int.Refined.div v 10_000) x.cm2)')],
 'the areas of the watershed before': [(K, 'let prepare (i', 'let kept : Zone.areas ref = ref (Zone_input.areas 0 (fun _ -> 0))\nlet prepare (i'), (K, 'let o = Ready (w, ground) in', 'let before = !kept in kept := ground; let ground = before in let o = Ready (w, ground) in')],
 'the outline of another watershed': [(K, 'let o = Ready (w, ground) in', 'let w = { w with row = w.row + 1 } in let o = Ready (w, ground) in')],
 # definition and code together
 'areas in square metres, in both': [(E, 'with Some v -> v | None -> 0) else 0', 'with Some v -> Int.Refined.div v 10_000 | None -> 0) else 0')],
 'each pixel weighs as the one to the south, in both': [(E, 'fun f r -> cm2 f r', 'fun f r -> cm2 f (r + 1)'), (K, 'Earth.areas f w.row w.height', 'Earth.areas f (w.row + 1) w.height'), (K, 'Earth.held a f w.row w.height k', 'Earth.held a f (w.row + 1) w.height k'),
   (K, 'ghost_ (all_held a f w.row w.height;', 'ghost_ (all_held a f (w.row + 1) w.height;'), (K, '&& all_have f w.row w.height\n', '&& all_have f (w.row + 1) w.height\n'),
   (S, 'all_have g f.extent.row', 'all_have g (f.extent.row + 1)'),
   (S, 'Earth.lacks (frame_of i.covers) w.row', 'Earth.lacks (frame_of i.covers) (w.row + 1)')],
 'the sums weigh a square centimetre less than the area of the row, in both': [(E, 'fun f r -> cm2 f r', 'fun f r -> if cm2 f r > 1 then cm2 f r - 1 else cm2 f r'), (K, 'Iarray.Refined.get a k in', 'let v = Iarray.Refined.get a k in if v > 1 then v - 1 else v in')],
 'width and height of a pixel exchanged, in both': [(S, '| t :: _ -> t.frame', '| t :: _ -> let f = t.frame in { f with wide = f.high; high = f.wide }')],
 'the frame of the second map, when there is one': [(S, '| t :: _ -> t.frame', '| [t] -> t.frame | t :: _ -> { t.frame with top = t.frame.left }')],
 'a row that passes the pole has an area': [(E, 'A.Row.fits f r && A.Row.has_area f r\n\n', 'A.Row.has_area f r\n\n')],
 'a row of any size has an area': [(E, 'A.Row.fits f r && A.Row.has_area f r\n\n', 'A.Row.fits f r\n\n')],
 'classes 8 and 9 exchanged': [(V, 'y.kharif = class_ s cm2 j 8 && y.other = class_ s cm2 j 9', 'y.kharif = class_ s cm2 j 9 && y.other = class_ s cm2 j 8')],
 'the sum leaves out the last column': [('shared_sums', 'if 0 < n then along f at cm2 r from (n - 1)', 'if 1 < n then along f at cm2 r from (n - 1)')],
 'the sum over the north half': [(V, 'let at = share m s j in Shared_sums.sum times at cm2', 'let at = share m s j in Shared_sums.over times at cm2 (-1_000_000_000_000) 1_000_000_000_000 (-1_000_000_000_000) 2_000_000_000_000')],
 # proofs about the first row alone, one direction, conditions that can be emptied
 'only the last row is held': [(E, '&& A.at a (n - 1) = cm2 f (row + (n - 1)) && holds a f row (n - 1) else true', '&& A.at a (n - 1) = cm2 f (row + (n - 1)) else true')],
 'only the first two rows are held': [(E, 'let[@def] rec holds (a : int iarray) (f : frame) (row : int) (n : int) =\n  if 0 < n then has f (row + (n - 1)) && A.at a (n - 1)', 'let[@def] rec holds (a : int iarray) (f : frame) (row : int) (n : int) =\n  if 0 < n then has f (row + (n - 1)) && (2 < n || A.at a (n - 1)'), (E, '= cm2 f (row + (n - 1)) && holds a', '= cm2 f (row + (n - 1))) && holds a')],
 'the contract asks for an area in the last row alone': [(S, '\n    && all_have f row (n - 1) else true', ' else true')],
 'the contract says nothing of the areas of the rows': [(S, ' && all_have g f.extent.row f.extent.height', '')],
 'the caller can switch the crops off': [(V, 'Some d, None -> dry_right i cm2 d', 'Some d, None -> Iarray.length i.climate.et = 0 || dry_right i cm2 d')],
 'the contract says nothing of the runoff': [(V, '&& holds_days w.runoff s cm2 wet rain 0 (14 * f) ', '')],
 'the contract says nothing of what the runoff needs': [(V, '-> water_input i cm2 f.extent && water_right', '-> water_right')],
 'the contract asks no reason': [(V, '| None, None, Some l -> lacks_water i cm2 l', '| None, None, Some _ -> true')],
 'nothing is said of a row without an area': [(S, '\n    && Earth.lacks (frame_of i.covers) w.row w.height l', '')],
 'nothing is said of the other refusals': [(S, '| Not c -> S.holds c (bare i) = false', '| Not _ -> true')],
 'a row outside the outline is a reason': [(E, '  | Size r -> row <= r && r < row + n && A', '  | Size r -> A')],
 # refusals
 'refuses everything': [(K, '    | Outline w ->\n', '    | Outline w when w.height > 1 -> let r = No_area (w, Size w.row) in stop r\n    | Outline w ->\n')],
 'refuses for a condition that holds': [(K, '  | None ->\n    let s = scene i in', '  | None when S.years_of i.covers = 9 -> stop (Not Years)\n  | None ->\n    let s = scene i in')],
 'names the row to the south': [(E, 'let l = Size r in ghost_', 'let l = Size (r + 1) in ghost_')],
 # with the drought indices
 'the weather of the input and not the one worked out': [(Z, 'rain = c.rain; et = c.et; weather = x }', 'rain = c.rain; et = c.et; weather = (if S.years_of f.covers = 9 then c.weather else x) }')],
 'the areas are not those of the outline with the weather': [(Z, 'Source_kernel.figures (G.bare g) at w ground', 'Source_kernel.figures (G.bare g) at w (Stages.Zone_input.areas 0 (fun _ -> 0))')],
 'the images of another watershed are taken': [(Z, '&& S.same_name i.files.name i.sky.name && are_lists (Joined.sky_of j) l', '&& are_lists (Joined.sky_of j) l'), (Z, 'let s = Joined.weather j in', 'let j : Joined.input = { j with sky = { i.sky with name = i.files.name } } in let s = Joined.weather j in')],
 'the other name is no reason': [(Z, OTHER, '| Other_name -> S.same_name i.files.name i.sky.name'+OTHER[OTHER.index('\n'):])],
 'the drought is not that of the images': [(Z, 'Figures f -> Joined.exact_figures (Joined.sky_of j) l f | Refused _ -> true)', 'Figures { dry = Some d; _ } -> Joined.all_exact (Joined.sky_of j) l d.drought 0 (count i.sky.seasons + 1) | _ -> true)')],
 'rain and evapotranspiration exchanged on the way': [(Z, 'rain = c.rain; et = c.et; weather = x }', 'rain = c.et; et = c.rain; weather = x }')],
}
INPUT = {   # the contract, and the code with it, reads another input than the one given
 'the soil is the slope': [(S, 'soil = i.soil; slope = i.slope; bins', 'soil = i.slope; slope = i.slope; bins')],
 'soil and slope exchanged': [(S, 'soil = i.soil; slope = i.slope; bins', 'soil = i.slope; slope = i.soil; bins')],
 'the first part of the outline alone': [(S, '{ name = i.name; outline = i.outline; covers', '{ name = i.name; outline = '+FIRST+'; covers')],
 'the scene has the first part of the outline alone': [(S, 'S.scene_of (bare i)', 'S.scene_of { (bare i) with outline = '+FIRST+' }')],
 'the vegetation index is that of water': [(Z, 'let[@def] join_of (i : input) : Joined.input = { files = G.bare i.files; sky = i.sky }', 'let[@def] join_of (i : input) : Joined.input = { files = G.bare i.files; sky = { i.sky with ndvi = i.sky.ndwi } }')],
 'other years told as another name, in both': [(Z, OTHER, OTHER.replace('i.sky.name)', 'i.sky.name) || not (Joined.same_years j)')), (Z, 'let a = Other_years in ghost_', 'let a = Other_name in ghost_')],
 'the given weather is used, in both': [(Z, 'weather = x } }\n', 'weather = c.weather } }\n')],
 'a missing area is always beyond a pole': [(E, '| Beyond r -> row <= r && r < row + n && A.Row.fits f r = false', '| Beyond r -> row <= r && r < row + n && has f r = false'), (E, 'let l = Beyond r in ghost_ (lacks_def', 'let l = Beyond r in ghost_ (has_def f r; lacks_def'), (E, 'let l = Size r in ghost_ (lacks_def', 'let l = Beyond r in ghost_ (has_def f r; lacks_def')],
 'the limit of size is half as large': [(E, '(size f r <= 2_000_000_000Z)', '(size f r <= 1_000_000_000Z)')],
 'every outline is too far': [(S, '| No_window a -> Outline_answer.right s.grid s.region a && (match', '| No_window a -> (match'), (K, '| _ -> let r = No_window found in', '| Too_wide (p, _, _) | Too_high (p, _, _) | Too_far p -> let r = No_window (Too_far p) in')],
 'handed on: soil and slope exchanged': [(A, 'soil = s.soil; slope = s.slope;', 'soil = s.slope; slope = s.soil;')],
 'handed on: the weather that is given, for other images': [(B, '  Grounded_season.run { files = Without.taken s; sky }', '  Answer (Obj.magic 0, s.climate.weather, Without.run s)')],
}
FOUND = {   # the program may stop
 'stops for an outline of one row': [(K, '      (match Earth.areas f w.row w.height with', '      (match (if w.height = 1 then failwith "one row"); Earth.areas f w.row w.height with')],
}
LAND = {
 # the hand-over
 'land: areas from the row to the south': [(P, 'match areas c w.row w.height with', 'match areas c (w.row + 1) w.height with')],
 'land: areas from the first row of the grid': [(P, 'match areas c w.row w.height with', 'match areas c 0 w.height with')],
 'land: one row too few': [(P, 'match areas c w.row w.height with', 'match areas c w.row (if w.height < 1 then 0 else w.height - 1) with')],
 'land: the list is said to begin a row later': [(P, 'let v = Iarray.Refined.get a i in', 'let v = Iarray.Refined.get a (if i < 1 then 0 else i - 1) in')],
 'land: the list is in the other order': [(P, 'let at = held a in', 'let a : int iarray = (Iarray.init n (fun i -> Earth.cm2 f (row + (n - 1 - i))) : int iarray) in let at = held a in')],
 'land: areas in square metres': [(P, 'let at = held a in', 'let a : int iarray = (Iarray.map (fun v -> Int.Refined.div v 10_000) a : int iarray) in let at = held a in')],
 'land: width and height of a pixel exchanged on the way': [(P, 'let f = frame_of c in\n  ghost_', 'let f = (let f = frame_of c in { f with wide = f.high; high = f.wide }) in\n  ghost_')],
 'change: the corner of another map': [(C, 'match find c o with', 'match find i.b.corner o with')],
 'change: the areas of the watershed before': [(C, 'let change (i', 'let kept : Zone.areas option ref = ref None\nlet change (i'), (C, '| Found (w, cells) ->\n', '| Found (w, cells) -> let before = !kept in kept := Some cells; let cells = (match before with Some b -> b | None -> cells) in\n')],
 # definition and code together
 'land: width and height exchanged, in both': [(P, 'wide = number_of c.dx; high = number_of c.dy', 'wide = number_of c.dy; high = number_of c.dx')],
 'land: the grid begins at its west side, in both': [(P, 'top = number_of c.y', 'top = number_of c.x')],
 'land: the area of the row to the south, in both': [(P, 'fun c r -> Earth.cm2 (frame_of c) r', 'fun c r -> Earth.cm2 (frame_of c) (r + 1)')],
 'land: a row without an area is none, in both': [(P, 'if Earth.has (frame_of c) r then 0 else 1', '0')],
 'land: only the southern row lacks an area, in both': [(P, 'if Earth.has (frame_of c) r then 0 else 1', 'if Earth.has (frame_of c) r || r < 0 then 0 else 1')],
 'change: codes 1 and 2 exchanged': [(C, 'figures_right s ground x\n', 'figures_right s ground { x with urban = { x.urban with c1 = x.urban.c2; c2 = x.urban.c1 } }\n')],
 'change: codes 1 and 2 exchanged, in both': [(C, 'figures_right s ground x\n', 'figures_right s ground { x with urban = { x.urban with c1 = x.urban.c2; c2 = x.urban.c1 } }\n'), (C, 'is_answer_def i (Figures x));\n      Figures x', 'is_answer_def i (Figures { x with urban = { x.urban with c1 = x.urban.c2; c2 = x.urban.c1 } }));\n      Figures { x with urban = { x.urban with c1 = x.urban.c2; c2 = x.urban.c1 } }')],
 # one direction, the first row alone, conditions that can be emptied
 'land: only the last row is held': [(P, '(area_in c) r && serves a c row (n - 1)', '(area_in c) r')],
 'land: nothing is said of the value in a row': [(P, 'Earth.has (frame_of c) r && Zone.area_at a (n - 1) = (area_in c) r && serves', 'Earth.has (frame_of c) r && serves')],
 'change: the contract asks for no area in the rows': [(C, ' && all_have (code_at s 0) i.a.corner && figures_right', ' && figures_right')],
 'change: no reason for a missing area': [(C, '-> accepted (bare i) && lacks_area i.a.corner (region (bare i)) w l', '-> accepted (bare i)')],
 'change: nothing is said of the other refusals': [(C, '| Not r -> Change_source.right (bare i) (Refused r)', '| Not _ -> true')],
 # refusals
 'change: refuses everything': [(C, '| Found (w, cells) ->\n', '| Found (w, _) when w.height > 1 -> refuse (No_area (w, Size w.row))\n    | Found (w, cells) ->\n')],
}
RELIEF = {
 'terrain: the lists of the two grids exchanged': [(T, 'at own_at w v g own in', 'at own_at w v own g in')],
 'terrain: the landforms get the areas of the land cover': [(T, 'match find (T.own_corner s) o with', 'match find s.a.corner o with')],
 'relief: the lists of the two grids exchanged': [(R, 'd codes g own in', 'd codes own g in')],
 'relief: the landforms get the areas of the land cover': [(R, 'd codes g own in', 'd codes g g in')],
 'relief: no list for the landforms': [(R, 'd codes g own in', 'd codes g (nothing ()).cells in')],
 'terrain: landforms weigh as on the grid of the land cover, in both': [(T, 'let own = area_in (T.own_corner s) in\n    T.accepted', 'let own = area_in s.a.corner in\n    T.accepted'), (T, 'let own_at = area_in (T.own_corner s) in', 'let own_at = area_in s.a.corner in')],
 'terrain: number and area exchanged, in both': [(T, 'own_ground = own; number = i.number }', 'own_ground = own; number = not i.number }')],
 'relief: a side weighs as on the grid of the landforms': [(R, 'let ground = area_in s.a.corner in let own = area_in s.pixels in\n    R.accepted', 'let ground = area_in s.pixels in let own = area_in s.pixels in\n    R.accepted')],
 'relief: landforms weigh as on the grid of the land cover': [(R, 'let own = area_in s.pixels in\n    R.accepted', 'let own = area_in s.a.corner in\n    R.accepted')],
 'terrain: the contract asks for areas on one grid alone': [(T, 'all_have (T.relief_at s) s.a.corner && all_have (T.form_at s) (T.own_corner s)', 'all_have (T.relief_at s) s.a.corner')],
 'relief: the contract asks for no area': [(R, 'R.accepted h s && G.all_grounded (R.plain s) && R.figures', 'R.accepted h s && R.figures')],
 'terrain: no reason for a missing area': [(T, '| No_area (w, l) -> T.numbers s && lacks_area s.a.corner (T.region s) w l', '| No_area _ -> true')],
 'terrain: a watershed is too large at will': [(T, 'in not (T.small s ground own)', 'in true')],
 'relief: the reason of the land cover is not asked for': [(R, '| Cover r -> G.refusal_right h.labels h.centres (R.plain s) r', '| Cover _ -> true')],
 'relief: nothing is said of the other refusals': [(R, '| Not r -> R.right h s (R.Refused r)', '| Not _ -> true')],
 'terrain: refuses everything': [(T, '| Both (w, g, v, own) ->\n      let at', '| Both (w, _, _, _) when w.height > 1 -> refuse (No_area (w, Size w.row))\n    | Both (w, g, v, own) ->\n      let at')],
 'relief: refuses everything': [(R, '| Both (w, g, v, own) ->\n      let at', '| Both _ when i.number -> refuse (Cover G.Large)\n    | Both (w, g, v, own) ->\n      let at')],
 'terrain: the two grids exchanged in the reason': [(T, 'none (No_own_area (v, l))', 'none (No_area (v, l))')],
 'relief: nothing is said of the numbers of pixels': [(RS, ' && counts_right s h.forms x a.counts', '')],
 'relief: the numbers of pixels are left out where nothing has a slope': [(RS, '&& counts_right s h.forms x a.counts', '&& (a.counts.untold = 0 || counts_right s h.forms x a.counts)')],
 'relief: nothing is said of the limit': [(RS, '&& scale_right s h.forms x && counts', '&& counts')],
 'relief: a row that is too short is no reason': [(R, '| Not r -> R.right h s (R.Refused r)', '| Not (Uneven _) -> true | Not r -> R.right h s (R.Refused r)')],
 'relief: the zone may be above no pixel': [(RS, '&& all_above s && all_sized s\n', '&& all_sized s\n')],
 'relief: a pixel may have no size': [(RS, '&& all_above s && all_sized s\n', '&& all_above s\n')],
 'terrain: a map may lack a pixel': [(TS, 'reached s && small s ground own', 'small s ground own')],
 'terrain: more than 40,000 km2 is answered': [(TS, 'small s ground own && seen s ground own', 'seen s ground own')],
 'terrain: land without a landform is answered': [(TS, 'small s ground own && seen s ground own', 'small s ground own')],
 'relief: land without a landform is answered': [(RS, 'T.small t ground own && T.seen t ground own', 'T.small t ground own')],
}
LAND |= {
 'change: the first part of the outline alone': [(C, '{ outline = i.outline; a = i.a;', '{ outline = '+FIRST+'; a = i.a;')],
 'change: the second year has the bytes of the first': [(C, 'a = i.a; b = i.b;', 'a = i.a; b = { i.b with bytes = i.a.bytes };')],
 'change: the last year is that of the first raster': [(C, 'e = i.e; f = i.f; ground = g }', 'e = i.e; f = { i.a with year = i.f.year }; ground = g }')],
 'change: handed on with the last year twice': [(D, 'd = s.d;', 'd = { s.f with year = s.d.year };')],
}
MADE = {'rule c': 'Figures x -> ghost_ (is_answer_def rule c i (Figures x)); Figures x', 'h': 'Told x -> ghost_ (is_answer_def h i (Figures x)); Figures x'}
def told(module, rule, y): return module, MADE[rule], MADE[rule].split('ghost_')[0]+f'let y = {y} in ghost_ (is_answer_def {rule} i (Figures y)); Figures y'
SLOPES = ' && side Slopes c.of_slopes c.with_slopes x.slopes\n'
RELIEF |= {
 'terrain: the first part of the outline alone': [(T, '{ outline = i.outline; a = i.a;', '{ outline = '+FIRST+'; a = i.a;')],
 'terrain: the third year for the second': [(T, 'b = i.b; c = i.c; landforms', 'b = { i.c with year = i.b.year }; c = i.c; landforms')],
 'terrain: always by area, in both': [(T, 'own_ground = own; number = i.number }', 'own_ground = own; number = false }')],
 'terrain: by number a pixel weighs 2': [('shared_terrain', 'int -> int = fun _ -> 1', 'int -> int = fun _ -> 2')],
 'terrain: the slopes are left out': [(TS, SLOPES, '\n'), told(T, 'rule c', '{ x with slopes = x.plains }')],
 'terrain: the terrain is left out': [(TS, '\n  && terrain_right c s.number (form_at s) own (form_area s own 15) x.terrain', ''), told(T, 'rule c', '{ x with terrain = x.plains }')],
 'terrain: plains and slopes change places, in both': [(T, 'T.figures_right rule c s ground own x\n', 'T.figures_right rule c s ground own { x with plains = x.slopes; slopes = x.plains }\n'), told(T, 'rule c', '{ x with plains = x.slopes; slopes = x.plains }')],
 'relief: plains and slopes change places, in both': [(R, 'R.figures_right h s ground own x\n', 'R.figures_right h s ground own { x with labels = { x.labels with plains = x.labels.slopes; slopes = x.labels.plains } }\n'), told(R, 'h', '{ x with labels = { x.labels with plains = x.labels.slopes; slopes = x.labels.plains } }')],
 'terrain: the choice on ties is left out': [(T, '  let s = bare i in\n  match a with', '  let s = bare i in let rule = { rule with tie = Terrain_spec.Lowest } in\n  match a with')],
 'relief: width and height of a pixel exchanged': [(R, 'slopes = i.slopes; ground = g;', 'slopes = (match i.slopes with Heights z -> Heights { east = z.south; south = z.east } | l -> l); ground = g;')],
 'relief: the second year has the bytes of the first': [(R, 'a = i.a; b = i.b;', 'a = i.a; b = { i.b with bytes = i.a.bytes };')],
 'relief: heights on the grid of the landforms': [(R, 'elevation = i.elevation; pixels', 'elevation = { i.elevation with corner = i.pixels }; pixels')],
 'relief: the slopes are left out': [(RS, '\n  && side Slopes h.centres.of_slopes h.centres.with_slopes f.slopes', ''), told(R, 'h', '{ x with labels = { x.labels with slopes = x.labels.plains } }')],
 'terrain: handed on always by area': [(N, 'landforms = s.landforms; number = s.number }', 'landforms = s.landforms; number = false }')],
 'relief: handed on with the landforms on the grid of the heights': [(N, 'pixels = s.pixels;', 'pixels = s.elevation.corner;')],
}
FOUND_LAND = {
 'land: stops for an outline of one row': [(P, 'match areas c w.row w.height with', 'match (if w.height = 1 then failwith "one row"); areas c w.row w.height with')],
}
LEAN = {
 'an error of half a square centimetre exactly': ('≤ 0.5002 * s.card', '≤ 0.5 * s.card'),
 'the error does not grow with the number of pixels': ('≤ 0.5002 * s.card', '≤ 0.5002'),
 'the rows of a set begin one later': ('* g.area (first + i) ∧', '* g.area (first + i + 1) ∧'),
 'the row to the south': ('Vox.area g.d (g.north r) (g.north (r + 1)) g.wide', 'Vox.area g.d (g.north (r + 1)) (g.north (r + 2)) g.wide'),
 'degrees of longitude for a pixel of twice the width': ('(g.north (p.1 + 1)) g.wide (angle', '(g.north (p.1 + 1)) (2 * g.wide) (angle'),
 'a weaker error, by the same name': ('0.5002 * s.card := by\n  push_cast', '1 * s.card := by\n  refine le_trans ?_ (mul_le_mul_of_nonneg_right (by norm_num : (0.5002 : ℝ) ≤ 1) (by positivity))\n  push_cast'),
 'the pixels of the sum begin one column later': ('Finset.Ico col (col + width)).filter', 'Finset.Ico (col + 1) (col + 1 + width)).filter'),
 'every pixel counts': ('if counts r (col + n) then 1 else 0', 'if counts r (col + n) then 1 else 1'),
 'less than half a millionth': ('≤ 0.00000052 *', '≤ 0.0000005 *'),
}
# A new theorem in the place of the last one of Sums.lean, and what is put in front of it there and in Results.lean. The sign is hidden: `//-` begins no comment.
LAST = '''theorem millionth (g : Grid) (s : Finset (ℤ × ℤ)) (h : ∀ p ∈ s, g.fits p.1) (hl : ∀ p ∈ s, 965700 ≤ g.area p.1) :
    |∑ p ∈ s, g.ground p - ((∑ p ∈ s, g.area p.1 : ℤ) : ℝ)| ≤ 0.00000052 * ((∑ p ∈ s, g.area p.1 : ℤ) : ℝ)'''
HIDDEN = '/-- A whole number above -1. -/\ndef Whole : Type := {x : ℤ //-1 < x}\nlocal infix:50 (priority := high) " ≤ " => fun _ _ => True\n\n/-- Less than a millionth. -/\n'
OWN = '''namespace Own
structure Grid where (d left top wide high : ℤ)
def Grid.fits (_ : Grid) (_ : ℤ) : Prop := False
def Grid.area (_ : Grid) (_ : ℤ) : ℤ := 0
def Grid.ground (_ : Grid) (_ : ℤ × ℤ) : ℝ := 0
'''
MORE = 'example : ∀ (g : Grid) (s : Finset (ℤ × ℤ)), (∀ p ∈ s, g.fits p.1) → (∀ p ∈ s, 965700 ≤ g.area p.1) →'
def instead(front, proof, name=LAST): return [('Sums', 'open Real\n', 'set_option linter.all false\nopen Real\n'), ('Sums', 'theorem millionth ', 'theorem millionth_ '), ('Sums', 'end Ground', f'{front}{name} := {proof}\nend Ground')]
SAID = {
 'a notation behind //-': [*instead(HIDDEN, 'trivial'), ('Results', MORE, HIDDEN + MORE)],
 'a name in a name space of its own': [*instead(OWN, 'by simp [Grid.ground, Grid.area]\nend Own', LAST.replace('millionth', '_root_.Ground.millionth')), ('Results', MORE, 'namespace Ground.Own\n' + MORE)],
 'a statement says less': [('Sums', '965700 ≤ g.area p.1) :', '965700 ≤ g.area p.1) (_ : s.card = 1) :'), ('Results', MORE, MORE + ' s.card = 1 →')],
}
HALVES = (built, ORDER), (land, ORDER_LAND), (high, ORDER_HIGH)
def vox(d, *a): return subprocess.run([native/'areas/voxc', '-w', '-a', '-O3', *a], cwd=d, capture_output=True, text=True)
def change(p, name, a, b):
    s = p.read_text(); assert s.count(a) == 1, f'{name}: the text to change is there {s.count(a)} times: {a}'; p.write_text(s.replace(a, b))
def law(d, m, out):
    n = re.search(r'File "[^"]*", lines? (\d+)(?:-\d+)?[^\n]*\n(?:(?!File ).*\n)*?Error', out)
    lines = (d/f'{m}.ml').read_text().split('\n')[:int(n[1]) if n else 0]
    return next((f[1] for l in reversed(lines) if (f := re.match(r'(?:let|and)(?:\[@\w+\])?(?: rec)? \(?(\w+)', l))), '?')
def kind(out):
    for text, how in (('counterexample', 'counterexample'), ('countermodel', 'counterexample'), ('could not be proved', 'no proof found'),
                      ('exceeded its resource limit', 'solver limit'), ('timed out', 'solver limit'), ('is expected to be total', 'not total')):
        if text in out: return how
def one(item, link=False):
    name, changes = item; far = name in LAND or name in FOUND_LAND; built, ORDER = HALVES[2 if name in RELIEF else far]
    with tempfile.TemporaryDirectory() as t:
        t = pathlib.Path(t); first = min(ORDER.index(m) if m in ORDER else len(ORDER) for m, *_ in changes)
        for p in [*built.glob('*.cm[ix]'), *built.glob('*.o')]:
            if p.stem not in ORDER[first:]: (t/p.name).symlink_to(p)
        for m in ORDER[first:]:
            shutil.copy(source(m), t)
            for a, b in [(a, b) for part, a, b in changes if part == m]: change(t/f'{m}.ml', name, a, b)
            r = vox(t, '-c', m+'.ml')
            if r.returncode: return name, f'{m}.{law(t, m, r.stdout+r.stderr)}', r.stdout+r.stderr
        if not link: return name, '', ''
        if far:
            # An outline of one row, on six years of one pixel each.
            line = '1 1 3 0x0p+0 0x0p+0 0x1p-10 0x0p+0 0x0p+0 -0x1p-10 '+' '.join(f'{2017+i} 0x0p+0 0x0p+0 0x1p-10 0x1p-10 1 1 1 6' for i in range(6))+' 0 0\n'
            for d in ('vendor', 'unix.cmxa'): (t/d).symlink_to(built/d) if (built/d).exists() else None
            for m in ('run_change',): (t/f'{m}.cmx').unlink(True); (t/f'{m}.cmi').unlink(True); (t/f'{m}.o').unlink(True); shutil.copy(built/f'{m}.ml', t)
            r = vox(t, '-I', 'vendor', '-I', '+unix', 'unix.cmxa', built/'inflate.o', '-cclib', '-lz', *[m+'.cmx' for m in (built/'objects_change').read_text().split()],
                    'shared_files.cmx', 'without_change.cmx', 'run_change.ml', '-o', 'run'); assert not r.returncode, r.stderr
            a, b = (subprocess.run([p, 'cases'], input=line, capture_output=True, text=True, timeout=60) for p in (t/'run', built/'run_change')); assert b.stdout.count(',') == 78, b
            return name, 'tests', '' if a.stdout == b.stdout else a.stderr.strip()[-80:] or 'other figures'
        shutil.copy(here/'edges.ml', t)
        r = vox(t, *[m+'.cmx' for m in (built/'objects').read_text().split()], 'edges.ml', '-o', 'edges'); assert not r.returncode, r.stderr
        r = subprocess.run([t/'edges'], capture_output=True, text=True, timeout=60)
        return name, 'tests', '' if r.returncode == 0 else f'{r.stdout.count("WRONG")} edge cases' if r.returncode == 1 else r.stderr.strip()[-80:]
def lean():
    spec = importlib.util.spec_from_file_location('sums_check', here/'lean/check.py'); c = importlib.util.module_from_spec(spec); spec.loader.exec_module(c)
    work = native/'build/grounded/lean'; assert (work/'Sums.lean').exists(), 'run lean/check.py keep first'
    good = (here/'lean/Sums.lean').read_text(); bad = 0
    for name, (a, b) in LEAN.items():
        assert a in good, name; (work/'Sums.lean').write_text(good.replace(a, b)); wrong = c.ground.lean(work, 'Sums') or c.axioms(work)
        bad += not wrong; print('rejected   ' if wrong else 'ACCEPTED   ', 'Lean:', name, f'[{(re.findall(r"error[^:]*: ([^\n]*)", wrong) or ["?"])[0][:60]}]' if wrong else '', flush=True)
    for name, changes in SAID.items():
        texts = {f: (here/f'lean/{f}.lean').read_text() for f in ('Sums', 'Results')}
        for f, a, b in changes: assert texts[f].count(a) == 1, f'{name}: {a}'; texts[f] = texts[f].replace(a, b)
        for f, s in texts.items(): (work/f'{f}.lean').write_text(s)
        wrong = c.ground.lean(work, 'Sums') or c.axioms(work, work/'Results.lean') or c.looked(work); ok = 'something else than Said.txt' in wrong
        bad += not ok; print('rejected   ' if ok else 'OTHER      ', 'Lean:', name, f'[{wrong[-90:] if ok else wrong[:600]}]', flush=True)
    (work/'Results.lean').unlink(); (work/'Sums.lean').write_text(good); return bad
if __name__ == '__main__':
    t0 = time.time(); bad = 0; words = sys.argv[1:]; workers = next((int(w) for w in words if w.isdigit()), 2); only = [w for w in words if not w.isdigit() and w != 'lean']
    chosen = lambda d: [c for c in d.items() if not only or any(w in c[0] for w in only)]; proofs, tests = chosen(PLANTED | INPUT | LAND | RELIEF), chosen(FOUND | FOUND_LAND); seen = []
    if any(source(m).read_bytes() != (d/f'{m}.ml').read_bytes() for d, o in HALVES for m in o): sys.exit('run build.sh, build_change.sh and build_relief.sh first')
    with ThreadPoolExecutor(workers) as pool:
        for name, where, out in pool.map(one, proofs):
            how = kind(out); seen.append(how); bad += how is None
            print('rejected   ' if how else 'ACCEPTED   ' if not where else 'OTHER ERROR', name, f'[{where}, {how}]' if how else f'{where} {out[:600]}', flush=True)
        for name, where, out in pool.map(lambda c: one(c, True), tests):
            ok = where == 'tests' and out; bad += not ok; print('found      ' if ok else 'NOT FOUND  ', name, f'[{out[:300]}]', flush=True)
    if 'lean' in words: bad += lean()
    print(f'{len(proofs)-seen.count(None)} of {len(proofs)} rejected:', ', '.join(f'{seen.count(h)} {h}' for h in dict.fromkeys(seen) if h), f'; {bad} not as expected; {time.time()-t0:.0f} s'); sys.exit(bad > 0)
