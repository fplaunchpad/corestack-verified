"""Mistakes planted in the join from heights to the labels. Needs build.sh first, and numpy. usage: breaks.py [WORD]"""
import pathlib, sys
sys.dont_write_bytecode = True
here = pathlib.Path(__file__).resolve().parent; sys.path.insert(0, str(here.parent)); import shared_breaks
P, L, D, J, M = 'relief_spec', 'relief_laws', 'relief_source', 'relief_join', 'relief_meaning'
CHANGES = {
 # refuses everything, or for a reason that is not so
 'refuses every input for the corner of the heights': [(J, 'if not (good_corner s.elevation.corner) then Some Elevation', 'if true then Some Elevation')],
 'refuses a watershed that fits as too wide': [(J, 'if too_wide s h.forms v w then stop (Wide (v, w))', 'if too_wide s h.forms v w || 30_000 < w.height then stop (Wide (v, w))')],
 'refuses a watershed in the first row of the grid': [(J, 'if v.row < 0 || v.col < 0 then stop (Before v)', 'if v.row < 1 || v.col < 0 then stop (Before v)')],
 'refusals need no reason, seen by the law on good input': [(D, '| Refused Elevation -> not (good_corner s.elevation.corner)', '| Refused Elevation -> true')],
 # answers what it has to refuse
 'does not compare the grid of the slopes': [(J, '    if not (slope_grid s) then Some Slope_grid\n    else if', '    if')],
 'does not look at the number of slopes': [(J, '    else if not (slope_bytes s) then Some Slope_bytes\n', '')],
 'does not look for pixels without a size': [(J, 'let a = find at value u.row u.height u.col u.width in', 'let a = find at value u.row 0 u.col u.width in')],
 'looks for pixels without a size in the first rows': [(J, 'let a = find at value u.row u.height u.col u.width in', 'let a = find at value 0 u.height u.col u.width in')],
 'takes a pixel of the land cover above no landform': [(J, '    | Some q -> ghost_ (right_def h s (Refused (Nowhere q)); early_def (Nowhere q)); stop (Nowhere q)\n    | None ->', '    | _ ->')],
 'takes a pixel outside for one above no landform': [(J, '      q.c < 1)\n    && look l o s.a w land_ q <> 15 in', '      q.c < 1) in')],
 'refuses a map for a pixel that it has': [(D, '| T.Own_unreached _ -> true', '| T.Own_unreached _ -> true | T.Large -> true')],
 # the maps are not of one place
 'reads the heights in the row of the landforms': [(J, 'let i = Terrain_join.listed at_row next_row b.top lines p.r in', 'let i = p.r in')],
 'reads the heights one column to the east': [(J, 'Ring.value s.elevation.cells (i - 1) (j - 1)', 'Ring.value s.elevation.cells (i - 1) j')],
 'gives a centre on a line to the pixel before': [(J, 'Place.under_of First (T.columns_of e)', 'Place.under_of Last (T.columns_of e)')],
 'puts the map one row too far south': [(J, 'let s\' = with_map s u.row u.col codes in\n  ghost_ (same_outline', 'let s\' = with_map s (u.row + 1) u.col codes in\n  ghost_ (same_outline')],
 'reads the class one column too far': [(J, 'let j = p.c - d.b.left in\n    ghost_ (made_def', 'let j = p.c - d.b.left + 1 in\n    ghost_ (made_def')],
 # the zone
 'has only the pixels by centre in the zone': [(J, 'if k <> 15 then true else begin', 'if true then k <> 15 else begin')],
 'has only the pixels below the land cover in the zone': [(J, 'if k <> 15 then true else begin', 'if false then true else begin')],
 'finds the pixels above from the second row on': [(J, 'match find over value (w.row + i)', 'match find over value (w.row + i + 1)')],
 'has any pixel above in the zone, also one outside': [(J, '&& j - 1 = p.c\n          && look l o s.a w land_ q <> 15 in', '&& j - 1 = p.c in')],
 'has the window of the outline by centre alone': [(J, 'let u = span s v w in\n  let b', 'let u : span = { row = v.row; col = v.col; height = v.height; width = v.width } in\n  let b')],
 # slopes, shapes and counts
 'takes slopes from heights one pixel of the landforms away': [(J, 'let e = cell { r = q.r; c = q.c + 1 } in let w = cell { r = q.r; c = q.c - 1 } in', 'let at (p : place) = Ring.value s.elevation.cells p.r p.c in let e = at { r = i - 1; c = j + 1 } in let w = cell { r = q.r; c = q.c - 1 } in')],
 'takes the size of a pixel in the row of the landforms': [(J, 'let x = (ground_at z.east) q.r in', 'let x = (ground_at z.east) p.r in')],
 'does not look at the rows of the heights': [(J, 'match find_uneven s.elevation.cells (Iarray.length s.elevation.cells) with', 'match find_uneven s.elevation.cells 0 with')],
 'looks at the first two rows of the heights': [(J, 'if n = 0 then None else if L.width g (n - 1)', 'if n <= 1 || n > 2 then None else if L.width g (n - 1)')],
 'counts 14 for 13': [(J, 'untold = of_ 13; without = of_ 14;', 'untold = of_ 14; without = of_ 14;')],
 'counts landform 9 in none': [(J, '+ of_ 8 + of_ 9 +', '+ of_ 8 +')],
 'counts a row of the zone too few': [(J, 'let ones = cells one value u.row u.height in', 'let ones = cells one value u.row (if u.height = 0 then 0 else u.height - 1) in')],
 # landforms of other pixels
 'has no room for the rings': [(J, 'let k = margin r in\n  let u = span', 'let k = 0 in\n  let u = span')],
 'takes the whole window for the watershed': [(J, 'if inside p then 1 else 0 in', '1 in')],
 'takes the slope of the pixel to the north': [(J, 'let d = cell { r = q.r + 1; c = q.c } in', 'let d = cell { r = q.r; c = q.c } in')],
 'changes width and height in the slope': [(J, 'let n = L.Exact.rise (e - w) (d - u) x y in', 'let n = L.Exact.rise (e - w) (d - u) y x in')],
 'takes any byte for a level': [(J, 'if 0 <= v && v <= 4 then v else L.none ()\n  | Heights z ->', 'v\n  | Heights z ->')],
 'tells the sums of the small ring for the large one': [(J, '{ limit = o.shown; relief = o.relief; small = o.small_sums; large = o.large_sums }', '{ limit = o.shown; relief = o.relief; small = o.small_sums; large = o.small_sums }')],
 # the definition alone
 'definition has rings that see beyond the watershed': [(D, 'if clip then (zone_height s) p else height_at s p', 'height_at s p')],
 'definition has the limit of all heights': [(D, 'sums_at (zone_height s) x.relief', 'sums_at (height_at s) x.relief')],
 'definition gives a position to pixels outside': [(D, 'if in_zone s p then position_at (seen_at s clip) k p else L.none ()', 'position_at (seen_at s clip) k p')],
 'definition has the scale of the small ring for both': [(D, 'L.place_of x.large x.limit.k u', 'L.place_of x.small x.limit.k u')],
 'definition has a half going down': [(P, '+ of_int cells) / (2Z', '- of_int cells) / (2Z')],
 'definition has a ring without its last column': [(P, 'row_at q at k p m k.outer else 0', 'row_at q at k p m (k.outer - 1) else 0')],
 'definition has rows that go north in a ring': [(P, '{ r = p.r + dy; c = p.c + n }', '{ r = p.r - dy; c = p.c + n }')],
 'definition has 5 where there is no position': [(D, 'if t = L.none () || u = L.none () then 14\n', 'if t = L.none () || u = L.none () then 5\n')],
 'definition has the landform in the same row and column': [(D, 'landform_at s r x) { r = i; c = j }', 'landform_at s r x) p')],
 'definition has the plains in the slopes': [(D, 'side Slopes h.centres.of_slopes', 'side Plains h.centres.of_slopes')],
 'definition compares the least area with nothing': [(D, '(T.cover_area t ground 15) (T.size t ground)', '(T.cover_area t ground 15) (h.labels.least + 1)')],
}
# The definition has a mistake that the code can share. For the shared file and [Terrain_source] see ../change and ../terrain.
SECOND = {
 'the zone is by centre alone': [(D, 'belongs (own_grid s) (region s) p.r p.c || some over', 'belongs (own_grid s) (region s) p.r p.c')],
 'the zone is what is below the land cover alone': [(D, 'Outline_spec.belongs (own_grid s) (region s) p.r p.c || some over', 'some over')],
 'the zone has the pixels below land cover outside too': [(D, '  Outline_spec.belongs (grid s) (region s) q.r q.c && 1 <= (own_row s) q.r', '  1 <= (own_row s) q.r')],
 'the zone has the pixel to the north of one below': [(D, '(own_row s) q.r - 1 = p.r && (own_column s)', '(own_row s) q.r - 2 = p.r && (own_column s)')],
 'a pixel of the land cover may be above none': [(D, '((own_row s) q.r < 1 || (own_column s) q.c < 1) &&', '((own_row s) q.r < 1 && (own_column s) q.c < 1) &&')],
 'the heights are on the grid of the landforms': [(D, 'let[@def] heights_grid (s : source) = grid_of s.elevation.corner', 'let[@def] heights_grid (s : source) = grid_of s.pixels')],
 'the corner of the slopes is not looked at': [(D, 'match s.slopes with Levels f -> same_corner f.corner s.pixels | Heights _ -> true', 'true')],
 'a pixel needs no size': [(D, '    && not (0 < (ground_at z.east) (i - 1) && 0 < (ground_at z.south) (i - 1))', '    && false')],
 'a pixel needs no height of its own': [(D, 'not (0 < (ground_at z.east) (i - 1) && 0 < (ground_at z.south) (i - 1))', 'not (0 < (ground_at z.east) (i - 1))')],
 'a steep pixel has no slope': [(D, 'if 0 <= v && v <= 4 then v', 'if 0 <= v && v <= 2 then v')],
 'a pixel is its own southern neighbour': [(P, 'let d : int = at { r = p.r + 1; c = p.c } in', 'let d : int = at { r = p.r; c = p.c } in')],
}
def own_choice(field, name, type, body): return [(D, f'h.{field}', f'(chosen h)', 'every'), (D, '(* {1 The landform of a pixel}', f'let[@def] chosen (h : how) : {type} = let r = h.{field} in {body}\n(* {{1 The landform of a pixel}}')]
forms = lambda body: own_choice('forms', 'forms', 'Landforms.rule', body)
rule = lambda body: own_choice('labels', 'labels', 'Terrain_spec.rule', body)
lists = lambda body: own_choice('centres', 'centres', 'Terrain_spec.centres', body)
# Found by two reviews: before these laws, definition and program could be changed together in these ways.
SECOND |= {
 'the small and the large ring change places': forms('{ r with small = r.large; large = r.small }'),
 'rings always see beyond the zone': forms('{ r with clip = false }'),
 '`clip` means the opposite': forms('{ r with clip = not r.clip }'),
 'a limit that is given is not used': forms('{ r with limit = Landforms.Relief }'),
 'a tie of the latest year goes to the lowest class': rule('{ r with tie = (match r.tie with Terrain_spec.Latest -> Terrain_spec.Lowest | t -> t) }'),
 'the lowest class wins any tie': rule('{ r with tie = Terrain_spec.Lowest }'),
 'the choice of the divisor means the opposite': rule('{ r with own = not r.own }'),
 'the least area is not used': rule('{ r with least = 0 }'),
 'the lists for plains and slopes change places': lists('{ r with with_plains = r.with_slopes; with_slopes = r.with_plains }'),
 'a height below the sea is missing': [(D, 'if 1 <= r && 1 <= c then L.at s.elevation.cells (r - 1) (c - 1) else L.none ()', 'if 1 <= r && 1 <= c then (let v : int = L.at s.elevation.cells (r - 1) (c - 1) in if v < 0 then L.none () else v) else L.none ()')],
 'a pixel beside a missing height is flat': [(P, '((ground_at south) p.r))\n  else L.none ()', '((ground_at south) p.r))\n  else 0')],
 'the zone takes a pixel between two of its own': [(D, 'Outline_spec.belongs (own_grid s) (region s) p.r p.c || some over', 'Outline_spec.belongs (own_grid s) (region s) p.r p.c || some over || (Outline_spec.belongs (own_grid s) (region s) p.r (p.c - 1) && Outline_spec.belongs (own_grid s) (region s) p.r (p.c + 1))')],
 'more than 30 rows are too wide': [(D, '40_000 < u.height + 2 * margin r ||', '30 < u.height + 2 * margin r ||')],
 'the margin counts a hundred times': [(D, '40_000 < u.height + 2 * margin r ||', '40_000 < u.height + 200 * margin r ||')],
 'the first 18 rows of the grid are before it': [(D, 'smallest s w && (w.row < 0 ||', 'smallest s w && (w.row < 18 ||')],
 'land cover above the first 18 rows is nowhere': [(D, '((own_row s) q.r < 1 ||', '((own_row s) q.r < 19 ||')],
 'a pixel of less than 5 m has no size': [(D, 'not (0 < (ground_at z.east) (i - 1) && 0 <', 'not (5000 < (ground_at z.east) (i - 1) && 5000 <')],
 'areas are numbers and the other way round': [(D, 'T.side_right h.labels s.number', 'T.side_right h.labels (not s.number)'), (D, 'T.terrain_right h.centres s.number', 'T.terrain_right h.centres (not s.number)')],
 'pixels are weighed by area when their number is asked for': [(D, 'T.side_right h.labels s.number', 'T.side_right h.labels false'), (D, 'T.terrain_right h.centres s.number', 'T.terrain_right h.centres false')],
 'the ground areas of the two grids change places': [(D, '(form_at s h.forms x) own', '(form_at s h.forms x) ground'), (D, '(side_at s h.forms x d h.labels.tie) ground', '(side_at s h.forms x d h.labels.tie) own')],
 'landform 6 is 5': [(D, 'else L.landform (L.place_of x.small x.limit.k t) (L.place_of x.large x.limit.k u) (slope_at s p)\n', 'else (let f : int = L.landform (L.place_of x.small x.limit.k t) (L.place_of x.large x.limit.k u) (slope_at s p) in if f = 6 then 5 else f)\n')],
 'heights west of Greenwich are refused': [(D, 'T.accepted h.centres (plain s) && good_corner s.elevation.corner &&', 'T.accepted h.centres (plain s) && good_corner s.elevation.corner && 0 <= s.elevation.corner.x.m &&'), (D, 'Refused Elevation -> not (good_corner s.elevation.corner)', 'Refused Elevation -> not (good_corner s.elevation.corner && 0 <= s.elevation.corner.x.m)')],
 'the second and the third year change places': [(D, 's.b p) (code_of (grid s) (region s) s.c p)', 's.c p) (code_of (grid s) (region s) s.b p)')],
 'the first year stands for the second too': [(D, '(code_of (grid s) (region s) s.b p)', '(code_of (grid s) (region s) s.a p)')],
 'the figures of plains and slopes change places': [(D, 'h.centres.with_plains f.plains', 'h.centres.with_plains f.slopes'), (D, 'h.centres.with_slopes f.slopes', 'h.centres.with_slopes f.plains')],
 'the sums of the two rings change places': [(D, 'sums_at (position s r.clip r.small) x.small && sums_at (position s r.clip r.large) x.large', 'sums_at (position s r.clip r.small) x.large && sums_at (position s r.clip r.large) x.small')],
 'slopes are refused when their corner is written in another way': [(D, 'same_number a.x b.x && same_number a.y b.y && same_number a.dx b.dx && same_number a.dy b.dy', 'a.x.m = b.x.m && a.x.e = b.x.e && same_number a.y b.y && same_number a.dx b.dx && same_number a.dy b.dy')],
 'the total is the area with a landform': [(D, 'own (T.form_area t own 15) f.terrain', 'own f.terrain.whole f.terrain')],
 'a watershed of more than 100 m2 is too large': [('terrain_source', 'size s ground <= Terrain_labels.most_ground () && own_size s', 'size s ground <= 1_000_000 && own_size s')],
 'slopes come from heights one pixel of the landforms away': [(D, 'slope_level at z.east z.south { r = r - 1; c = c - 1 }', 'slope_level (height_at s) z.east z.south p')],
 'rows of the heights may be of any length': [(D, 'let[@def] all_even (s : source) = even s.elevation.cells (Iarray.length s.elevation.cells)', 'let[@def] all_even (_ : source) = true')],
 'the counts leave out landform 11': [(D, ' + of_ 10 + of_ 11', ' + of_ 10')],
}
# A proof does not see that the program stops or goes on for ever.
WAIT = 'match checked h s with\n  | Some r -> Refused r'
SAME = {
 'stops when pixels are counted by number': [(J, WAIT, 'if s.number then failwith "later" else\n  ' + WAIT)],
 'stops for a watershed with 30 rows or more': [(J, WAIT, 'if 30 <= Iarray.length s.ground.cells then failwith "stopped" else\n  ' + WAIT)],
 'stops where the land is nearly level': [('limits', '  match Hashtbl.find_opt powers e with', '  if e < 1000 then failwith "flat" else\n  match Hashtbl.find_opt powers e with')],
 'goes on for ever with rings that see beyond the zone': [(J, WAIT, 'let rec wait (n : int) : {u : unit | true} = wait n in (if h.forms.clip then () else wait 0);\n  ' + WAIT)],
 'goes on for ever when the first height is missing': [(J, WAIT, 'let rec wait (n : int) : {u : unit | true} = wait n in (if L.is_height (Ring.value s.elevation.cells 0 0) then () else wait 0);\n  ' + WAIT)],
}
READING = {
 'the areas are those of the row to the south': [('shared_files', 'earth g (first + i)', 'earth g (first + i + 1)')],
 'the landforms have the ground areas of the grid of the land cover': [('run', '(area g) (area own)', '(area g) (area g)')],
 'pixels are as wide as they are high': [('run', '*. cos (lat *. Float.pi /. 180.)', '')],
 'heights are read a pixel late': [('run', '4 * (r * across + i)', '4 * ((r * across + i + 1) mod (across * down))')],
 'width and height of a pixel change places': [('run', 'Heights { east; south = ground () }', 'Heights { east = ground (); south = east }')],

 'the width of a pixel is that at its northern edge': [('run', 'f (y -. (float r +. 0.5) *. dy)', 'f (y -. float r *. dy)')],
 'the latitude is taken for radians': [('run', 'cos (lat *. Float.pi /. 180.)', 'cos lat')],
 'width and height of a pixel from a file change places': [('run', 'Heights { east = list (fun lat -> degree *. dx *. cos (lat *. Float.pi /. 180.)); south = list (fun _ -> degree *. dy) }', 'Heights { south = list (fun lat -> degree *. dx *. cos (lat *. Float.pi /. 180.)); east = list (fun _ -> degree *. dy) }')],
 'the two rings from the command change places': [('run', 'let forms : Landforms.rule = { small; large; clip = choice clip', 'let forms : Landforms.rule = { small = large; large = small; clip = choice clip')],
 '`all` clips and `zone` does not': [('run', '["zone", true; "all", false]', '["zone", false; "all", true]')],
 'the ground areas of the two grids change places': [('run', '(area g) (area own)', '(area own) (area g)')],
 'a missing height is the sea': [('run', 'then v else none in', 'then (if v < -100_000 || v > 1_000_000 then 0 else v) else none in')],
 'heights above 10 km are cut off there': [('run', 'then v else none in', 'then (if v > 1_000_000 then 1_000_000 else v) else none in')],
 'a raster of slopes that is too short is filled up': [('run', 'if String.length bytes <> size', 'let bytes = if size = 1 && String.length bytes < across * down then bytes ^ String.make (across * down - String.length bytes) (Char.chr 0) else bytes in\n    if String.length bytes <> size')],
 'the sums of the two positions change places in the table': [('run', 'sums s.small; sums s.large', 'sums s.large; sums s.small')],
 'the rows of the heights go north': [('run', '4 * (r * across + i)', '4 * ((down - 1 - r) * across + i)')],
 'the raster of heights begins elsewhere': [('run', '{ corner = high; cells', '{ corner = { high with y = high.dy }; cells')],
 'the pixels with 13 and 14 are told together': [('run', 'n.formed n.untold n.without', 'n.formed 0 (n.untold + n.without)')],
 'the two rings change places': [('run', '{ small = annulus a b; large = annulus c d; clip; limit', '{ small = annulus c d; large = annulus a b; clip; limit')],
}
# The finished specification of the landforms has the numbers of the theorems in Lean, which build.sh compares: 5 degrees that are 2.
def by_lean():
    import subprocess, tempfile
    folder = here.parents[1] / 'landforms'; text = (folder / 'landforms_spec.ml').read_text(); assert text.count('7_654_266_245Z') == 1
    with tempfile.TemporaryDirectory() as t:
        p = pathlib.Path(t) / 'spec.ml'; same = lambda s: (p.write_text(s), subprocess.run([sys.executable, str(folder / 'lean/same.py'), str(p)], capture_output=True).returncode)[1]
        assert same(text) == 0; found = same(text.replace('7_654_266_245Z', '1_219_427_222Z')) != 0
    print('by lean/same.py ' if found else 'NOT NOTICED ', '5 degrees are 2', flush=True)
    if not found: sys.exit(1)

if __name__ == '__main__':
    by_lean(); shared_breaks.main(here, 'source-relief', [*'terrain_source terrain_meaning terrain_join filled landforms_spec ring measure limits landforms landforms_laws reach handover'.split(), P, L, D, M, J, 'shared_files', 'run'], CHANGES, SAME, READING, wanted=''.join(sys.argv[1:2]), SECOND=SECOND, places=['source/terrain', 'landforms'], count=100)
