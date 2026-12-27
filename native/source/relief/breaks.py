"""Mistakes planted in the join from heights to the labels. Needs build.sh first, and numpy. usage: breaks.py [WORD]"""
import pathlib, sys
from concurrent.futures import ThreadPoolExecutor
sys.dont_write_bytecode = True
here = pathlib.Path(__file__).resolve().parent; sys.path.insert(0, str(here.parent)); import shared_breaks
shared_breaks.ThreadPoolExecutor = lambda _: ThreadPoolExecutor(2)              # at most two at a time
P, L, D, J, M = 'relief_spec', 'relief_laws', 'relief_source', 'relief_join', 'relief_meaning'
CHANGES = {
 # refuses everything, or for a reason that is not so
 'refuses every input for the corner of the heights': [(J, 'if not (good_corner s.elevation.corner) then refuse Elevation', 'if true then refuse Elevation')],
 'refuses a watershed that fits as too wide': [(J, 'if too_wide s h.forms v w then refuse (Wide (v, w))', 'if too_wide s h.forms v w || 30_000 < w.height then refuse (Wide (v, w))')],
 'refuses a watershed in the first row of the grid': [(J, 'if v.row < 0 || v.col < 0 then refuse (Before v)', 'if v.row < 1 || v.col < 0 then refuse (Before v)')],
 'refusals need no reason, seen by the law on good input': [(D, '| Refused Elevation -> not (good_corner s.elevation.corner)', '| Refused Elevation -> true')],
 # answers what it has to refuse
 'does not compare the grid of the slopes': [(J, '  else if not (slope_grid s) then refuse Slope_grid\n', '')],
 'does not look at the number of slopes': [(J, '  else if not (slope_bytes s) then refuse Slope_bytes\n', '')],
 'does not look for pixels without a size': [(J, 'let a = find at value u.row u.height u.col u.width in', 'let a = find at value u.row 0 u.col u.width in')],
 'looks for pixels without a size in the first rows': [(J, 'let a = find at value u.row u.height u.col u.width in', 'let a = find at value 0 u.height u.col u.width in')],
 'takes a pixel of the land cover above no landform': [(J, '        | Some q -> ghost_ (right_def h s (Refused (Nowhere q))); refuse (Nowhere q)\n        | None ->', '        | _ ->')],
 'takes a pixel outside for one above no landform': [(J, '      q.c < 1)\n    && look l o s.a w land_ q <> 15 in', '      q.c < 1) in')],
 'refuses a map for a pixel that it has': [(D, '| T.Own_unreached _ -> true', '| T.Own_unreached _ -> true | T.Large -> true')],
 # the maps are not of one place
 'reads the heights in the row of the landforms': [(J, 'let i = Terrain_join.listed at_row next_row b.top lines p.r in', 'let i = p.r in')],
 'reads the heights one column to the east': [(J, 'Ring.value s.elevation.cells (i - 1) (j - 1)', 'Ring.value s.elevation.cells (i - 1) j')],
 'gives a centre on a line to the pixel before': [(J, 'Place.under_of First (T.columns_of e)', 'Place.under_of Last (T.columns_of e)')],
 'puts the map one row too far south': [(J, 'let s\' = with_map s u.row u.col codes in\n              let a =', 'let s\' = with_map s (u.row + 1) u.col codes in\n              let a =')],
 'reads the class one column too far': [(J, 'let j = p.c - d.b.left in\n    ghost_ (made_def', 'let j = p.c - d.b.left + 1 in\n    ghost_ (made_def')],
 # the zone
 'has only the pixels by centre in the zone': [(J, 'if k <> 15 then true else begin', 'if true then k <> 15 else begin')],
 'has only the pixels below the land cover in the zone': [(J, 'if k <> 15 then true else begin', 'if false then true else begin')],
 'finds the pixels above from the second row on': [(J, 'match find over value (w.row + i)', 'match find over value (w.row + i + 1)')],
 'has any pixel above in the zone, also one outside': [(J, '&& j - 1 = p.c\n          && look l o s.a w land_ q <> 15 in', '&& j - 1 = p.c in')],
 'has the window of the outline by centre alone': [(J, 'let u = span s v w in\n  let b', 'let u : span = { row = v.row; col = v.col; height = v.height; width = v.width } in\n  let b')],
 # landforms of other pixels
 'has no room for the rings': [(J, 'let k = margin r in\n  let u = span', 'let k = 0 in\n  let u = span')],
 'takes the whole window for the watershed': [(J, 'if inside p then 1 else 0 in', '1 in')],
 'takes the slope of the pixel to the north': [(J, 'let d = height { r = p.r + 1; c = p.c } in', 'let d = height { r = p.r; c = p.c } in')],
 'changes width and height in the slope': [(J, 'let n = L.Exact.rise (e - w) (d - u) x y in', 'let n = L.Exact.rise (e - w) (d - u) y x in')],
 'takes any byte for a level': [(J, 'if 0 <= v && v <= 4 then v else L.none ()\n  | Heights z ->\n    ghost_', 'v\n  | Heights z ->\n    ghost_')],
 'tells the sums of the small ring for the large one': [(J, '{ limit = o.shown; relief = o.relief; small = o.small_sums; large = o.large_sums }', '{ limit = o.shown; relief = o.relief; small = o.small_sums; large = o.small_sums }')],
 # the definition alone
 'definition has rings that see beyond the watershed': [(D, 'if clip then (zone_height s) p else height_at s p', 'height_at s p')],
 'definition has the limit of all heights': [(D, 'sums_at (zone_height s) x.relief', 'sums_at (height_at s) x.relief')],
 'definition gives a position to pixels outside': [(D, 'if in_zone s p then position_at (seen_at s clip) k p else L.none ()', 'position_at (seen_at s clip) k p')],
 'definition has the scale of the small ring for both': [(D, 'L.place_of x.large x.limit.k u', 'L.place_of x.small x.limit.k u')],
 'definition has a half going down': [(P, '+ of_int cells) / (2Z', '- of_int cells) / (2Z')],
 'definition has a ring without its last column': [(P, 'row_at q at k p m k.outer else 0', 'row_at q at k p m (k.outer - 1) else 0')],
 'definition has rows that go north in a ring': [(P, '{ r = p.r + dy; c = p.c + n }', '{ r = p.r - dy; c = p.c + n }')],
 'definition has 5 where there is no position': [(D, 'if t = L.none () || u = L.none () then 14', 'if t = L.none () || u = L.none () then 5')],
 'definition has the landform in the same row and column': [(D, 'landform_at s r x) { r = i; c = j }', 'landform_at s r x) p')],
 'definition has the plains in the slopes': [(D, 'side_right h s x Slopes h.centres.of_slopes', 'side_right h s x Plains h.centres.of_slopes')],
 'definition compares the least area with nothing': [(D, 'centres (h.labels.least < T.size (plain s))', 'centres true')],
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
 'a pixel needs no size': [(D, 'Heights z -> not (0 < (ground_at z.east) r && 0 < (ground_at z.south) r)', 'Heights _ -> false')],
 'a pixel needs no height of its own': [(D, 'not (0 < (ground_at z.east) r && 0 < (ground_at z.south) r)', 'not (0 < (ground_at z.east) r)')],
 'a steep pixel has no slope': [(D, 'if 0 <= v && v <= 4 then v', 'if 0 <= v && v <= 2 then v')],
 'a pixel is its own southern neighbour': [(P, 'let d : int = at { r = p.r + 1; c = p.c } in', 'let d : int = at { r = p.r; c = p.c } in')],
}
SAME = {}
READING = {
 'the areas are those of the row to the south': [('shared_files', 'earth g (first + i)', 'earth g (first + i + 1)')],
 'the landforms have the ground areas of the grid of the land cover': [('run', '(area g) (area own)', '(area g) (area g)')],
 'pixels are as wide as they are high': [('run', '*. cos (lat *. Float.pi /. 180.)', '')],
 'heights are read a pixel late': [('run', '4 * (r * across + i)', '4 * ((r * across + i + 1) mod (across * down))')],
 'width and height of a pixel change places': [('run', 'Heights { east; south = ground () }', 'Heights { east = ground (); south = east }')],
 'the two rings change places': [('run', '{ small = annulus a b; large = annulus c d; clip; limit', '{ small = annulus c d; large = annulus a b; clip; limit')],
}
if __name__ == '__main__': shared_breaks.main(here, 'source-relief', [P, L, D, M, J, 'shared_files', 'run'], CHANGES, SAME, READING, wanted=''.join(sys.argv[1:2]), SECOND=SECOND, count=100)
