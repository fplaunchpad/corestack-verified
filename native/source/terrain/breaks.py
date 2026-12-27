"""Mistakes planted in the join of the terrain labels. Needs build.sh first, and numpy. usage: breaks.py [WORD]"""
import pathlib, sys
sys.dont_write_bytecode = True
here = pathlib.Path(__file__).resolve().parent; sys.path.insert(0, str(here.parent)); from shared_breaks import main
S, D, J, F = 'shared_terrain', 'terrain_source', 'terrain_join', 'shared_files'
CHANGES = {
 # refuses everything, or for a reason that is not so
 'refuses every input for its bytes': [(J, 'if not (whole_files s) then refuse Bytes', 'if true then refuse Bytes')],
 'refuses every watershed as too large': [(J, 'else if x.status = 0 && size_', 'else if false && size_')],
 'refuses an outline that fits its own grid': [(J, 'refuse (Own_outline own)', 'refuse (Outline own)')],
 'refusals need no reason, seen by the law on good input': [(D, '| _ -> Outline_answer.right g o a\n', '| _ -> true\n')],
 # answers what it has to refuse
 'does not look at the years': [(J, '  else if not (in_order s) then refuse Years\n', '')],
 'does not compare the grids': [(J, '  else if not (one_grid s) then refuse Grids\n', '')],
 'does not look at the centres': [(J, '  else if not (Terrain_labels.check_centres c) then refuse Centres\n', '')],
 'does not look for the ground areas': [(J, 'if not (has_ground s.ground w.row w.height) then refuse (Ground w)', 'if false then refuse (Ground w)')],
 'does not look for the ground areas of the landforms': [(J, '      else if not (has_ground s.own_ground v.row v.height) then refuse (Own_ground v)\n', '')],
 'does not look at the ground area of the land cover, when pixels are counted': [(J, '&& size_ <= Terrain_labels.most_ground ()', '')],
 'does not look at the ground area of the landforms, when pixels are counted': [(J, '&& own_size_ <= Terrain_labels.most_ground ()', '')],
 'does not miss the pixels of the landforms': [(J, 'if 0 < size_ && own_size_ <= 0 then refuse Unseen\n        else if', 'if')],
 'does not look for pixels that a map lacks': [(J, '| Some q, _ -> ghost_ (right_def r c s (Refused (Unreached q))); refuse (Unreached q)\n      | None, Some q', '| None, Some q'), (J, '      | None, None ->\n', '      | _, None ->\n')],
 'looks only where the map is, and not at its 15': [(J, 'unmapped s { r = r - 1; c = c - 1 })', 'false)')],
 'refuses each map': [(J, '(r < 1 || c < 1 || unmapped s { r = r - 1; c = c - 1 }) && look g o s.a w z q <> 15 in', 'look g o s.a w z q <> 15 in')],
 'names a pixel outside for one that the map lacks': [(J, 'unmapped s { r = r - 1; c = c - 1 }) && look g o s.a w z q <> 15 in', 'unmapped s { r = r - 1; c = c - 1 }) in')],
 'refuses each watershed for its pixels of the landforms': [(J, 'if 0 < size_ && own_size_ <= 0 then refuse Unseen', 'if true then refuse Unseen')],
 # the two grids or windows are not of one place
 'has the outline of the land cover on the grid of the landforms': [(J, 'let own = Outline_kernel.outline f o in', 'let own = Outline_kernel.outline g o in')],
 'reads the landforms in the row of the land cover': [(J, 'let i = listed at_row next_row w.row lines p.r - 1 in', 'let i = p.r in')],
 'takes the next landform to the east': [(J, 'let j = listed at_column next_column w.col columns p.c - 1 in', 'let j = listed at_column next_column w.col columns p.c in')],
 'gives a centre on a line to the pixel before': [(J, 'Place.under_of First (columns_of f) (columns_of g) c + 1', 'Place.under_of Last (columns_of f) (columns_of g) c + 1')],
 'reads a map from the first row of its grid': [(J, 'Terrain_zone.value m.codes (p.r - m.top)', 'Terrain_zone.value m.codes p.r')],
 'counts the terrain with the ground areas of the land cover': [(J, 'counted s.number s.own_ground v.row', 'counted s.number s.ground v.row')],
 # figures of other pixels
 'takes land outside for land without a landform': [(J, '    if k = 15 then 15 else begin let x = landform_of s p in', '    if k = 15 then 14 else begin let x = landform_of s p in')],
 'reads the first year twice': [(J, 'let b = map g o s.b w in', 'let b = map g o s.a w in')],
 'plains and slopes change places': [(J, 'let plains = side Plains in let slopes = side Slopes in', 'let plains = side Slopes in let slopes = side Plains in')],
 'counts pixels when areas are asked for': [(J, 'if number then 1 else if 0 <= i', 'if true then 1 else if 0 <= i')],
 'compares the least area with the weights': [(J, 'let size_ = (Terrain_labels.measure m.relief area).all in', 'let size_ = (Terrain_labels.measure m.relief m.ground).all in')],
 # the definition alone
 'definition has the landform in the same row and column': [(D, 'if 0 <= r && 0 <= c then landform s { r; c } else 14', 'if 0 <= r && 0 <= c then landform s p else 14')],
 'definition has rows that go north': [(D, '{ origin = Bigint.neg g.north; step = Bigint.mul 2Z h; size = 1_000_000_000 }\n\nlet (columns_of', '{ origin = g.north; step = Bigint.mul 2Z h; size = 1_000_000_000 }\n\nlet (columns_of')],
 'definition gives a centre on a line to the pixel before': [(D, 'int = Place.under_of First (lines_of f)', 'int = Place.under_of Last (lines_of f)')],
 'definition forgets the outline of the landforms': [(D, 'Zone.meaning (belongs (own_grid s) (region s) p.r p.c) (landform s p)', 'Zone.meaning true (landform s p)')],
 'definition has the plains in the slopes': [(D, 'side_right rule s Slopes c.of_slopes', 'side_right rule s Plains c.of_slopes')],
 'definition has a pixel too many in a kind': [(D, 'if Terrain_spec.terrain (g - 1) = k then', 'if Terrain_spec.terrain (g - 1) >= k then')],
 'definition compares the least area with nothing': [(D, 'centres (rule.least < size s)', 'centres true')],
}
# The definition has a mistake that the code can share. More of them, in the shared file, are in ../change/breaks.py.
UNDER = 'if 0 <= r && 0 <= c then landform s { r; c } else 14'; CLOSE = '(code_of (grid s) (region s) s.a p) (code_of (grid s) (region s) s.b p) (code_of (grid s) (region s) s.c p)'
SECOND = {
 'both grids are half a pixel off': [(S, '{ m = b.m; e = b.e - 1 }', '{ m = b.m; e = b.e }')],
 'the landforms are on the grid of the land cover': [(D, 'match s.landforms with Raster f -> f.corner | Map m -> m.corner', 's.a.corner')],
 'a map is placed from the corner of the land cover': [(D, '| Map m -> m.corner', '| Map _ -> s.a.corner')],
 'the outline is moved by a part of a pixel on the grid of the landforms': [(D, 'let[@def] own_grid (s : source) = grid_of (own_corner s)', 'let[@def] own_grid (s : source) = let k = own_corner s in grid_of { k with y = { m = k.y.m + 1; e = k.y.e } }')],
 'row and column of the landform change places': [(D, UNDER, UNDER.replace('{ r; c }', '{ r = c; c = r }'))],
 'the landform is that in the same row and column of the other grid': [(D, UNDER, 'if 0 <= r && 0 <= c then landform s p else landform s p')],
 'landforms from column 50 on are none': [(D, UNDER, UNDER.replace('0 <= c then', '0 <= c && c < 50 then'))],
 'columns are looked up from the landforms to the land cover': [(D, 'let c = column_under (own_grid s) (grid s) p.c in', 'let c = column_under (grid s) (own_grid s) p.c in')],
 'a map is read from the corner of its grid': [(D, 'Terrain_zone.at m.codes (p.r -\n      m.top) (p.c - m.left)', 'Terrain_zone.at m.codes p.r p.c')],
 'a map may begin before its grid': [(D, '0 <= m.top && m.top <=', 'm.top <=')],
 'a place that a map lacks counts as reached': [(D, '| Map m -> not (m.top <= p.r && p.r <= m.top + 40_000', '| Map m -> (m.top <= p.r && p.r <= m.top + 40_000'), (D, '      && Terrain_zone.at m.codes (p.r - m.top) (p.c - m.left) <> 15)', '      && Terrain_zone.at m.codes (p.r - m.top) (p.c - m.left) = 15)')],
 'years may be in any order': [(D, 's.b.year < s.c.year', 'true')],
 'two years may be the same': [(D, 's.a.year < s.b.year', 's.a.year <= s.b.year')],
 'the latest year has to come first': [(D, 's.a.year < s.b.year && s.b.year < s.c.year', 's.a.year > s.b.year && s.b.year > s.c.year')],
 'years may be below 0': [(D, 'good_year s.a.year && ', '')],
 'the third year may have another grid': [(D, ' && same_grid s.a s.c', '')],
 'the latest year is taken for the earliest': [(D, CLOSE, CLOSE.replace('s.a p', 's.? p').replace('s.c p', 's.a p').replace('s.? p', 's.c p'))],
 'landforms are weighed with the ground of the land cover': [(D, 'everywhere (form_at s) (weigh s.number s.own_ground) g', 'everywhere (form_at s) (weigh s.number s.ground) g')],
 'sides are weighed with the ground of the landforms': [(D, 'everywhere (side_at s side tie) (weigh s.number s.ground) g', 'everywhere (side_at s side tie) (weigh s.number s.own_ground) g')],
 'the total of the sides is weighed with the ground of the landforms': [(D, 'everywhere (relief_at s) (weigh s.number s.ground) g', 'everywhere (relief_at s) (weigh s.number s.own_ground) g')],
 'landforms are areas also when pixels are asked for': [(D, 'everywhere (form_at s) (weigh s.number s.own_ground) g', 'everywhere (form_at s) (weigh false s.own_ground) g')],
 'the least area is compared with what shares count': [(D, 'let[@def] size (s : source) = everywhere (relief_at s) (ground_at s.ground) 15', 'let[@def] size (s : source) = everywhere (relief_at s) (weigh s.number s.ground) 15')],
 'the limit is on pixels when they are counted': [(D, '  size s <= Terrain_labels.most_ground () && own_size s <= Terrain_labels.most_ground ()\n  && form_area', '  form_area')],
}
SAME = {
 'a number written in another way is another number': [(S, '(a.m = b.m && a.e = b.e) || same_units a b', '(a.m = b.m && a.e = b.e)')],
}
READING = {
 'the two lists of ground areas change places': [('run', 'landforms; ground; own_ground; number', 'landforms; ground = own_ground; own_ground = ground; number')],
 'the landforms have the ground areas of the grid of the land cover': [('run', 'Shared_files.ellipsoid own.grid region', 'Shared_files.ellipsoid grid region')],
 'the landforms have pixels as wide as the land cover': [('run', 'Shared_files.ellipsoid own.grid region', 'Shared_files.ellipsoid { own.grid with dx = grid.dx } region')],
 'the areas are those of the row to the south': [(F, 'earth g (first + i)', 'earth g (first + i + 1)')],
 'a hectare has ten million square centimetres': [('run', '* 100_000_000 }', '* 10_000_000 }')],
 'the landforms begin one row further south': [('run', 'let own_file = Shared_files.file 0 own in', 'let own_file = Shared_files.file 0 { own with grid = { own.grid with y = own.grid.y -. own.grid.dy } } in')],
 'a pixel of 0 becomes built-up land': [('wcs', "if c='\\000' then Bytes.set data i '\\255'", "if c='\\000' then Bytes.set data i '\\001'")],
}
if __name__ == '__main__': main(here, 'source-terrain', [S, 'shared_meaning', D, 'terrain_meaning', J, F, 'run'], CHANGES, SAME, READING, wanted=''.join(sys.argv[1:2]), SECOND=SECOND)
