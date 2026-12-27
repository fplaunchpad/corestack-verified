"""Mistakes planted in the join of the terrain labels. Needs build.sh first, and numpy. usage: breaks.py [WORD]"""
import pathlib, sys
sys.dont_write_bytecode = True
here = pathlib.Path(__file__).resolve().parent; sys.path.insert(0, str(here.parent)); from shared_breaks import main
S, D, J = 'shared_terrain', 'terrain_source', 'terrain_join'
CHANGES = {
 # refuses everything, or for a reason that is not so
 'refuses every input for its bytes': [(J, 'if not (whole_files s) then refuse Bytes', 'if true then refuse Bytes')],
 'refuses every watershed as too large': [(J, 'if x.status = 0 then begin', 'if false then begin')],
 'refuses an outline that fits its own grid': [(J, 'refuse (Own_outline own)', 'refuse (Outline own)')],
 'refusals need no reason, seen by the law on good input': [(D, '| _ -> Outline_answer.right g o a\n', '| _ -> true\n')],
 # answers what it has to refuse
 'does not look at the years': [(J, '  else if not (in_order s) then refuse Years\n', '')],
 'does not compare the grids': [(J, '  else if not (one_grid s) then refuse Grids\n', '')],
 'does not look at the centres': [(J, '  else if not (Terrain_labels.check_centres c) then refuse Centres\n', '')],
 'does not look for the ground areas': [(J, 'if not (has_ground s.ground w.row w.height) then refuse (Ground w)', 'if false then refuse (Ground w)')],
 'does not look for the ground areas of the landforms': [(J, '      else if not (has_ground s.own_ground v.row v.height) then refuse (Own_ground v)\n', '')],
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
 'compares the least area with the weights': [(J, 'cover_sum r s p (ground_at s.ground) area; size_def s);\n        let size_ = (Terrain_labels.measure m.relief area).all in', 'cover_sum r s p (ground_at s.ground) area; size_def s);\n        let size_ = (Terrain_labels.measure m.relief m.ground).all in')],
 # the definition alone
 'definition has the landform in the same row and column': [(D, 'if 0 <= r && 0 <= c then landform s { r; c } else 14', 'if 0 <= r && 0 <= c then landform s p else 14')],
 'definition has rows that go north': [(D, '{ origin = Bigint.neg g.north; step = Bigint.mul 2Z h; size = 1_000_000_000 }\n\nlet (columns_of', '{ origin = g.north; step = Bigint.mul 2Z h; size = 1_000_000_000 }\n\nlet (columns_of')],
 'definition gives a centre on a line to the pixel before': [(D, 'int = Place.under_of First (lines_of f)', 'int = Place.under_of Last (lines_of f)')],
 'definition forgets the outline of the landforms': [(D, 'Zone.meaning (belongs (own_grid s) (region s) p.r p.c) (landform s p)', 'Zone.meaning true (landform s p)')],
 'definition has the plains in the slopes': [(D, 'side_right rule s Slopes c.of_slopes', 'side_right rule s Plains c.of_slopes')],
 'definition has a pixel too many in a kind': [(D, 'if Terrain_spec.terrain (g - 1) = k then', 'if Terrain_spec.terrain (g - 1) >= k then')],
 'definition compares the least area with nothing': [(D, 'centres (rule.least < size s)', 'centres true')],
}
SAME = {
 'both have the grid half a pixel off': [(S, '{ m = b.m; e = b.e - 1 }', '{ m = b.m; e = b.e }')],
 'both leave the holes out': [(S, 'ring_of r :: part_of rest', '[ring_of r]')],
 'both have the landforms on the grid of the land cover': [(D, 'match s.landforms with Raster f -> f.corner | Map m -> m.corner', 's.a.corner')],
 'the years may be in any order': [(D, 's.b.year < s.c.year', 'true')],
 'the third year may have another grid': [(D, ' && same_grid s.a s.c', '')],
 'a map of landforms may begin before its grid': [(D, '0 <= m.top && 0 <= m.left', 'true')],
}
READING = {
 'the two lists of ground areas change places': [('run', 'landforms; ground; own_ground; number', 'landforms; ground = own_ground; own_ground = ground; number')],
}
if __name__ == '__main__': main(here, 'source-terrain', [S, D, J, 'shared_files', 'run'], CHANGES, SAME, READING, wanted=''.join(sys.argv[1:2]))
