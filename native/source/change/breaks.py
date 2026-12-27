"""Mistakes planted in the join of the areas of change. Needs build.sh first, and the Python that test.py needs. usage: breaks.py [WORD]"""
import pathlib, sys
sys.dont_write_bytecode = True
here = pathlib.Path(__file__).resolve().parent; sys.path.insert(0, str(here.parent)); from shared_breaks import main
S, D, J = 'shared_terrain', 'change_source', 'change_join'
CHANGES = {
 # refuses everything, or for a reason that is not so
 'refuses every input for its numbers': [(J, 'if not (numbers s) then refuse Numbers', 'if true then refuse Numbers')],
 'refuses every input for its ground': [(J, 'if not (has_ground s.ground w.row w.height) then refuse (Ground w)', 'if true then refuse (Ground w)')],
 'refuses an outline that fits': [(J, '    | _ -> ghost_ (right_def s (Refused (Outline found))); refuse (Outline found)', '    | _ -> ghost_ (right_def s (Refused (Outline found))); refuse Grids')],
 'refusals need no reason, seen by the law on good input': [(D, 'match o with Outline _ -> false | _ -> Outline_answer.right (grid s) (region s) o', 'match o with Outline _ -> false | _ -> true')],
 # answers what it has to refuse
 'does not look at the years': [(J, '  else if not (periods s) then refuse Years\n', '')],
 'does not compare the grids': [(J, '  else if not (one_grid s) then refuse Grids\n', '')],
 'does not count the bytes': [(J, '  else if not (whole_files s) then refuse Bytes\n', '')],
 'does not look for the ground areas': [(J, 'if not (has_ground s.ground w.row w.height) then refuse (Ground w)', 'if false then refuse (Ground w)')],
 # figures of other pixels or years
 'reads the first year twice': [(J, 'b = map g o s.b w;', 'b = map g o s.a w;')],
 'swaps the two periods': [(J, 'Change_kernel.code_of t (a <> 15) a b c d e f', 'Change_kernel.code_of t (a <> 15) d e f a b c')],
 'counts pixels outside': [(J, 'Change_kernel.code_of t (a <> 15) a', 'Change_kernel.code_of t true a')],
 'looks one row further south': [(S, 'let v = Outline_map.map_code z w p.r p.c in', 'let v = Outline_map.map_code z w (p.r + 1) p.c in')],
 'fills the zone one column late': [(S, '[: value { r; c = from } :]', '[: value { r; c = from + 1 } :]')],
 'joins two halves of a row the wrong way': [(S, 'Iarray.append (a :> Zone.code iarray) (b :> Zone.code iarray)', 'Iarray.append (b :> Zone.code iarray) (a :> Zone.code iarray)')],
 'has the zone one row short': [(J, 'rows at value w.row w.col w.width w.height in', 'rows at value w.row w.col w.width (if 0 < w.height then w.height - 1 else 0) in')],
 'takes the ground of the next row': [(S, 'let i = r - g.first in if 0 <= i', 'let i = r - g.first + 1 in if 0 <= i')],
 'takes the ground from the first row of the list': [(J, 'part_of_ground s.ground w.row w.height', 'part_of_ground s.ground s.ground.first w.height')],
 'two themes change places': [(J, 'urban = theme s 0 g o w y cells; farmland = theme s 1', 'urban = theme s 1 g o w y cells; farmland = theme s 0')],
 # the definition alone
 'definition forgets the outline': [(D, 'Change_spec.code t (belongs (grid s) (region s) p.r p.c)', 'Change_spec.code t true')],
 'definition takes the third year for the second': [(D, '(value_of s.a p) (value_of s.b p)', '(value_of s.a p) (value_of s.c p)')],
 'definition takes the late period for the early one': [(D, '(value_of s.a p) (value_of s.b p) (value_of s.c p)\n    (value_of s.d p) (value_of s.e p) (value_of s.f p)', '(value_of s.d p) (value_of s.e p) (value_of s.f p)\n    (value_of s.a p) (value_of s.b p) (value_of s.c p)')],
 'definition has the areas of the row above': [(S, 'Zone.area_at g.cells (r - g.first)\n', 'Zone.area_at g.cells (r - g.first - 1)\n')],
 'definition counts all pixels as inside': [(S, 'if g = 15 then v < 15 else v = g', 'if g = 15 then v <= 15 else v = g')],
 'definition has the ground of all rows': [(S, 'if g.first <= r && r < g.first + Iarray.length g.cells then 0 else 1', 'if g.first < r && r < g.first + Iarray.length g.cells then 0 else 1')],
 'definition counts unchanged land as change': [(D, 'else (x.c2 + x.c3', 'else (x.c1 + x.c2 + x.c3')],
 'definition loses a code in the total': [(D, '+ x.other + x.missing\n', '+ x.other\n')],
}
# Definition and code have the same mistake, or only the words of what is accepted are wrong: both use the same functions for that.
SAME = {
 'both have the grid half a pixel off': [(S, '{ m = b.m; e = b.e - 1 }', '{ m = b.m; e = b.e }')],
 'both read the corner as x, x': [(D, 'grid_of s.a.corner', 'grid_of { s.a.corner with y = s.a.corner.x }')],
 'both leave the holes out': [(S, 'ring_of r :: part_of rest', '[ring_of r]')],
 'the periods may share a year': [(D, 's.c.year < s.d.year', 's.c.year <= s.d.year')],
 'the early period may have a gap': [(D, 's.b.year = s.a.year + 1', 's.b.year > s.a.year')],
 'the late period may have a gap': [(D, 's.f.year = s.e.year + 1', 's.f.year > s.e.year')],
 'the last raster may have another grid': [(D, ' && same_grid s.a s.f', '')],
 'grids may have other widths': [(S, "same_number a.corner.dx b.corner.dx\n  && ", 'true\n  && ')],
 'a number written in another way is another number': [(S, '(a.m = b.m && a.e = b.e) || same_units a b', '(a.m = b.m && a.e = b.e)')],
}
READING = {
 'each ring loses its last corner': [('shared_files', 'list (int ()) (fun () -> let x = number () in x, number ())', 'List.tl (list (int ()) (fun () -> let x = number () in x, number ()))')],
}
if __name__ == '__main__': main(here, 'source-change', [S, D, J, 'shared_files', 'run'], CHANGES, SAME, READING, wanted=''.join(sys.argv[1:2]))
