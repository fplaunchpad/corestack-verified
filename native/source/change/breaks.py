"""Mistakes planted in the join of the areas of change. Needs build.sh first, and the Python that test.py needs. usage: breaks.py [WORD]"""
import pathlib, sys
sys.dont_write_bytecode = True
here = pathlib.Path(__file__).resolve().parent; sys.path.insert(0, str(here.parent)); from shared_breaks import main
S, D, J, F = 'shared_terrain', 'change_source', 'change_join', 'shared_files'; C, K = 'change_spec', 'change_kernel'
CHANGES = {
 # refuses everything, or for a reason that is not so
 'refuses every input for its numbers': [(J, 'if not (numbers s) then Some Numbers', 'if true then Some Numbers')],
 'refuses every input for its ground': [(J, 'if not (has_ground s.ground w.row w.height) then refuse (Ground w)', 'if true then refuse (Ground w)')],
 'refuses an outline that fits': [(J, '    | _ -> ghost_ (right_def s (Refused (Outline found))); refuse (Outline found)', '    | _ -> ghost_ (right_def s (Refused (Outline found))); refuse Grids')],
 'refusals need no reason, seen by the law on good input': [(D, 'match o with Outline _ -> false | _ -> Outline_answer.right (grid s) (region s) o', 'match o with Outline _ -> false | _ -> true')],
 # answers what it has to refuse
 'does not look at the years': [(J, ' else if not (periods s) then Some Years', '')],
 'does not compare the grids': [(J, ' else if not (one_grid s) then Some Grids', '')],
 'does not count the bytes': [(J, '  else if not (whole_files s) then Some Bytes else None', '  else None')],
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
 'two themes change places': [(J, 'urban = theme s ground 0 g o w y cells; farmland = theme s ground 1', 'urban = theme s ground 1 g o w y cells; farmland = theme s ground 0')],
 # the definition alone
 'definition forgets the outline': [(D, 'Change_spec.code t (belongs (grid s) (region s) p.r p.c)', 'Change_spec.code t true')],
 'definition takes the third year for the second': [(D, '(value_of s.a p) (value_of s.b p)', '(value_of s.a p) (value_of s.c p)')],
 'definition takes the late period for the early one': [(D, '(value_of s.a p) (value_of s.b p) (value_of s.c p)\n    (value_of s.d p) (value_of s.e p) (value_of s.f p)', '(value_of s.d p) (value_of s.e p) (value_of s.f p)\n    (value_of s.a p) (value_of s.b p) (value_of s.c p)')],
 'definition has the areas of the row above': [(S, 'Zone.area_at g.cells (r - g.first)\n', 'Zone.area_at g.cells (r - g.first - 1)\n')],
 'definition counts all pixels as inside': [(S, 'if g = 15 then v < 15 else v = g', 'if g = 15 then v <= 15 else v = g')],
 'definition misses the ground of rows that have it': [(S, 'if 0 < (ground_at g) r then 0 else 1', 'if 1 < (ground_at g) r then 0 else 1')],
 'definition counts unchanged land as change': [(D, 'else (x.c2 + x.c3', 'else (x.c1 + x.c2 + x.c3')],
 'definition loses a code in the total': [(D, '+ x.other + x.missing\n', '+ x.other\n')],
}
# The definition has a mistake that the code can share.
SECOND = {
 'the grid is half a pixel off': [(S, '{ m = b.m; e = b.e - 1 }', '{ m = b.m; e = b.e }')],
 'the corner is the centre of the first pixel': [(S, '{ west = units c.x; north = units c.y;', '{ west = Bigint.sub (units c.x) w; north = Bigint.add (units c.y) h;')],
 'the corner is x, x': [(D, 'grid_of s.a.corner', 'grid_of { s.a.corner with y = s.a.corner.x }')],
 'holes are left out': [(S, 'ring_of r :: part_of rest', '[ring_of r]')],
 'only the first part counts': [(S, 'part_of p :: region_of rest', '[part_of p]')],
 'longitude and latitude change places': [(S, '{ x = units x; y = units y } ::', '{ x = units y; y = units x } ::')],
 'a corner that is not taken is at 0 degrees': [(D, 'good_corner s.a.corner && all_taken s.outline', 'good_corner s.a.corner')],
 'width and height of a raster change places': [(S, '(f : file) : Outline_map.raster = { across = f.across; down = f.down;', '(f : file) : Outline_map.raster = { across = f.down; down = f.across;'), (S, 'let t : Outline_map.raster = { across = f.across; down = f.down;', 'let t : Outline_map.raster = { across = f.down; down = f.across;')],
 'the last raster may have another grid': [(D, ' && same_grid s.a s.f', '')],
 'grids may have pixels of other widths': [(S, 'same_number a.corner.dx b.corner.dx\n  && ', 'true\n  && ')],
 'grids may have pixels of other heights': [(S, 'same_number a.corner.dy b.corner.dy &&', 'true &&')],
 'the periods may share a year': [(D, 's.c.year < s.d.year', 's.c.year <= s.d.year')],
 'the late period may come first': [(D, 's.c.year < s.d.year', 's.c.year <> s.d.year')],
 'the early period may have a gap': [(D, 's.b.year = s.a.year + 1', 's.b.year > s.a.year')],
 'the late period may have a gap': [(D, 's.f.year = s.e.year + 1', 's.f.year > s.e.year')],
 'years may begin again below 0': [(D, '  good_year s.a.year && good_year s.f.year &&\n', '')],
 'the late period is taken for the early one': [(D, '(value_of s.a p) (value_of s.b p) (value_of s.c p)\n    (value_of s.d p) (value_of s.e p) (value_of s.f p)', '(value_of s.d p) (value_of s.e p) (value_of s.f p)\n    (value_of s.a p) (value_of s.b p) (value_of s.c p)')],
 'the ground areas are those of the next row': [(S, 'Zone.area_at g.cells (r - g.first)\n', 'Zone.area_at g.cells (r - g.first + 1)\n'),
   (S, 'Zone.area_at_def g.cells (r - g.first));\n    let i = r - g.first in', 'Zone.area_at_def g.cells (r - g.first + 1));\n    let i = r - g.first + 1 in')],
 'a row without an area counts as 0': [(S, 'if 0 < (ground_at g) r then 0 else 1', 'if 0 <= (ground_at g) r then 0 else 1')],
 'rows after the last area are not missed': [(S, 'if 0 < (ground_at g) r then 0 else 1', 'if 0 < (ground_at g) r || g.first <= r then 0 else 1')],
 'land without data is land that is not counted': [(D, 'x.other = area 10 && x.missing = area 14', 'x.other = area 14 && x.missing = area 10')],
 # both in the finished folder: code and definition of [native/change]
 'shrub is trees for urbanisation': [(C, '(if trees || crops then 3 else if kind = 7 || kind = 12 then 4 else 0)\n  else if theme = 1', '(if trees || crops || kind = 12 then 3 else if kind = 7 then 4 else 0)\n  else if theme = 1'), (K, '| 12 -> if t = 0 then 4', '| 12 -> if t = 0 then 3')],
 'trees and barren land change places in urbanisation': [(f, 'if after = 1 && 1 <= before && before <= 4 then before else 0', 'if after = 1 && 1 <= before && before <= 4 then (if before = 3 then 4 else if before = 4 then 3 else before) else 0') for f in (C, K)],
 'shrub and barren land change places in the loss of farmland': [(C, '(if crops then 3 else if trees then 4 else if kind = 7 then 5 else if kind = 12 then 6 else 0)', '(if crops then 3 else if trees then 4 else if kind = 7 then 6 else if kind = 12 then 5 else 0)'), (K, '| 7 -> if t = 0 || t >= 4 then 4 else 5', '| 7 -> if t = 0 || t >= 4 then 4 else if t = 1 then 6 else 5'), (K, '| 12 -> if t = 0 then 4 else if t = 4 then 8 else 6', '| 12 -> if t = 0 then 4 else if t = 4 then 8 else if t = 1 then 5 else 6')],
}
START = 'let change (s : source) : {a : answer | right s a} =\n'; AGAIN = START.replace('let', 'let rec', 1)
# The proof says nothing of these: a program that stops or goes on, and one that refuses more than the words promise.
SAME = {
 'stops on an outline without parts': [(J, START, START + '  if (match s.outline with [] -> true | _ -> false) then failwith "no parts" else\n')],
 'stops on an outline of several parts': [(J, START, START + '  if (match s.outline with _ :: _ :: _ -> true | _ -> false) then failwith "parts" else\n')],
 'goes on for ever for a raster of one pixel': [(J, START, AGAIN + '  if s.a.across = 1 && s.a.down = 1 then change s else\n')],
 'goes on for ever for all good input': [(J, START, AGAIN + '  if accepted s then change s else\n')],
 'a number written in another way is another number': [(S, '(a.m = b.m && a.e = b.e) || same_units a b', '(a.m = b.m && a.e = b.e)')],
}
READING = {
 'each ring loses its last corner': [(F, 'list (int ()) (fun () -> let x = number () in x, number ())', 'List.tl (list (int ()) (fun () -> let x = number () in x, number ()))')],
 'the areas are those of the row to the north': [(F, 'q lat -. q (lat -. g.dy)', 'q lat -. q (lat +. g.dy)')],
 'the areas are those of the row to the south': [(F, 'earth g (first + i)', 'earth g (first + i + 1)')],
 'one row has an area of 0': [(F, 'Float.to_int (Float.round (earth g (first + i) *. 1e4))', 'if i = 3 then 0 else Float.to_int (Float.round (earth g (first + i) *. 1e4))')],
 'numbers are rounded to 24 bits': [(F, 'let f, k = Float.frexp x in', 'let x = Int32.float_of_bits (Int32.bits_of_float x) in let f, k = Float.frexp x in')],
 'all years are read from the first file': [('run', '(Wcs.read (Filename.concat dir (y ^ ".tif"))))', '(Wcs.read (Filename.concat dir (List.hd (String.split_on_char \',\' years) ^ ".tif"))))')],
 'the years are numbered by their place': [('run', 'List.map (fun y -> Shared_files.file (int_of_string y)', 'List.mapi (fun i y -> Shared_files.file (if i < 3 then i else i + 1)')],
 'a pixel of 0 becomes built-up land': [('wcs', "if c='\\000' then Bytes.set data i '\\255'", "if c='\\000' then Bytes.set data i '\\001'")],
 'the rounded corners of the names are kept': [('shape', '| Some exact -> exact |', '| Some _ -> a |')],
}
if __name__ == '__main__': main(here, 'source-change', [S, 'shared_meaning', C, 'change_laws', K, 'change_table', D, 'change_meaning', J, F, 'run'], CHANGES, SAME, READING,
    wanted=''.join(sys.argv[1:2]), SECOND=SECOND, places=['change'])
