"""Mistakes on purpose, one at a time, on a copy of the files: python3 breaks.py [code|both|run] [name...]. Needs build.sh first.
`code`: in the proved code alone. Vox has to reject each.
`both`: in the definition, and in the code and its laws where they say the same. The proofs, the known answers or test.py find it.
`run`: in the program that reads the files, which is not proved, and in `room`, which is not total. The known answers or test.py
have to find it.
`reviews`: the 40 changes of two reviewers, by their numbers. Those in the code alone and in the definition have to be found as above."""
import pathlib, re, shutil, subprocess, sys, tempfile; from concurrent.futures import ThreadPoolExecutor
here = pathlib.Path(__file__).resolve().parent; native = here.parent; out = native / 'build/cropland'
python = native.parent / '.tools/venv/bin/python'
names = [m + '.ml' for m in (here / 'order.txt').read_text().split()]; base = ['areas', 'vox_sequence', 'vox_int_sequence',
    'vox_iarray', 'borrow_iarray', 'values', 'rounding', 'indices_spec',
    'cells_spec']
S, L, W, K, M, R = *names, 'run.ml'
CODE = {
 'refuses everything': [(K, '| None ->\n    ghost_ (good_def i; satisfies_def i Place',
     '| None when true -> let a = Refused Years in ghost_ (right_def i a); a\n'
       '  | None ->\n    ghost_ (good_def i; satisfies_def i Place')],
 'a wrong reason': [(K, 'then Some Frames', 'then Some Bytes')],
 'frames not compared': [(K, 'else if not (satisfies i Frames) then Some Frames', '')],
 'bytes not counted': [(K, 'else if not (satisfies i Bytes) then Some Bytes', '')],
 'years not looked at': [(K, 'if not (satisfies i Years) then Some Years else if', 'if')],
 'poles not looked at': [(K, 'else if not (satisfies i Poles) then Some Poles', '')],
 'plantation left out': [(K, 'if v = 13 then 6 else if', 'if')],
 'shrubs left out': [(K, 'v && v <= 12 then v', 'v && v <= 11 then v')],
 'the first pixel of a line left out': [(K, 'go x.from 0 0 0 0',
     'if x.from < upto then go (x.from + 1) 0 0 0 0 else go x.from 0 0 0 0')],
 'the last pixel of a line left out': [(K, 'if n = upto then #{ a; b; c; d }',
     'if n = upto || n = upto - 1 then #{ a; b; c; d }')],
 'the byte beside it': [(K, 'raster r first n)', 'raster r (first + 1) n)')],
 'a line of the row above': [(K, 'let first = x.first in', 'let first = x.first - u.raster.across in')],
 'two classes exchanged': [(K, '{ n1; n2; n3; n4; n5;', '{ n1; n2; n3; n4; n5 = n9;')],
 'a row counted as another': [(K, '(a + a1) (b + b1)', '(a + b1) (b + a1)')],
 'the last row left out': [(K, '| x :: rest ->\n    ghost_ (same_line',
     '| [_] -> #{ a; b; c; d }\n  | x :: rest ->\n    ghost_ (same_line')],
 'the western side for both': [(K, 'column_cut t r b scale east', 'column_cut t r b scale west')],
 'the northern side for both': [(K, 'row_cut t south', 'row_cut t north')],
 'a cut one further': [(K, 'if k <= w then k else w', 'if k < w then k + 1 else w')],
 'the cut rounded down': [(L, '(n + 2Z * p - 1Z) / (2Z * p)', 'n / (2Z * p)')],
 'the first year for all': [(K, '| u :: rest -> ghost_ (same_band g t u p top bottom); tally_of g t u',
     '| u :: rest -> ghost_ (same_band g t u p top bottom); tally_of g t t')],
 'the last year left out': [(K, '| [] -> []\n  | u :: rest', '| [] | [_] -> []\n  | u :: rest')],
 'the pixel beside it': [(K, 'let q : near = i.images.col + c in', 'let q : near = i.images.col + c + 1 in')],
 'the row below': [(K, 'let p : near = i.images.row + r in', 'let p : near = i.images.row + r + 1 in')],
 'the last column left out': [(K, 'if c = i.images.across then below', 'if c >= i.images.across - 1 then below')],
 'eight years for all': [(K, 'let seen = years l in', 'let seen = 8 in')],
 'cropland only with data in all years': [(K, 'if is_cropland l then 1', 'if is_cropland l && years l = 8 then 1')],
 'flags and years exchanged': [(K, 'array_of b.flags s', 'array_of b.counts s'), (K, 'seen = Cropland_fill.array_of b.counts s',
     'seen = Cropland_fill.array_of b.flags s')],
 'years for map pixels': [(K, 'let known = pixels l in', 'let known = seen in')],
 'the array is written one place further': [(W, 'Owned_array.set b k v', 'Owned_array.set b (if k + 1 < n then k + 1 else k) v')],
 'a number is not written': [(W, 'Owned_array.set b k v', 'if v = 0 then b else Owned_array.set b k v')],
 'the array it is given is the answer': [(K, 'seen = Cropland_fill.array_of b.counts s', 'seen = s')],
 'the longitudes not looked at': [(K, 'else if not (satisfies i Longitudes) then Some Longitudes', '')],
 'stops without data': [(K, 'let b = rows_of i (first_map i) 0 in',
     'let b = rows_of i (first_map i) 0 in (match b.counts with 0 :: _ -> failwith "no data" | _ -> ());')],
 'never ends without maps': [(K, 'let (run @ total)', 'let rec (run @ total)'), (K, '| Some c -> let a = Refused c in',
     '| Some c -> if i.covers = [] then run i s else let a = Refused c in')],
}
two = lambda a, b, *fs: [(f, a, b) for f in fs]
BOTH = {
 'plantation left out': two('if v = 13 then 6 else if', 'if', S, K), 'plantation is no data': two('v = 13 then 6',
     'v = 13 then 0', S, K),
 'shrubs left out': two('v && v <= 12 then v', 'v && v <= 11 then v', S, K), 'no data is a class': two('then v else 0',
     'then v else 1', S, K),
 'the later crop is in the rains': [(S, 'k = 8 || k = 10', 'k = 8 || k = 9 || k = 10'),
     (S, 't.n8 + t.n10', 't.n8 + t.n9 + t.n10')],
 'the later crop is in the rains, for the sum only': two('t.n8 + t.n10 + t.n11', 't.n8 + t.n9 + t.n10 + t.n11', S),
 'two crops do not count': two('t.n8 + t.n10 + t.n11', 't.n8 + t.n11', S),
 'level is not enough': two('a.over * b.under <= b.over * a.under', 'a.over * b.under < b.over * a.under', S),
 'nothing sown is enough': two('0Z < a.over', '0Z <= a.over', S), 'shrubs not compared': two('none_larger l k 12',
     'none_larger l k 11', S),
 'water for each class': two('if k = 1 then t.n1 else if k = 2 then t.n2 else t.n3', 't.n1',
     S), 'the later crop never larger': two('else t.n9)', 'else t.n8)', S),
 'half of the land': two('Fraction.positive k && none_larger l k 12', 'Bigint.( <= ) k.under (Bigint.( * ) 2Z k.over)', S),
 'all years in one pot': two('{ over = a.over * b.under + b.over * a.under; under = a.under * b.under }',
     '{ over = a.over + b.over; under = a.under + b.under }', S),
 'shrubs are not in the whole': two('+ t.n11 + t.n12', '+ t.n11', S),
 'a year without data has shares': two('match l with [] -> Fraction.zero () | t :: rest -> if 0 < valid t',
     'match l with [] -> Fraction.zero () | t :: rest -> if 0 <= valid t', S),
 'each map is a year with data': two('(if 0 < valid t then 1 else 0) + years rest',
     '(if 0 <= valid t then 1 else 0) + years rest', S),
 'the last year decides': two('0 < valid t then Fraction.plus (share t w) (shares rest w)', '0 < valid t then share t w', S),
 'the corner for the centre': two('{ m = x.m; e = x.e - 1 }', '{ m = x.m; e = x.e }', S),
 'west and north exchanged': [(S, 'x = units f.left', 'x = units f.top'), (S, 'y = units f.top', 'y = units f.left'),
     (L, 'units f.left * stretch', 'units f.top * stretch'),
   (L, 'regroup (units f.left)', 'regroup (units f.top)'), (L, 'units f.top * Sphere', 'units f.left * Sphere'), (L,
       'regroup (units f.top) (Bigint.of_int r)', 'regroup (units f.left) (Bigint.of_int r)'), 
       (K, '(units t.frame.left) (stretch', '(units t.frame.top) (stretch'),
       (K, '(units t.frame.left) s)', '(units t.frame.top) s)')],
 'image pixels of half the width': two('g.west + 2Z * of_int q * h', 'g.west + of_int q * h',
     S), 'image pixels of half the height': two('g.north - 2Z * of_int p * h', 'g.north - of_int p * h', S),
 'images a row further north': [(S, 'figure i w (i.images.row + r)', 'figure i w (i.images.row + r - 1)'),
     (K, '= i.images.row + r}', '= i.images.row + r - 1}'), (K, 'let p : near = i.images.row + r in',
     'let p : near = i.images.row + r - 1 in')],
 'a side belongs to the west': [(S, 'Bigint.( <= ) (Centre.west g q) s.x && Bigint.( < ) s.x',
     'Bigint.( < ) (Centre.west g q) s.x && Bigint.( <= ) s.x')],
 'a side belongs to the north': [(S, 'Bigint.( < ) (Centre.north g (p + 1)) s.y && Bigint.( <= ) s.y',
     'Bigint.( <= ) (Centre.north g (p + 1)) s.y && Bigint.( < ) s.y')],
 'maps from 2018': two('one_a_year l 2017', 'one_a_year l 2018', S), 'a year of 2025 as well': two('2025', '2026',
     S), 'years in any order': two('t.year = year && one_a_year', 'one_a_year', S),
 'any height of pixels': two(' && same f.high g.high', '', S), 'any number of columns': two('t.raster.across = across && ', '',
     S),
 'any number of bytes': two('Outline_map.whole t.raster && ', '',
     S), 'any latitude': two('-> in_latitudes t 90Z && between_poles t.frame t.raster.down', '-> true', S),
 'beyond the pole where the cosine is above 0': two('in_latitudes t 90Z && between_poles', 'between_poles', S),
 'beyond the south pole': two('&& Bigint.( <= ) (degrees (Bigint.neg most)) (Sides.north t.frame (Bigint.of_int t.raster.down))', '', S),
 'any longitude': two('-> in_longitudes t', '-> true', S),
 'longitudes up to 360': two('(degrees 180Z)', '(degrees 360Z)', S),
 'maps up to 60 degrees north': two('in_latitudes t 90Z', 'in_latitudes t 60Z', S),
 'maps up to 179 degrees': two('(degrees 180Z)', '(degrees 179Z)', S),
 'images of at most 1,000 columns': two('Cells_spec.good_part i.images\n', '(Cells_spec.good_part i.images && i.images.across <= 1_000)\n', S),
 'map pixels of the years that are cropland': two('| Known -> pixels l', '| Known -> years l', S),
 'the map pixels of the first year only': two('valid t + pixels rest', 'valid t', S),
 'nothing said of the map pixels': two('&& Cells_spec.holds f.known (rows i Known 0) 0', '', S),
 'any number': two('-99 <= x.e && ', '', S), 'images of any size': two('Cells_spec.good_part i.images\n', 'true\n',
     S), 'nothing said of what is accepted': two('-> good i && Cells_spec.holds', '-> Cells_spec.holds', S),
 'a refusal without a reason': two('Refused c -> satisfies i c = false', 'Refused c -> true',
     S), 'nothing said of the years': two(' && Cells_spec.holds f.seen (rows i Seen 0) 0', '', S),
}
RUN = {
 'west and north exchanged': [(R, 'let left = binary () in let top = binary () in',
     'let top = binary () in let left = binary () in')],
 'width and height exchanged': [(R, 'let wide = binary () in let high = binary () in',
     'let high = binary () in let wide = binary () in')],
 'rows and columns exchanged': [(R, 'let row = int () in let col = int () in', 'let col = int () in let row = int () in')],
 'years not read': [(R, '{ year; frame', '{ year = min year 2017; frame')], 'years printed for cropland': [(R,
     '(all f.cropland) (all f.seen)', '(all f.seen) (all f.seen)')],
 'half the width and half the height exchanged': [(R, 'let half_width = place () in let half_height = place () in',
     'let half_height = place () in let half_width = place () in')],
 'stops with more than 20,000 columns': [(K, 'if Cells_spec.good_part i.images then begin',
     'if (match i.covers with t :: _ -> 20_000 < t.raster.across | [] -> false) then failwith "too wide" else\n  if Cells_spec.good_part i.images then begin')],
}
FLAT, SPOT = 'Sphere.flat (Outline_exact.degree ()) (Centre.degrees f r c)', 'Bigint.( - ) (Centre.degrees f r c).x (units (half f.wide))'
A, B, WEST, EAST = 'let q = Exact.first n step in let h', 'let q = Exact.first n step in let w', '(Centre.west g q)', '(Centre.west g (q + 1))'
STOP = 'let b = rows_of i (first_map i) 0 in'
one_more = '(Bigint.( + ) {} 1Z)'.format
REVIEWS = {   # number: code, both or run; what; the changes
 'A21': ('code', 'the first column of a line is left out', [(K, 'go x.from 0 0 0 0', 'go (if x.from < upto then x.from + 1 else x.from) 0 0 0 0')]),
 'A22': ('code', 'trees counted as class 5', [(K, 'bottom ls 5 6 7 8 in', 'bottom ls 6 5 7 8 in')]),
 'A23': ('code', 'plantation is no data', [(K, 'if v = 13 then 6 else if 1 <= v', 'if v = 13 then 0 else if 1 <= v')]),
 'A24': ('code', 'a centre on the north side belongs to the pixel above', [(K, A, A.replace('Exact.first n step', one_more('(Exact.first n step)')))]),
 'A25': ('code', 'the east side is that of the pixel after', [(K, WEST + ' ' + EAST + ' scale', WEST + ' (Centre.west g (q + 2)) scale')]),
 'A26': ('code', 'bad grid numbers are refused as Years', [(K, 'then Some Numbers', 'then Some Years')]),
 'A27': ('code', 'stops when a pixel has no data in some year', [(K, STOP, STOP + ' let rec low (l : int list) = match l with [] -> false '
     '| v :: rest -> v < 8 || low rest in if low b.counts then failwith "years without data";')]),
 'A28': ('code', 'the array is filled from the back', [(K, 'array_of b.flags s', 'array_of ((List.rev : int list -> int list) b.flags) s')]),
 'A29': ('code', 'the two figures change places', CODE['flags and years exchanged']),
 'A30': ('run', 'rows and columns of the images change places', [(R, 'let down = int () in let across = int () in\n  { covers', 'let across = int () in let down = int () in\n  { covers')]),
 'A31': ('both', 'the west side of a map pixel is projected, not its centre', [(S, FLAT, f'Sphere.flat (Outline_exact.degree ()) {{ x = {SPOT}; y = (Centre.degrees f r c).y }}'),
     (L, 'l * scale () - units f.left * stretch - units (half f.wide) * stretch', 'l * scale () - units f.left * stretch'),
     (L, 'let p = Centre.degrees f r c in scales (); scale_def ()', 'let o = Centre.degrees f r c in let p : point = { x = Bigint.( - ) o.x (units (half f.wide)); y = o.y } in Exact.apart o.x (units (half f.wide)) (stretch f r); scales (); scale_def ()'),
     (L, 'Side.south_def f l; spot_def f r c; Sphere.flat_def d p;', 'Side.south_def f l; spot_def f r c; Sphere.flat_def d { x = Bigint.( - ) p.x (units (half f.wide)); y = p.y };'),
     (L, 'Sphere.flat_def d (Centre.degrees f r c); Sphere.flat_def d (Centre.degrees f r b);', 'let p = Centre.degrees f r c in let o = Centre.degrees f r b in Sphere.flat_def d { x = Bigint.( - ) p.x (units (half f.wide)); y = p.y }; Sphere.flat_def d { x = Bigint.( - ) o.x (units (half f.wide)); y = o.y };'),
     (K, 'b.west_ = Bigint.( + ) (Bigint.( * ) (units t.frame.left) (stretch t.frame r)) b.step', 'b.west_ = Bigint.( * ) (units t.frame.left) (stretch t.frame r)'),
     (K, 'west_ = Bigint.( + ) (Bigint.( * ) (units t.frame.left) s) step', 'west_ = Bigint.( * ) (units t.frame.left) s')]),
 'A32': ('both', 'the north side of a map pixel is projected, not its centre', [(S, FLAT, f'{{ x = ({FLAT}).x; y = Bigint.( / ) (Bigint.( * ) (Bigint.( + ) (Centre.degrees f r c).y (units (half f.high))) (Sphere.great ())) (Outline_exact.degree ()) }}'),
     (L, 'units f.top * Sphere.great () - units (half f.high) * Sphere.great () - (l + 1Z)', 'units f.top * Sphere.great () - (l + 1Z)'),
     (L, 'Exact.quotient (Bigint.( * ) p.y (Sphere.great ())) d (Bigint.add l 1Z)', 'Exact.apart p.y (Bigint.neg (units (half f.high))) (Sphere.great ()); Exact.quotient (Bigint.( * ) (Bigint.( + ) p.y (units (half f.high))) (Sphere.great ())) d (Bigint.add l 1Z)')]),
 'A33': ('both', 'longitude is not narrowed with the latitude', [(S, FLAT, f'{{ x = Bigint.( / ) (Bigint.( * ) (Centre.degrees f r c).x (Sphere.great ())) (Outline_exact.degree ()); y = ({FLAT}).y }}'),
     (L, 'Bigint.( * ) (Sphere.great ()) (cosine_of f r)', 'Bigint.( * ) (Sphere.great ()) (let _r = r in let _f = f in Sphere.one ())'),
     (L, 'Exact.regroup (units f.left) (Bigint.of_int c) (units (half f.wide)) (stretch f r) (Sphere.great ()) (cosine_of f r); Exact.regroup p.x 0Z 0Z 0Z (Sphere.great ()) (cosine_of f r); Exact.quotient (Bigint.( * ) p.x (stretch f r)) (scale ()) l',
      'let one = Sphere.one () in Sphere.one_def (); Exact.regroup (units f.left) (Bigint.of_int c) (units (half f.wide)) (stretch f r) (Sphere.great ()) one; Exact.regroup p.x 0Z 0Z 0Z (Sphere.great ()) one; Exact.regroup l 0Z 0Z 0Z d one; let n = Bigint.( * ) p.x (Sphere.great ()) in Exact.quotient n d l; let m = Bigint.( * ) l d in (if Bigint.( <= ) m n then Exact.order m n one else begin Exact.order (Bigint.( + ) n 1Z) m one; Exact.apart (Bigint.( + ) n 1Z) n one end)'),
     (L, 'Exact.above (Sphere.great ()) (cosine_of f r)', 'Sphere.one_def (); Exact.above (Sphere.great ()) (Sphere.one ())'),
     (K, 'Exact.above (Sphere.great ()) (cosine_of f r)', 'Sphere.one_def (); Exact.above (Sphere.great ()) (Sphere.one ())')]),
 'A34': ('both', 'level with another class is not enough', BOTH['level is not enough']),
 'A35': ('both', 'a crop that is sown later is kharif', [(S, 'k = 8 || k = 10', 'k = 8 || k = 9 || k = 10'), (S, 't.n8 + t.n10', 't.n8 + t.n9 + t.n10')]),
 'A36': ('both', 'a year counts by its pixels with data', two('under = Bigint.of_int (valid t) }', 'under = (let _t = t in 1Z) }', S)),
 'A37': ('both', 'maps that begin west of Greenwich or south of the equator are refused', two('0 < f.wide.m && 0 < f.high.m', '0 < f.wide.m && 0 < f.high.m && 0 < f.left.m && 0 < f.top.m', S)),
 'A38': ('both', 'maps of more than 10,000 rows or columns are refused', two('t.raster.across <= 1_000_000 && 1 <= t.raster.down && t.raster.down <= 1_000_000', 't.raster.across <= 10_000 && 1 <= t.raster.down && t.raster.down <= 10_000', S)),
 'A39': ('both', 'a year counts as seen only with a pixel of kharif', two('(if 0 < valid t then 1 else 0) + years rest', '(if 0 < amount t Kharif then 1 else 0) + years rest', S)),
 'A40': ('both', 'the west side belongs to the pixel before', [*BOTH['a side belongs to the west'], *[(f, w, one_more(w), 'all') for f in (L, K) for w in (WEST, EAST)],
     (K, '{w : number | w = Centre.west g q}', '{w : number | w = Bigint.( + ) (Centre.west g q) 1Z}'), (K, '{w : number | w = Centre.west g (q + 1)}', '{w : number | w = Bigint.( + ) (Centre.west g (q + 1)) 1Z}')]),
 'BC1': ('code', 'columns from the column with its centre just on the west side are left out', [(K, B, B.replace('Exact.first n step', one_more('(Exact.first n step)')))]),
 'BC2': ('code', 'the list goes into the array backwards', [(K, 'array_of b.' + x + ' s', 'array_of ((List.rev : int list -> int list) b.' + x + ') s') for x in ('flags', 'counts')]),
 'BC3': ('code', 'maps with more than 20,000 columns stop the program', [(K, '| None ->\n    ghost_ (good_def i; satisfies_def i Place', '| None ->\n    (match i.covers with t :: _ when 20_000 < t.raster.across -> failwith "too wide" | _ -> ());\n    ghost_ (good_def i; satisfies_def i Place')]),
 'BC4': ('code', 'the unknown crop and the later one change places', [(K, 'ls 5 6 7 8', 'ls 9 6 7 8')]),
 'BC5': ('code', 'an image pixel is one column wider', [(K, WEST + ' ' + EAST, WEST + ' (Centre.west g (q + 2))')]),
 'BC6': ('code', 'plantation is no data', [(K, 'if v = 13 then 6 else if', 'if v = 13 then 0 else if')]),
 'BC7': ('code', 'maps on other grids are refused for their numbers', [(K, 'then Some Frames', 'then Some Numbers')]),
 'BC8': ('run', 'half the width and half the height change places', RUN['half the width and half the height exchanged']),
 'BC9': ('code', 'the rows of the maps begin one lower in an image pixel', [(K, 'let top = row_cut t north in', 'let top = let k = row_cut t north in if k < t.raster.down then k + 1 else k in')]),
 'BC10': ('code', 'each year is counted with the map of the first', [(K, 'tally_of g t u p q top bottom ls :: tallies_of', 'tally_of g t t p q top bottom ls :: tallies_of')]),
 'BB1': ('both', '14 is trees too', two('if v = 13 then 6', 'if v = 13 || v = 14 then 6', S, K)),
 'BB2': ('both', 'a crop that is sown later counts with kharif', two('k = 8 || k = 10 || k = 11', 'k = 8 || k = 9 || k = 10 || k = 11', S)),
 'BB3': ('both', 'a grid with whole degrees in it is refused', two('-99 <= x.e && x.e <= 100', '-99 <= x.e && x.e < 0', S)),
 'BB4': ('both', 'maps north of 60 degrees are refused', two('Bigint.( < ) 0Z (cosine_of f (n - 1))', 'Bigint.( < ) 500000000000000000000000Z (cosine_of f (n - 1))', S)),
 'BB5': ('both', 'a year counts by its pixels with data', two('under = Bigint.of_int (valid t) }', 'under = 1Z }', S)),
 'BB6': ('both', 'all rows of the maps are projected with the cosine of the first', [(S, ': point = ' + FLAT, f': point = {{ x = ({FLAT.replace("f r c", "f 0 c")}).x; y = ({FLAT}).y }}'),
     (S, '(Bigint.( * ) (Centre.degrees f r 0).y', '(Bigint.( * ) (Centre.degrees f 0 0).y'),
     (L, '(units (half f.wide)) (stretch f r))))} = let d = Outline_exact.degree () in let p = Centre.degrees f r c in',
      '(units (half f.wide)) (stretch f r))))} = let d = Outline_exact.degree () in let p = Centre.degrees f 0 c in Sphere.flat_def d (Centre.degrees f r c);'),
     (L, 'cosine_of_def f r; Centre.degrees_def f r c; Centre.degrees_def f r 0;', 'cosine_of_def f r; Centre.degrees_def f 0 c; Centre.degrees_def f 0 0;')]),
 'BB7': ('both', 'images that begin north or west of the corner of the grid are refused', two('| Place, _ -> Cells_spec.good_part i.images', '| Place, _ -> Cells_spec.good_part i.images && 0 <= i.images.row && 0 <= i.images.col', S)),
 'BB8': ('both', 'maps of more than 20,000 columns are refused', two('t.raster.across <= 1_000_000 && 1 <= t.raster.down', 't.raster.across <= 20_000 && 1 <= t.raster.down', S)),
 'BB9': ('both', 'maps with one column are refused as not on one grid', two('t.raster.across = across && t.raster.down', 't.raster.across = across && 2 <= across && t.raster.down', S)),
 'BB10': ('both', 'the years with data are given for cropland pixels only', [(S, 'Seen -> years l', 'Seen -> (if is_cropland l then years l else 0)'), (K, 'let seen = years l in', 'let seen = if is_cropland l then years l else 0 in')]),
}
def change(path, a, b, all_=''):
    """Puts [b] for [a] once, or everywhere, wherever the lines of the file are broken."""
    s = path.read_text(); n = re.sub(r'\s+'.join(map(re.escape, a.split())), lambda _: b.strip(), s, count=0 if all_ or a ==
        '2025' else 1)
    assert n != s, f'{path.name}: {a} is not there'; path.write_text(n)
def vox(where, *a): return subprocess.run([str(native / 'areas/voxc'), '-O3', *a], cwd=where, capture_output=True, text=True)
def build(changes):
    """What finds the changes, or None. What comes before the first changed file is taken as it is compiled."""
    with tempfile.TemporaryDirectory(dir=out) as t:
        t = pathlib.Path(t); first = min([names.index(f) for f, *_ in changes if f in names], default=len(names))
        for m in [*base, *(n[:-3] for n in names[:first])]:
            for e in ('.cmi', '.cmx', '.o'): (t / (m + e)).symlink_to(out / (m + e))
        for f in [*names, 'run.ml', 'edges.ml']: shutil.copy(here / f, t)
        for f, *c in changes: change(t / f, *c)
        for f in names[first:]:
            r = vox(t, '-c', f); text = r.stdout + r.stderr
            if r.returncode:
                return ('proof' if 'could not be proved' in text or 'solver timed out' in
                    text else 'not total' if 'expected to be total' in text else 'ERROR'), f, text
        for f in ('edges', 'run'):
            r = vox(t, *(m + '.cmx' for m in base), *(n[:-3] + '.cmx' for n in names), f + '.ml', '-o', f)
            if r.returncode: return 'ERROR', f, r.stdout + r.stderr
        found = []; r = subprocess.run([str(t / 'edges')], capture_output=True, text=True)
        if r.returncode: found.append(f"known answers ({r.stdout.count('wrong:')})" if 'wrong:' in
            r.stdout else 'known answers (stopped)')
        r = subprocess.run([str(python), str(here / 'test.py'), '240', '1', str(t / 'run')], capture_output=True, text=True)
        if r.returncode:
            found.append('second program' if 'differ: [(' in r.stdout else 'second program (stopped)' if 'CalledProcessError' in
                r.stderr else 'ERROR in test.py ' + r.stdout[-300:] + r.stderr[-300:])
        return ('test', ' and '.join(found), '') if found else None
def main():
    only = sys.argv[2:]; kinds = sys.argv[1:2] or ['code', 'both', 'run', 'reviews']; bad = 0; r = build([])
    if r: sys.exit(f'the unchanged files fail: {r}')
    with ThreadPoolExecutor(2) as pool:
        for kind in kinds:
            table = {k: v for k, v in {'code': CODE, 'both': BOTH, 'run': RUN, 'reviews': {f'{n}, {w}, {what}': c for n, (w, what, c) in
                REVIEWS.items()}}[kind].items() if not only or k in only}; count = {}
            for name, r in zip(table, pool.map(build, table.values())):
                good = r is not None and 'ERROR' not in r[0] + r[1] and (kind != 'code' and ', code,' not in name or r[0] != 'test'); bad += not good
                count[r and r[0]] = count.get(r and r[0], 0) + 1
                print(f'{kind}: {name}:', 'NOT FOUND' if r is None else f'{r[0]}, {r[1]}' + (' line ' + r[2].split('line ')[1].split(',')[0] if 'line ' in r[2] else '') + ('' if good else r[2][:600]),
                    flush=True)
            print(f'{kind}: {len(table)} changes, found by', count)
    print('not found or in error:', bad); sys.exit(bad > 0)
main()
