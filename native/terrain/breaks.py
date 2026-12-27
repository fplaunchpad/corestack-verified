"""Deliberate mistakes in the labels of terrain and land cover. Vox has to reject each, with a proof that
fails. Those in LEFT are accepted, and say what no proof here can see. Those in RUNNER are for the part
that is not proved, and compare.py has to notice them. Needs terrain/build.sh first, and the centres of
zone 8 in zone8.txt.
usage: breaks.py [PART OF A NAME] [FOLDER OF THE BUILD]"""
import pathlib, shutil, subprocess, sys, tempfile
from concurrent.futures import ThreadPoolExecutor
here = pathlib.Path(__file__).resolve().parent; root = next(p for p in here.parents if (p/'native/areas').is_dir())
built = pathlib.Path(sys.argv[2]).resolve() if len(sys.argv) > 2 else root/'native/build/terrain-vox'
FILES = ['terrain_spec', 'terrain_laws', 'terrain_zone', 'terrain_labels', 'terrain_meaning']
D, L, Z, T, M = FILES
CODE_TIE = '  | Latest -> if c <> 0 then c else if b <> 0 then b else a\n'
CHANGES = {
 # landforms and groups, in the code and in the definition
 'code: plains and slopes exchanged': (Z, 'let here = match s with Plains -> 1 | Slopes -> 0', 'let here = match s with Plains -> 0 | Slopes -> 1'),
 'code: another answer for no landform': (Z, 'answers = kinds; other = -1 }', 'answers = kinds; other = 2 }'),
 'code: no landform is other terrain': (Z, '    if k < 0 then 14', '    if k < 0 then 10'),
 'code: other terrain is the other side': (Z, '    else 10\n', '    else 9\n'),
 'code: land outside is no data': (Z, '  end else 15\n\nlet[@inline] (value', '  end else 14\n\nlet[@inline] (value'),
 'definition: landform 3 is a valley': [(D, 'item o 2 = 2', 'item o 2 = 3'), (D, 'let o = [: 3; 3; 2;', 'let o = [: 3; 3; 3;')],
 'definition: plantation is no trees': [(D, '&& item o 12 = 6}', '&& item o 12 = 3}'), (D, '3; 6 :] in', '3; 3 :] in')],
 'definition: plains and slopes exchanged': (D, 'match side with Plains -> 1 | Slopes -> 0', 'match side with Plains -> 0 | Slopes -> 1'),
 # one class for three years
 'code: the largest number wins a tie': (Z, 'else if ab <= c then ab else c', 'else if ab <= c then c else ab'),
 'code: the first year wins a tie': (Z, CODE_TIE, CODE_TIE.replace('c <> 0 then c else if b <> 0 then b else a', 'a <> 0 then a else if b <> 0 then b else c')),
 'code: two years without data win': (Z, 'if a <> 0 && (a = b || a = c) then a', 'if a = b || a = c then a'),
 'code: class 13 has no vote': (Z, '  if 1 <= v && v <= 13 then v else 0', '  if 1 <= v && v <= 12 then v else 0'),
 'code: a tie of two years gives a class': (Z, '    else 0\n\nlet kind_table', '    else a\n\nlet kind_table'),
 'definition: the oldest year wins a tie': [(D, 'item o 0 = 2 && item o 1 = 1 && item o 2 = 0', 'item o 0 = 0 && item o 1 = 1 && item o 2 = 2'), (D, '[: 2; 1; 0 :]', '[: 0; 1; 2 :]')],
 'definition: 14 has a vote': [(D, 'r.high = 13}', 'r.high = 14}'), (D, 'high = 13 }', 'high = 14 }')],
 'definition: a tie without a class takes the smallest': (D, 'if Mode.mode y downward 0 = m then m else 0', 'm'),
 # land without a class
 'code: land without a class is left out always': (T, 'if empty then get t 12 + (if own then 0 else get t 13) else 0 in', '0 in'),
 'code: the other side without a class is forgotten': (T, 'get t 12 + (if own then 0 else get t 13) else 0', 'get t 12 else 0'),
 'code: one year with data is not enough': (Z, 'let mapped = (1 <= a && a <= 13) || (1 <= b && b <= 13)', 'let mapped = (1 <= a && a <= 13) && (1 <= b && b <= 13)'),
 # the zone
 'code: the zone is not checked': (Z, '  Iarray.length z = n && check_rows s t m z n\n', '  true\n'),
 'code: one pixel of each row is not checked': (Z, 'value z r i = wanted_of s t m r i && check_row s t m z r i', '(i = 0 || value z r i = wanted_of s t m r i) && check_row s t m z r i'),
 'code: a year twice': (Z, 'code_of s t (l <> 15) l (value m.a r i) (value m.b r i) (value m.c r i)', 'code_of s t (l <> 15) l (value m.a r i) (value m.a r i) (value m.c r i)'),
 'code: the outline of a year is not compared': (Z, 'out = (value m.b r i = 15) && out = (value m.c r i = 15) && check', 'out = (value m.b r i = 15) && check'),
 'code: areas that are too few are accepted': (Z, '&& Iarray.length m.ground = n\n', '\n'),
 'both: no outlines are compared': [(Z, '''  (at m.relief r i = 15) = (at m.a r i = 15) && (at m.relief r i = 15) = (at m.b r i = 15)
  && (at m.relief r i = 15) = (at m.c r i = 15)''', '  true'),
   (Z, 'out = (value m.a r i = 15) && out = (value m.b r i = 15) && out = (value m.c r i = 15) && check', 'check')],
 'both: rows of another length are accepted': [(Z, '    width z (n - 1) = width m.relief (n - 1) && row_holds', '    row_holds'), (Z, 'width_of z r = w && check_row s t m z r w', 'check_row s t m z r w')],
 # areas and divisors
 'code: hill slopes are not in the whole': (T, 'let w = a0 + a1 + a2 + a3 + a4 in', 'let w = a0 + a1 + a2 + a3 in'),
 'code: two kinds exchanged': (T, 'let p = [: a0; a1; a2; a3; a4 :]', 'let p = [: a1; a0; a2; a3; a4 :]'),
 'code: landform 14 left out of a sum': (T, 'if g = 0 then 0\n  else\n    let v', 'if g <= 1 then 0\n  else\n    let v'),
 'code: the divisor is the side alone always': (T, 'if own then 0 else get t 9 in', '0 in'),
 'code: built-up land and water are left out': (T, '+ get t 8 + get t 11 + nine', '+ get t 11 + nine'),
 'code: the total of the landforms on a side': (T, 'finish slopes (match s with Plains -> 7 | Slopes -> 3) cs (r.least < size) yes sure p w t.all x', 'finish slopes (match s with Plains -> 7 | Slopes -> 3) cs (r.least < size) yes sure p w w x'),
 'definition: hill slopes twice in the whole': (D, '&& w = item p 0 + item p 1 + item p 2 + item p 3 + item p 4\n', '&& w = item p 0 + item p 1 + item p 2 + item p 3 + item p 4 + item p 4\n'),
 'both: the divisor lacks two crops': [(D, '&& w = item p 0 + item p 1 + item p 2 + item p 3 + item p 4 + item p 5', '&& w = item p 0 + item p 2 + item p 3 + item p 4 + item p 5'), (T, 'let w = a1 + a2 + a3 + a4', 'let w = a1 + a3 + a4')],
 # shares
 'code: a share is rounded to the nearest': (T, 'Shares.share_of Rounding.Down', 'Shares.share_of Rounding.Nearest'),
 'code: a share of nothing is 0': (T, 'Shares.Per_ten_thousand p w (-1) in\n  ghost_ (share_def', 'Shares.Per_ten_thousand p w 0 in\n  ghost_ (share_def'),
 'both: shares are rounded to the nearest': [(D, 'Shares.is_share Rounding.Down', 'Shares.is_share Rounding.Nearest'), (T, 'Shares.share_of Rounding.Down', 'Shares.share_of Rounding.Nearest')],
 # the nearest centre
 'code: the last of equals': (T, 'Best.best_by smallest at no_key f g (Iarray.length cs)\n\nlet (second_of', 'Best.best_by { smallest with largest = true } at no_key f g (Iarray.length cs)\n\nlet (second_of'),
 'code: the slopes use another share': (T, 'let p = if slopes then (if j = 0 then 0 else if j = 1 then 2 else 5) else j in', 'let p = if slopes then (if j = 0 then 0 else if j = 1 then 2 else 4) else j in'),
 'code: the last centre is not looked at': (T, 'Best.best_by smallest at no_key f g (Iarray.length cs)\n\nlet (second_of', 'Best.best_by smallest at no_key f g (Iarray.length cs - 1)\n\nlet (second_of'),
 'code: distances are not squared': (T, '  Arith.mul y y\n', '  y\n'),
 'definition: the farthest centre': [(D, 'not r.largest', 'r.largest'), (D, 'largest = false', 'largest = true')],
 'definition: distances are not squared': (D, 'if x < 0 then Arith.times (- x) (- x) else Arith.times x x', 'if x < 0 then - x else x'),
 'both: the square of a negative number is negative': [(D, 'if x < 0 then Arith.times (- x) (- x)', 'if x < 0 then - (Arith.times (- x) (- x))'), (T, '  Arith.mul y y\n', '  if x < 0 then - (Arith.mul y y) else Arith.mul y y\n')],
 'both: the first centre is not looked at': [(D, '  if 0 <= i && i < Iarray.length cs then\n    let j : {i : int | 0 <= i && i < Iarray.length cs} = i in\n    let c : int iarray = Iarray.Refined.get cs j in\n    distance', '  if 0 < i && i < Iarray.length cs then\n    let j : {i : int | 0 <= i && i < Iarray.length cs} = i in\n    let c : int iarray = Iarray.Refined.get cs j in\n    distance'),
   (T, '  if 0 <= i && i < Iarray.length cs then begin\n    ghost_ (Terrain_laws.point', '  if 0 < i && i < Iarray.length cs then begin\n    ghost_ (Terrain_laws.point')],
 'definition: a tie of the best goes by a key': [(D, 'r.tie === Best.First', 'r.tie === Best.Smallest_key'), (D, 'tie = Best.First', 'tie = Best.Smallest_key'), (D, 'let[@def] no_key (i : int) = 0', 'let[@def] no_key (i : int) = - i')],
 # gap and slack
 'code: the gap to the nearest itself': (T, 'if i = k then -1 else far_of slopes size x cs real i in', 'far_of slopes size x cs real i in'),
 'code: the gap the wrong way round': (T, 'far_of slopes size x cs real s - far_of slopes size x cs real label in', 'far_of slopes size x cs real label - far_of slopes size x cs real s in'),
 'both: the gap is to the first centre': [(D, '  let s : int = second slopes x cs k in\n  if', '  let s : int = 0 in\n  if'), (T, 'let s = second_of slopes size x cs real label in', 'let s = 0 in')],
 'code: a label is always safe': (T, 'let safe = sure && is_safe slopes size x cs real label (Iarray.length cs) in', 'let safe = sure in'),
 'code: an equal lead is safe': (T, '(i = k || slack_to_of slopes x cs k i < far_of', '(i = k || slack_to_of slopes x cs k i <= far_of'),
 'both: only the first centre is looked at for safety': [(D, '    && safe slopes x cs k (n - 1)\n', '\n'), (T, '    && is_safe slopes size x cs real k i\n', '\n')],
 # which watersheds, and what is accepted
 'code: the least area itself gets a label': (T, '  r.least < size && 0 <= label && Mode.is_listed', '  r.least <= size && 0 <= label && Mode.is_listed'),
 'code: slopes by the list of the plains': (T, 'side_figures Slopes r c.of_slopes c.with_slopes', 'side_figures Slopes r c.of_slopes c.with_plains'),
 'code: 101 centres': (T, '1 <= n && n <= 100 && check_points', '1 <= n && n <= 101 && check_points'),
 'code: no centre': (T, '1 <= n && n <= 100 && check_points', '0 <= n && n <= 100 && check_points'),
 'code: coordinates up to 100,000': (T, '0 <= v && v <= 10_000 && check', '0 <= v && v <= 100_000 && check'),
 'both: no centre is accepted': [(D, '1 <= Iarray.length cs && Iarray.length cs <= 100', 'Iarray.length cs <= 100'), (T, '1 <= n && n <= 100 && check_points', 'n <= 100 && check_points')],
 'both: coordinates without a limit': [(D, '0 <= item c (n - 1) && item c (n - 1) <= 10_000 && coordinates', '0 <= item c (n - 1) && coordinates'), (T, '0 <= v && v <= 10_000 && check', '0 <= v && check')],
 'both: ten times as much ground': [(T, 'most_ground (u : unit) = 400_000_000_000_000', 'most_ground (u : unit) = 4_000_000_000_000_000'), (T, 'if forms.all <= 400_000_000_000_000 && relief.all <= 400_000_000_000_000', 'if forms.all <= 4_000_000_000_000_000 && relief.all <= 4_000_000_000_000_000')],
 # refusals
 'code: a refusal looks like an answer': (T, '    end else refused r c m size none none 1\n', '    end else refused r c m size none none 0\n'),
 'code: bad input is called a wrong zone': (T, '    end else refused r c m size none none 1\n', '    end else refused r c m size none none 2\n'),
 'code: a refused label is 0': (T, 'shares = a; label = -1;', 'shares = a; label = 0;'),
 'code: a refusal has fewer shares': (T, 'plains = seven; slopes = seven }', 'plains = seven; slopes = blank_of 5 }'),
 'code: everything is refused': (T, '  if check_centres c && check_shaped m then begin', '  if check_centres c && check_shaped m && size < 0 then begin'),
 'both: the least area itself gets a label': [(T, '  r.least < size && 0 <= label && Mode.listed', '  r.least <= size && 0 <= label && Mode.listed'), (T, '  r.least < size && 0 <= label && Mode.is_listed', '  r.least <= size && 0 <= label && Mode.is_listed')],
 'both: built-up land and water are not in the divisor': [(D, '    + Zone.area z a 8 n + Zone.area z a 11 n', '    + Zone.area z a 11 n'), (T, '+ get t 8 + get t 11 + nine', '+ get t 11 + nine')],
 'both: the slopes use one crop for shrub': [(D, 'if j = 0 then 0 else if j = 1 then 2 else 5', 'if j = 0 then 0 else if j = 1 then 3 else 5'), (T, 'let p = if slopes then (if j = 0 then 0 else if j = 1 then 2 else 5)', 'let p = if slopes then (if j = 0 then 0 else if j = 1 then 3 else 5)'), (T, 'let y = get x (if slopes then (if j = 0 then 0 else if j = 1 then 2 else 5)', 'let y = get x (if slopes then (if j = 0 then 0 else if j = 1 then 3 else 5)')],
 'both: a slack without the 2 for each share': [(D, '(if y <= b then b - y else y - b) + 2)', '(if y <= b then b - y else y - b) + 1)'), (T, '(if y <= b then b - y else y - b) + 2)', '(if y <= b then b - y else y - b) + 1)')],
 'both: land without a class is counted when it should not be': [(D, 'if empty then', 'if not empty then'), (T, 'if empty then get t 12 +', 'if not empty then get t 12 +'), (T, 'v = (if empty then', 'v = (if not empty then')],
 'both: other terrain is land without a landform': [(D, '    else 10\n  else 15', '    else 14\n  else 15'), (Z, '    else 10\n', '    else 14\n')],
 # one mistake in the definition and in the code
 'code: every zone is called wrong': [(T, 'if check_holds Plains r.tie m p && check_holds Slopes r.tie m s then begin', 'if size < min_int && check_holds Plains r.tie m p && check_holds Slopes r.tie m s then begin')],
 'both: the shares of barren land and two crops exchanged': [(D, 'item p 0 = Zone.area z a 1 n && item p 1 = Zone.area z a 2 n &&', 'item p 0 = Zone.area z a 2 n && item p 1 = Zone.area z a 1 n &&'), (T, 'let p = [: a1; a2; a3;', 'let p = [: a2; a1; a3;')],
 'both: the shares of slopes and plains exchanged': [(D, 'item p 0 = kind_area z a n 0 15 && item p 1 = kind_area z a n 1 15', 'item p 0 = kind_area z a n 1 15 && item p 1 = kind_area z a n 0 15'), (T, 'let p = [: a0; a1; a2;', 'let p = [: a1; a0; a2;')],
 'both: a slack without the distance of the centres': [(D, '(2 * (if a <= b then b - a else 0) + (if y', '(0 + (if y'), (T, '(2 * (if a <= b then b - a else 0) + (if y', '(0 + (if y')],
 'both: a slack without the second centre': [(D, ' + (if y <= b then b - y else y - b) + 2)', ' + 2)'), (T, ' + (if y <= b then b - y else y - b) + 2)', ' + 2)')],
 'both: the slack the wrong way round': [(D, 'slack slopes x c d (Iarray.length c)\n  else -1', 'slack slopes x d c (Iarray.length c)\n  else -1'), (T, 'slack_of slopes x c (Iarray.Refined.get cs i) (Iarray.length c)', 'slack_of slopes x (Iarray.Refined.get cs i) c (Iarray.length c)')],
 'both: nothing is ever safe': [(T, '  ghost_ (safe_def slopes x cs k n);\n  if n = 0 then true', '  ghost_ (safe_def slopes x cs k n);\n  if n = 0 then false'), (D, '    && safe slopes x cs k (n - 1)\n  else true', '    && safe slopes x cs k (n - 1)\n  else false')],
 'both: no side ever gets a label': [(T, '  r.least < size && 0 <= label && Mode.listed', '  false && r.least < size && 0 <= label && Mode.listed'), (T, '  r.least < size && 0 <= label && Mode.is_listed', '  false && r.least < size && 0 <= label && Mode.is_listed')],
 'both: at most three centres': [(D, 'Iarray.length cs <= 100', 'Iarray.length cs <= 3'), (T, '1 <= n && n <= 100 && check', '1 <= n && n <= 3 && check')],
 'both: 400 square centimetres at most': [(T, 'let[@def transparent] most_ground (u : unit) = 400_000_000_000_000', 'let[@def transparent] most_ground (u : unit) = 400'), (T, 'if forms.all <= 400_000_000_000_000 && relief.all <= 400_000_000_000_000', 'if forms.all <= 400 && relief.all <= 400')],
 'both: no maps are accepted': [(Z, '  Iarray.length m.a = Iarray.length m.relief &&', '  false && Iarray.length m.a = Iarray.length m.relief &&'), (Z, '  Iarray.length m.a = n && Iarray.length m.b = n', '  false && Iarray.length m.a = n && Iarray.length m.b = n')],
 'both: no coordinate of 10,000': [(D, 'item c (n - 1) <= 10_000 && coordinates', 'item c (n - 1) <= 9_999 && coordinates'), (T, 'v <= 10_000 && check_coordinates', 'v <= 9_999 && check_coordinates')],
 'both: a share of nothing is 0': [(D, 'Per_ten_thousand part whole (-1) q', 'Per_ten_thousand part whole 0 q'), (T, 'Per_ten_thousand p w (-1) in', 'Per_ten_thousand p w 0 in')],
 'both: the distance without the first share': [(D, '    distance slopes x c (n - 1) + square (item x (place slopes (n - 1)) - item c (n - 1))', '    distance slopes x c (n - 1) + (if n = 1 then 0 else square (item x (place slopes (n - 1)) - item c (n - 1)))'), (T, 'distance_of slopes x c j fewer + square_of (get x p - get c j)', 'distance_of slopes x c j fewer + (if n = 1 then 0 else square_of (get x p - get c j))')],
 'both: plantation is no class': [(D, 'let[@def] is_class (v : int) = 1 <= v && v <= 13', 'let[@def] is_class (v : int) = 1 <= v && v <= 12'), (Z, 'let mapped = (1 <= a && a <= 13) || (1 <= b && b <= 13) || (1 <= c && c <= 13) in', 'let mapped = (1 <= a && a <= 12) || (1 <= b && b <= 12) || (1 <= c && c <= 12) in')],
 'both: the areas of slopes and plains exchanged': [(D, 'if terrain (g - 1) = k then', 'if terrain (g - 1) = (if k = 0 then 1 else if k = 1 then 0 else k) then'), (T, 'if terrain_of (g - 1) = k then', 'if terrain_of (g - 1) = (if k = 0 then 1 else if k = 1 then 0 else k) then')],
 'both: the slack over the nearest centre itself': [(T, '(second slopes f.shares cs f.label)\n', 'f.label\n'), (T, 'slack_to_of slopes x cs label s in', 'slack_to_of slopes x cs label label in')],
 'both: a refused label is 0': [(T, 'f.whole = -1 && f.total = -1 && f.label = -1', 'f.whole = -1 && f.total = -1 && f.label = 0'), (T, 'let f = { parts = a; whole = -1; total = -1; shares = a; label = -1;', 'let f = { parts = a; whole = -1; total = -1; shares = a; label = 0;')],
 'both: a refusal is safe': [(T, '&& f.slack = -1 && not f.safe\n', '&& f.slack = -1 && f.safe\n'), (T, 'shares = a; label = -1; gap = -1; slack = -1; safe = false }', 'shares = a; label = -1; gap = -1; slack = -1; safe = true }')],
 'both: a refusal has an area of 0': [(T, '  && f.whole = -1 && f.total = -1 && f.label = -1 && f.gap = -1\n', '  && f.whole = 0 && f.total = 0 && f.label = -1 && f.gap = -1\n'), (T, 'parts = a; whole = -1; total = -1;', 'parts = a; whole = 0; total = 0;')],
 'both: a slack of 2 for each share': [(D, '(2 * (if a <= b then b - a else 0) + (if y <= a then a - y else y - a) + (if y <= b then b - y else y - b) + 2)', '2'), (T, '(2 * (if a <= b then b - a else 0) + (if y <= a then a - y else y - a) + (if y <= b then b - y else y - b) + 2)', '2')],
 'both: terrain label 0 never gets a side': [(T, 'r.least < size && 0 <= label && Mode.listed', 'r.least < size && 1 <= label && Mode.listed'), (T, 'r.least < size && 0 <= label && Mode.is_listed', 'r.least < size && 1 <= label && Mode.is_listed')],
 'both: no coordinate of 0': [(D, 'if 0 < n then 0 <= item c (n - 1) &&', 'if 0 < n then 1 <= item c (n - 1) &&'), (T, '0 <= v && v <= 10_000 && check', '1 <= v && v <= 10_000 && check')],
 'both: a list of plains has five labels or more': [(T, '  good_centres c && shaped m &&', '  5 <= Iarray.length c.with_plains && good_centres c && shaped m &&'), (T, '  if check_centres c && check_shaped m then begin', '  if 5 <= Iarray.length c.with_plains && check_centres c && check_shaped m then begin')],
 'both: a share of nothing is 0, in the laws too': [(D, 'part whole (-1) q', 'part whole 0 q'), (T, 'Per_ten_thousand p w (-1) in', 'Per_ten_thousand p w 0 in'), (L, 'Shares.Per_ten_thousand p w (-1) q', 'Shares.Per_ten_thousand p w 0 q', 2)],
 'both: a share is right or 0': [(D, '  Shares.is_share Rounding.Down Shares.Per_ten_thousand part whole (-1) q', '  (q = 0 && 0 <= part && 0 < whole) || Shares.is_share Rounding.Down Shares.Per_ten_thousand part whole (-1) q'), (L, '  share_def p w q; Shares.most_def Shares.Per_ten_thousand;', '  share_def p w q; Product.at_most_def q w p; if q = 0 then () else begin Shares.most_def Shares.Per_ten_thousand;'), (L, '  Product.at_most_def q w p\n\nlet (join', '  Product.at_most_def q w p end\n\nlet (join'), (T, '  let q = Shares.share_of Rounding.Down Shares.Per_ten_thousand p w (-1) in', '  let q = if 0 <= p && 0 < w then 0 else -1 in ghost_ (Shares.is_share_def Rounding.Down Shares.Per_ten_thousand p w (-1) q);')],
 'both: shrub and trees exchanged': [(D, 'item p 2 = Zone.area z a 3 n\n  && item p 3 = Zone.area z a 4 n && item p 4 = Zone.area z a 5 n && item p 5 = Zone.area z a 6 n', 'item p 2 = Zone.area z a 6 n\n  && item p 3 = Zone.area z a 4 n && item p 4 = Zone.area z a 5 n && item p 5 = Zone.area z a 3 n'), (T, '[: a1; a2; a3; a4; a5; a6; a7 :]', '[: a1; a2; a6; a4; a5; a3; a7 :]')],
 'both: the larger of two classes when the third year has none': [(L, '  | Lowest -> lower (lower a b) c\n', '  | Lowest -> if c = 0 && a <> 0 && b <> 0 then (if a <= b then b else a) else lower (lower a b) c\n'), (D, '  | Lowest -> Mode.mode y upward 0', '  | Lowest -> if (1 <= a && a <= 13) && (1 <= b && b <= 13) && not (1 <= c && c <= 13) then Mode.mode y downward 0 else Mode.mode y upward 0'), (Z, '  | Lowest -> if ab = 0 then c else if c = 0 then ab else', '  | Lowest -> if ab = 0 then c else if c = 0 then (if a = 0 then b else if b = 0 then a else if a <= b then b else a) else'), (L, '    wins_def false a b c m a; wins_def false a b c m b; wins_def false a b c m c\n  | Latest', '    let l = most true a b c in facts l; kept_def l;\n    wins_def true a b c l a; wins_def true a b c l b; wins_def true a b c l c;\n    wins_def false a b c m a; wins_def false a b c m b; wins_def false a b c m c\n  | Latest')],
 'both: the slack is always -1': [(T, '&& f.slack = slack_to slopes f.shares cs f.label (second slopes f.shares cs f.label)', '&& f.slack = -1'), (T, 'let slack = slack_to_of slopes x cs label s in', 'let slack = -1 in')],
 'both: only maps without pixels': [(Z, '    width m.a (n - 1) = width m.relief (n - 1) && width m.b', '    width m.relief (n - 1) <= 0 && width m.a (n - 1) = width m.relief (n - 1) && width m.b'), (Z, '    width_of m.a r = w && width_of m.b', '    w <= 0 && width_of m.a r = w && width_of m.b')],
 'both: the distance without trees': [(D, '    distance slopes x c (n - 1) + square (item x (place slopes (n - 1)) - item c (n - 1))', '    distance slopes x c (n - 1) + (if n = 6 then 0 else square (item x (place slopes (n - 1)) - item c (n - 1)))'), (T, 'distance_of slopes x c j fewer + square_of (get x p - get c j)', 'distance_of slopes x c j fewer + (if n = 6 then 0 else square_of (get x p - get c j))')],
 'both: the other side in the divisor the wrong way': [(D, 'if own then 0 else Zone.area z a 9 n)\n', 'if own then Zone.area z a 9 n else 0)\n'), (T, 'v = (if own then 0 else Zone.area z a 9 (Iarray.length z))', 'v = (if own then Zone.area z a 9 (Iarray.length z) else 0)'), (T, 'if own then 0 else get t 9 in', 'if own then get t 9 else 0 in')],
 'both: exactly the most ground is refused': [(T, '<= most_ground ()\n\n(* What input', '< most_ground ()\n\n(* What input'), (T, 'if forms.all <= 400_000_000_000_000 && relief.all <= 400', 'if forms.all < 400_000_000_000_000 && relief.all < 400')],
 'code: a side is safe whatever the terrain is': [(T, 'let safe = sure && is_safe', 'let safe = is_safe')],
 'code: no label is always safe': [(T, 'safe = sure || not possible }', 'safe = true }')],
 'both: a side is safe whatever the terrain is': [(T, 'f.safe = (sure && safe slopes f.shares cs f.label (Iarray.length cs))', 'f.safe = (safe slopes f.shares cs f.label (Iarray.length cs))'), (T, 'let safe = sure && is_safe', 'let safe = is_safe')],
 'both: no label is always safe': [(T, 'f.safe = (sure || not possible))', 'f.safe)'), (T, 'safe = sure || not possible }', 'safe = true }')],
 'both: no label is safe without land to divide by': [(T, 'f.safe = (sure || not possible))', 'f.safe = (sure || not possible || f.whole <= 0))'), (T, 'safe = sure || not possible }', 'safe = sure || not possible || w <= 0 }')],
 'both: no label is never safe': [(T, 'f.safe = (sure || not possible))', 'not f.safe)'), (T, 'safe = sure || not possible }', 'safe = false }')],
 'both: a label that is not in the terrain table is on a list': [(D, '0 <= item list (n - 1) && item list (n - 1) < size && labels_of', '0 <= item list (n - 1) && labels_of'), (T, '0 <= v && v < size && check_labels', '0 <= v && check_labels')],
 'both: -1 is on a list': [(D, '0 <= item list (n - 1) && item list (n - 1) < size && labels_of', 'item list (n - 1) < size && labels_of'), (T, '0 <= v && v < size && check_labels', 'v < size && check_labels')],
 'both: the last terrain label is refused on a list': [(D, 'item list (n - 1) < size && labels_of', 'item list (n - 1) < size - 1 && labels_of'), (T, 'v < size && check_labels', 'v < size - 1 && check_labels')],
 'code: a zone is not looked at': [(T, 'check_holds Plains r.tie m p && check_holds Slopes r.tie m s then', 'check_holds Plains r.tie m p then')],
 'code: good input is called bad': [(T, 'end else refused r c m size p s 2', 'end else refused r c m size none none 1')],
}
# Accepted, because definition and code agree and no law says otherwise.
LEFT = {
 'both: the slack is over the last of equally near second centres': [
   (D, '((((others slopes) x) cs) k) no_key', '((((others slopes) x) cs) k) back'), (D, 'Best.best smallest ((((others', 'Best.best final ((((others'),
   (D, 'let[@def] nearest (slopes', """let[@def] back (i : int) = if 0 <= i then - i else 0

let final : {r : Best.rule | not r.largest && r.tie === Best.Smallest_key && r.range.low = 0
    && r.range.high = 4_611_686_018_427_387_903} =
  { Best.largest = false; tie = Best.Smallest_key; range = { low = 0; high = 4_611_686_018_427_387_903 } }

let[@def] nearest (slopes"""),
   (T, """    if i = k then -1 else far_of slopes size x cs real i in
  let (g @ total) (i : int) : {v : int | v = no_key i} = ghost_ (no_key_def i); 0 in
  Best.best_by smallest at no_key""", """    if i = k then -1 else far_of slopes size x cs real i in
  let (g @ total) (i : int) : {v : int | v = back i} = ghost_ (back_def i); if 0 <= i then - i else 0 in
  Best.best_by final at back"""),
   (L, 'let r = smallest in', 'let r = final in'), (L, 'r at no_key n', 'r at back n', 5)],
}
# Mistakes in the runner. They compile, and compare.py with made-up files has to notice each.
RUNNER = {
 'years in reverse': ('a = year ya; b = year yb; c = year yc;', 'a = year yc; b = year yb; c = year ya;'),
 'years rotated': ('a = year ya; b = year yb; c = year yc;', 'a = year yb; b = year yc; c = year ya;'),
 'the first year twice': ('b = year yb;', 'b = year ya;'),
 'landforms of another place': ('bytes form (w.at / List.length all) n', 'bytes form 0 n'),
 'landforms of 30 m of another watershed': ('let b = List.find (fun b -> b.uid = w.uid) big in', 'let b = List.hd big in'),
 'a tenth of the least area': ('(whole "HECTARES" hectares) * 100_000_000', '(whole "HECTARES" hectares) * 10_000_000'),
 'no least area': ('least = min 4_000_001 (whole "HECTARES" hectares) * 100_000_000', 'least = 0'),
 'count and leave exchanged': ('["count", true; "leave", false]', '["count", false; "leave", true]'),
 'own and both exchanged': ('["own", true; "both", false]', '["own", false; "both", true]'),
 'area and number exchanged': ('["number", true; "area", false]', '["number", false; "area", true]'),
 'latest and nothing exchanged': ('"latest", Latest; "nothing", Nothing]', '"latest", Nothing; "nothing", Latest]'),
 'the same size for all': ('ground } !size in', 'ground } 50_000_000_000 in'),
 'a refused watershed is left out': ('failwith (sprintf "%s: refused, status %d" w.uid o.status)', '()'),
 'the list of slopes is that of the plains': ('with_slopes = one "with_slopes"', 'with_slopes = one "with_plains"'),
 'the outline of the landforms is that of a year': ('let relief : Zone.rows = landforms landform w form_bytes in', "let edge = bytes cover w.at n in let relief : Zone.rows = landforms landform w (String.mapi (fun i c -> if edge.[i] = '\\254' then '\\254' else if c = '\\254' then '\\255' else c) form_bytes) in"),
 'any landform': ('1 <= v && v <= 11 || v = 254 || v = 255', 'v >= 0'),
 'files of any length': ('if In_channel.length ic <> Int64.of_int need', 'if In_channel.length ic < 0L'),
 'years in any order': ('[a; b; c] when a < b && b < c', '[a; b; c]'),
 'a table of any zone': ('if first <> ["zone"; zone;', 'if first <> ["zone"; List.nth first 1;'),
}
def one(item):
    name, change = item
    with tempfile.TemporaryDirectory() as t:
        t = pathlib.Path(t)
        for f in built.iterdir():
            if f.suffix in ('.cmi', '.cmx', '.o') and f.stem not in FILES: shutil.copy(f, t)
        for f in FILES: shutil.copy(here/f'{f}.ml', t)
        if change:
            for part, a, b, *times in change if isinstance(change, list) else [change]:
                p = t/f'{part}.ml'; s = p.read_text()
                if s.count(a) != (times or [1])[0]: return name, 1, f'the text to change is there {s.count(a)} times: {a}'
                p.write_text(s.replace(a, b))
        for f in FILES:
            r = subprocess.run([str(root/'native/areas/voxc'), '-c', f + '.ml'], cwd=t, capture_output=True, text=True)
            if r.returncode: return name, r.returncode, f + ': ' + r.stdout + r.stderr
    return name, 0, ''
def runner(item):
    """Builds the runner with one mistake. Whether compare.py stops with a difference, and what it says."""
    name, (a, b) = item; text = (here/'run.ml').read_text()
    if text.count(a) != 1: return name, None, f'the text to change is there {text.count(a)} times: {a}'
    with tempfile.TemporaryDirectory() as t:
        (pathlib.Path(t)/'run.ml').write_text(text.replace(a, b)); names = (built/'names').read_text().split()
        r = subprocess.run([str(root/'.tools/vox/_install/bin/ocamlopt'), '-extension', 'refinement_types', '-I', str(built), '-I', str(built/'vendor'), '-O3',
            *(str(built/f'{n}.cmx') for n in names), 'run.ml', '-o', 'run'], cwd=t, capture_output=True, text=True)
        if r.returncode: return name, None, r.stderr
        r = subprocess.run([str(root/'.tools/venv/bin/python'), '-B', str(here/'compare.py'), t + '/run', str(built/'zone8.txt'), '600'], capture_output=True, text=True)
    lines = r.stdout.splitlines()
    return name, r.returncode == 1 and bool(lines) and 'parts differ' in lines[-1], ' | '.join(l for l in lines if 'differ 0' not in l and 'expected 0' not in l and ': 0 differ' not in l) or r.stderr[-300:]
if __name__ == '__main__':
    word = sys.argv[1] if len(sys.argv) > 1 else ''
    pick = lambda d: [x for x in d.items() if word in x[0]]
    name, code, out = one(('nothing changed', None))
    if code: sys.exit('the unchanged files do not compile:\n' + out[:600])
    print('accepted    nothing changed')
    bad = 0
    with ThreadPoolExecutor(6) as pool:
        for name, code, out in pool.map(one, pick(CHANGES)):
            ok = code != 0 and ('could not be proved' in out or 'exceeded its resource limit' in out); bad += not ok
            where = next((l for l in out.splitlines() if l.startswith('File')), '')
            print('rejected   ' if ok else 'ACCEPTED   ' if not code else 'OTHER ERROR', name, f'({where[6:]})' if ok else out[:700], flush=True)
        for name, code, out in pool.map(one, pick(LEFT)):
            bad += code != 0
            print('not seen   ' if not code else 'REJECTED OR WRONG', name, out[:500], flush=True)
        if (built/'zone8.txt').exists():
            for name, code, out in pool.map(runner, pick(RUNNER)):
                bad += not code; print('noticed    ' if code else 'NOT NOTICED', 'runner:', name, f'({out[:160]})', flush=True)
        else: bad += 1; print('zone8.txt is missing: the runner is not tried')
    print(f'{len(pick(CHANGES))} mistakes that have to be rejected and {len(pick(LEFT))} that no law sees, {len(pick(RUNNER))} in the runner: {bad} not as stated'); sys.exit(bad > 0)
