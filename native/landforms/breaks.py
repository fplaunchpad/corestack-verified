"""Deliberate mistakes. Vox has to reject those in CHANGES, with a proof that fails, or lean/same.py when a number is not that of the
theorem in Lean. "code": the program alone. "definition": landforms_spec.ml or a contract alone. "both": the two together, and laws where they
say the same words, so that only a law about something else can fail. No proof can see those in LEFT, where the program does
not end or stops, nor those in RUNNER, the part that is not proved: edges.ml or second.py has to. Needs build.sh first, and
Python with rasterio. usage: breaks.py [PART OF A NAME]"""
import pathlib, shutil, subprocess, sys, tempfile
from concurrent.futures import ThreadPoolExecutor
here = pathlib.Path(__file__).resolve().parent; built = here.parent / 'build/landforms'
S, R, M, K, L, W, X, H = 'landforms_spec', 'ring', 'measure', 'limits', 'landforms', 'landforms_laws', 'reach', 'handover'
CHANGES = {
 # rings
 'code: half a disc is one place too wide': (R, '(sum + (look q g t (r + m) (i + o + 1)', '(sum + (look q g t (r + m) (i + o + 2)'),
 'code: the west end is left out': (R, '- look q g t (r + m) (i - o)))', '- look q g t (r + m) (i - o + 1)))'),
 'code: the small disc is not taken away': (R, 'large r i (-k.outer) 0 - disc q g t k.inner k.outer small r i (-k.outer) 0', 'large r i (-k.outer) 0'),
 'code: a missing height counts as 0': (R, 'let h = value g r i in\n  if is_height h then (match q with Cells -> 1 | Heights -> h) else 0', 'let h = value g r i in\n  match q with Cells -> 1 | Heights -> if is_height h then h else 0'),
 'code: beyond the east edge there is nothing to add up': (R, "let k' = if k < w then k else w in", "let k' = if k < w then k else 0 in"),
 'definition: the inner circle belongs to the ring': (S, '&& not (Exact.within k.inner dy dx)', '&& not (Exact.within (k.inner - 1) dy dx)'),
 'definition: rows count from the pixel down': (S, 'let[@def] rec ring_rows (q : count) (g : grid) (k : ring) (r : int) (i : int) (m : int) =\n  if -k.outer <= m', 'let[@def] rec ring_rows (q : count) (g : grid) (k : ring) (r : int) (i : int) (m : int) =\n  if 0 <= m'),
 # positions
 'code: mean less height': (M, 'let v = 10_000 * h + q in', 'let v = q - 10_000 * h in'),
 'code: rounded down': (M, 'let q = Rounding.divide Rounding.Nearest n cells in', 'let q = Rounding.divide Rounding.Down n cells in'),
 'code: millimetres': (M, 'let n = -10_000 * sum in', 'let n = -1_000 * sum in'),
 'code: a ring without heights has the mean 0': (M, 'end else begin ghost_ (is_position_def g k r i (none ())); none () end\n  end', 'end else begin ghost_ (is_position_def g k r i 0); 0 end\n  end'),
 'definition: halves go down': (S, '<= 20_000Z * (of_int cells * of_int h - of_int sum) + of_int cells\n', '< 20_000Z * (of_int cells * of_int h - of_int sum) + of_int cells\n'),
 # sums, spread and places
 'code: missing values are counted': (M, '    if v = none () then row_scan g r (i + 1) n s q\n', '    if v = none () then row_scan g r (i + 1) (Bigint.add n 1Z) s q\n'),
 'code: squares are not squares': (M, '(Bigint.add q (Bigint.mul b b))', '(Bigint.add q b)'),
 'code: the first row is left out': (M, 'scan g 0 0Z 0Z 0Z', 'scan g 1 0Z 0Z 0Z'),
 'code: low without equality': (L, 'if t <= c.low then Low else if c.high <= t then High else Middle\n\nlet (class_of', 'if t < c.low then Low else if c.high <= t then High else Middle\n\nlet (class_of'),
 'code: the two scales exchanged': (L, 'let q = place_at l limit cl u in', 'let q = place_at l limit cl t in'),
 'code: the search stops too early': (M, 'if b = a + 1 then b\n', 'if b <= a + 2 then b\n'),
 'definition: the variance has the wrong sign': (S, 'n * squares - sum * sum', 'sum * sum - n * squares'),
 'definition: a low pixel can lie above a middle one': (S, 'a < 0Z || a * a < c * c * v', 'a < 0Z || a * a > c * c * v'),
 # the limit
 'definition: any limit that is enough': (S, '  && (l.k = 3000 || (is_tenth_power (2999 - l.k) l.before && not (deviates_at_most heights l.before)))', ''),
 'definition: any limit that is not too large': (S, '  && (l.k = 300 || deviates_at_most heights l.step)\n', ''),
 # slope and classes
 'code: east for south': (L, 'let y = length_of south r in', 'let y = length_of east r in'),
 'code: the pixel itself for its neighbour': (L, 'let b = value heights r (i - 1) in', 'let b = value heights r i in'),
 'code: a missing neighbour is not noticed': (L, 'if is_height a && is_height b && is_height c && is_height d then', 'if is_height a && is_height b && is_height c then'),
 'code: outside is without a landform': (L, 'if value zone r i <> 1 then 15', 'if value zone r i <> 1 then 14'),
 'code: one missing position is enough': (L, 'if t = none () || u = none () then 14', 'if t = none () && u = none () then 14'),
 'definition: ridges and valleys exchanged': (S, '  | High, Low -> 9\n  | High, Middle -> 10', '  | High, Low -> 10\n  | High, Middle -> 9'),
 'definition: hill slopes from 6 degrees': (S, 'by_slope slope 5 6 8 1 3', 'by_slope slope 5 6 8 1 2'),
 'definition: no class for a pixel': (S, '  | Low, High -> 3', '  | Low, High -> 0'),
 # maps and answers
 'code: shapes are not compared': (L, 'check_shape m.zone m.heights && check_shape m.slopes m.heights', 'check_shape m.zone m.heights'),
'code: the rings see everything': (L, 'let seen : grid = if r.clip then clipped else m.heights in', 'let seen : grid = m.heights in'),
 'code: the deviation of the positions for that of the heights': (L, 'let relief = sums_for clipped in', 'let relief = sums_for small_position in'),
 # both reviews, and the two at the end: positions also for the pixels outside the zone
 'code: maps with 2,000 rows or more are refused': [(L, 'let from_elevation (r : rule) (m : land_maps) : {a : answer | from_right r m a} =\n  if check_surveyed m then', 'let from_elevation (r : rule) (m : land_maps) : {a : answer | from_right r m a} =\n  if check_surveyed m && Iarray.length m.ground < 2000 then')],
 'code: slopes with width and height exchanged': [(L, 'let v = slope_at m.ground m.east m.south r i in', 'let v = slope_at m.ground m.south m.east r i in')],
 'code: the large position with the tools of the small ring': [(L, '(tools_for seen r.large cells heights)', '(tools_for seen r.small cells heights)')],
 'code: the search for the limit starts at step 1': [(K, 'go 0 2700', 'go 1 2700')],
 'code: the search for the limit ends a step early': [(K, 'go 0 2700 0 (tenth 2700)', 'go 0 2699 0 (tenth 2699)')],
 'code: the limit is made up': [(L, 'Relief -> Limits.find relief', 'Relief -> { k = 1000; step = 0; before = 0 }')],
 'code: a table without its last column': [(R, 'run_of q g r 0 0 (width_of g r + 1)', 'run_of q g r 0 0 (if width_of g r = 0 then 1 else width_of g r)')],
 'code: an empty zone is handed over': [(H, '  z\n\nlet hand_over_from', "  if m' > 0 then [: :] else z\n\nlet hand_over_from")],
 'code: 14 is handed over for 13': [(H, 'let v : Zone.code = value g r i in', 'let v = value g r i in let v : Zone.code = if v = 13 then 14 else v in')],
 'code: the clipped heights are all heights': [(L, 'let v = clip_at m.heights m.zone r i in', 'let v = value m.heights r i in')],
 'code: from elevation the rings see the zone alone': [(L, "let o = landforms r m' in", "let o = landforms { r with clip = true } m' in")],
 'code: a row is a pixel short': [(L, 'Cells.fill cells n one 0 n', 'Cells.fill cells n one 0 (if n = 7 then 6 else n)')],
 'code: a refusal has status 2': [(L, 'let o = { status = 1;', 'let o = { status = 2;')],
 'code: everything is refused': [(L, 'let from_elevation (r : rule) (m : land_maps) : {a : answer | from_right r m a} =\n  if check_surveyed m then', 'let from_elevation (r : rule) (m : land_maps) : {a : answer | from_right r m a} =\n  if check_surveyed m && false then')],
 'code: a refusal has a map of slopes': [(L, 'let a = { found = o; slope_map = empty }', 'let a = { found = o; slope_map = m.ground }')],
 'code: the two positions exchanged in the answer': [(L, 'classes; small_position; large_position; clipped; limit_used = k', 'classes; small_position = large_position; large_position = small_position; clipped; limit_used = k')],
 'code: another limit is shown than used': [(L, 'limit_used = k; shown; relief', 'limit_used = k; shown = { shown with k = 777 }; relief')],
 'code: the slopes are another map': [(L, 'let slopes = slope_map_of m in', 'let slopes : grid = m.area in')],
 'both: heights below -400 m are missing': [(S, 'let[@def transparent] is_height (x : int) = -100_000 <= x', 'let[@def transparent] is_height (x : int) = -40_000 <= x')],
 'both: heights below the sea are missing': [(S, 'is_height (x : int) = -100_000 <= x', 'is_height (x : int) = 0 <= x')],
 'both: width and height exchanged in the slope': [(S, 'square (of_int dx * of_int south) + square (of_int dy * of_int east)', 'square (of_int dx * of_int east) + square (of_int dy * of_int south)')],
 'both: neighbours one pixel apart': [(S, '    25Z * (', '    100Z * (')],
 'both: an undecided slope counts as above': [(S, '(p + 1Z) * d <= 1_000', 'p * d < 1_000')],
 'both: without neighbours it is level': [(S, '(length_at south r))\n  else none ()', '(length_at south r))\n  else 0'),
   (L, '(Exact.ground x y)\n  end else none ()', '(Exact.ground x y)\n  end else 0')],
 'both: two neighbours are enough for a slope': [(S, 'if is_height (at heights r (i + 1)) && is_height (at heights r (i - 1))\n     && is_height (at heights (r + 1) i) && is_height (at heights (r - 1) i)\n  then', 'if is_height (at heights r (i + 1)) && is_height (at heights r (i - 1))\n  then'),
   (S, '(at heights (r + 1) i - at heights (r - 1) i)', '(if is_height (at heights (r + 1) i) && is_height (at heights (r - 1) i) then at heights (r + 1) i - at heights (r - 1) i else 0)'),
   (L, 'if is_height a && is_height b && is_height c && is_height d then begin', 'if is_height a && is_height b then begin'),
   (L, '(Exact.rise (a - b) (c - d) x y)', '(Exact.rise (a - b) (if is_height c && is_height d then c - d else 0) x y)'),
   (L, 'let n = Exact.rise (at heights r (i + 1) - at heights r (i - 1)) (at heights (r + 1) i - at heights (r - 1) i)', 'let n = Exact.rise (at heights r (i + 1) - at heights r (i - 1)) (if is_height (at heights (r + 1) i) && is_height (at heights (r - 1) i) then at heights (r + 1) i - at heights (r - 1) i else 0)')],
 'both: places on the circle are outside': [(S, 'of_int dy * of_int dy <= of_int radius', 'of_int dy * of_int dy < of_int radius')],
 'both: a half goes down': [(S, '<= 20_000Z * (of_int cells * of_int h - of_int sum) + of_int cells', '< 20_000Z * (of_int cells * of_int h - of_int sum) + of_int cells'),
   (S, '    && 20_000Z * (of_int cells * of_int h - of_int sum) < 2Z', '    && 20_000Z * (of_int cells * of_int h - of_int sum) <= 2Z'),
   (M, 'of_int n = -10_000Z * of_int sum', 'of_int n = 10_000Z * of_int sum'),
   (M, 'of_int t = 10_000Z * of_int h + of_int q', 'of_int t = 10_000Z * of_int h - of_int q'),
   (M, 'let n = -10_000 * sum in', 'let n = 10_000 * sum in'),
   (M, 'let v = 10_000 * h + q in', 'let v = 10_000 * h - q in'),
   (M, '(-10_000_000_000) 1_000_000_000 n', '(-1_000_000_000) 10_000_000_000 n')],
 'both: no half in the index': [(S, '(Exact.shifted k 5)', '(Exact.shifted k 0)'),
   (S, '(Exact.shifted k (-5))', '(Exact.shifted k 0)'),
   (M, '(Exact.shifted k 5)', '(Exact.shifted k 0)'),
   (M, '(Exact.shifted k (-5))', '(Exact.shifted k 0)'),
   (W, 'Exact.shifted_def k 5; Exact.shifted_def k (-5)', 'Exact.shifted_def k 0'),
   (W, '(Exact.shifted k 5)', '(Exact.shifted k 0)'),
   (W, '(Exact.shifted k (-5))', '(Exact.shifted k 0)')],
 'both: no half at the low limit': [(S, '(Exact.minus a) (Exact.shifted k 5) v', '(Exact.minus a) (Exact.shifted k 0) v'),
   (M, '(Exact.shifted k 5) (spread s))\nlet[@def] is_high', '(Exact.shifted k 0) (spread s))\nlet[@def] is_high'),
   (M, '(Exact.minus (Exact.distance s.n s.sum t)) (Exact.shifted k 5) (spread s)\nlet (high', '(Exact.minus (Exact.distance s.n s.sum t)) (Exact.shifted k 0) (spread s)\nlet (high'),
   (W, 'Exact.shifted_def k 5;', 'Exact.shifted_def k 0;'),
   (W, 'Raise.middle (Exact.shifted k 5)', 'Raise.middle (Exact.shifted k 0)')],
 'both: at the high limit is in the middle': [(S, 'a < 0Z || a * a < c * c * v', 'a < 0Z || a * a <= c * c * v')],
 'both: the deviation in decimetres': [(S, 'square (100Z * n * (of_int g - 1_000_000Z))', 'square (10Z * n * (of_int g - 1_000_000Z))'),
   (K, '(100Z * n) (100Z * n) a b', '(10Z * n) (10Z * n) a b'),
   (K, 'Exact.square_def (100Z * n * a); Exact.square_def (100Z * n * b)', 'Exact.square_def (10Z * n * a); Exact.square_def (10Z * n * b)'),
   (K, 'Squares.grow (100Z * n * a) (100Z * n * b)', 'Squares.grow (10Z * n * a) (10Z * n * b)')],
 'both: the limit comes from what the rings see': [(L, 'sums_of o.clipped o.relief', 'sums_of seen o.relief'),
   (L, 'let relief = sums_for clipped in', 'let relief = sums_for seen in'),
   (W, 'sums_of o.clipped o.relief', 'sums_of (if r.clip then o.clipped else m.heights) o.relief'),
   (X, 'spread_from_0 o.clipped o.relief', 'spread_from_0 seen o.relief')],
 'both: the limit comes from all heights': [(L, 'sums_of o.clipped o.relief', 'sums_of m.heights o.relief'),
   (L, 'sums_for clipped', 'sums_for m.heights'),
   (W, 'sums_of o.clipped o.relief', 'sums_of m.heights o.relief'),
   (X, 'spread_from_0 o.clipped o.relief', 'spread_from_0 m.heights o.relief')],
 'both: the limit comes from the small positions': [(L, 'limit_right r.limit o.relief o.shown', 'limit_right r.limit o.small_sums o.shown'),
   (L, 'let shown = limit_for r.limit relief in', 'let shown = limit_for r.limit s in'),
   (W, 'limit_right_def r.limit o.relief', 'limit_right_def r.limit o.small_sums')],
 'both: any limit is right': [(L, 'Relief -> is_limit relief shown', 'Relief -> true'),
   (L, 'Relief -> Limits.find relief', 'Relief -> { k = 1000; step = 0; before = 0 }')],
 'both: the large position on the scale of the small ones': [(S, '(place_of l k (at large r i))', '(place_of s k (at large r i))'),
   (L, 'place_at l limit cl u', 'place_at s limit cs u'),
   (L, 'landform_def (place_of s k (at small r i)) (place_of l k (at large r i)) v', 'landform_def (place_of s k (at small r i)) (place_of s k (at large r i)) v')],
 'both: the two scales exchanged in the class': [(L, 'small = o.small_position; large = o.large_position; slopes = m.slopes;\n                       limit = o.limit_used; s = o.small_sums; l = o.large_sums', 'small = o.large_position; large = o.small_position; slopes = m.slopes;\n                       limit = o.limit_used; s = o.large_sums; l = o.small_sums'),
   (L, 'small = small_position; large = large_position; slopes = m.slopes; limit = k; s; l }', 'small = large_position; large = small_position; slopes = m.slopes; limit = k; s = l; l = s }'),
   (L, 'class_of m.zone small_position large_position m.slopes k s l cs cl', 'class_of m.zone large_position small_position m.slopes k l s cl cs'),
   (L, 'class_small m.zone small_position large_position m.slopes k s l', 'class_small m.zone large_position small_position m.slopes k l s'),
   (W, 'small = o.small_position; large = o.large_position;', 'large = o.large_position; small = o.small_position;'),
   (W, 's = o.small_sums; l = o.large_sums', 's = o.large_sums; l = o.small_sums'),
   (W, 'm.zone o.small_position o.large_position m.slopes o.limit_used o.small_sums o.large_sums', 'm.zone o.large_position o.small_position m.slopes o.limit_used o.large_sums o.small_sums')],
 'both: without a large position it is in the middle': [(S, 'else if at small r i = none () || at large r i = none () then 14\n  else landform (place_of s k (at small r i)) (place_of l k (at large r i)) (at slopes r i)', 'else if at small r i = none () then 14\n  else landform (place_of s k (at small r i)) (if at large r i = none () then Middle else place_of l k (at large r i)) (at slopes r i)'),
   (L, 'if t = none () || u = none () then 14', 'if t = none () then 14'),
   (L, 'let q = place_at l limit cl u in\n      landform p q (value slopes r i)', 'if u = none () then landform p Middle (value slopes r i)\n      else let q = place_at l limit cl u in landform p q (value slopes r i)'),
   (L, '  landform_def (place_of s k (at small r i)) (place_of l k (at large r i)) v;', '  landform_def (place_of s k (at small r i)) (place_of l k (at large r i)) v; landform_def (place_of s k (at small r i)) Middle v;')],
 'both: fewer than three heights on the ring are no ring': [(S, 'if is_height (at g r i) && 0 < ring_sum Cells g k r i then', 'if is_height (at g r i) && 2 < ring_sum Cells g k r i then'),
   (M, 'if is_height (at g r i) && 0 < ring_sum Cells g k r i then', 'if is_height (at g r i) && 2 < ring_sum Cells g k r i then'),
   (M, '    if 0 < cells then begin', '    if 2 < cells then begin')],
 'both: clip means the opposite': [(L, 'if r.clip then o.clipped else m.heights', 'if r.clip then m.heights else o.clipped'),
   (L, 'if r.clip then clipped else m.heights', 'if r.clip then m.heights else clipped'),
   (W, 'if r.clip then o.clipped else m.heights', 'if r.clip then m.heights else o.clipped')],
 'both: every number above 0 is inside': [(S, 'let[@def transparent] inside (z : int) = z = 1', 'let[@def transparent] inside (z : int) = 1 <= z'),
   (L, 'if value zone r i = 1 && is_height h', 'if 1 <= value zone r i && is_height h'),
   (L, 'if value zone r i <> 1 then 15', 'if value zone r i < 1 then 15'),
   (L, 'if value zone r i = 1 then begin', 'if 1 <= value zone r i then begin')],
 'both: slopes of another shape are accepted': [(L, 'same_shape m.zone m.heights && same_shape m.slopes m.heights', 'same_shape m.zone m.heights'),
   (L, 'check_shape m.zone m.heights && check_shape m.slopes m.heights', 'check_shape m.zone m.heights')],
 'both: a height of 0 is accepted': [(L, '&& all_positive m.east (Iarray.length m.ground) && all_positive m.south (Iarray.length m.ground)', '&& all_positive m.east (Iarray.length m.ground)'),
   (L, '&& check_positive m.east n && check_positive m.south n', '&& check_positive m.east n')],
 'both: more widths than rows are accepted': [(L, 'Iarray.length m.east = Iarray.length m.ground && ', ''),
   (L, 'Iarray.length m.east = n && ', '')],
 'both: maps of 60 rows or more are refused': [(L, '  if surveyed m then\n', '  if surveyed m && Iarray.length m.ground < 60 then\n'),
   (L, 'let from_elevation (r : rule) (m : land_maps) : {a : answer | from_right r m a} =\n  if check_surveyed m then', 'let from_elevation (r : rule) (m : land_maps) : {a : answer | from_right r m a} =\n  if check_surveyed m && Iarray.length m.ground < 60 then')],
 'both: the slopes are any map': [(L, 'a.found.status = 0 && holds (slopes_of m) m.ground a.slope_map && accepted', 'a.found.status = 0 && accepted'),
   (L, 'let slopes = slope_map_of m in', 'let slopes : grid = m.area in'),
   (L, 'holds_def (slopes_of m) m.ground slopes;\n            same_shape_def slopes m.ground; same_as_held (slopes_of m) m.ground slopes (Iarray.length m.ground));', 'same_shape_def slopes m.ground);')],
 'both: classes 3 and 9 exchanged': [(S, '| Low, High -> 3', '| Low, High -> 9'),
   (S, '| High, Low -> 9', '| High, Low -> 3'),
   (W, 'if s = 0 && l = 2 then 3 else c', 'if s = 0 && l = 2 then 9 else c'),
   (W, 'if s = 2 && l = 0 then 9 else c', 'if s = 2 && l = 0 then 3 else c')],
 'both: from 6 degrees on high land 7 below 20': [(S, 'by_slope slope 7 8 8 2 3', 'by_slope slope 7 7 8 2 3'),
   (W, 'by_slope_def slope 7 8 8 2 3', 'by_slope_def slope 7 7 8 2 3'),
   (W, 'by_slope_def v 7 8 8 2 3', 'by_slope_def v 7 7 8 2 3'),
   (W, 'if s = 1 && l = 2 && slope < 2 then 7', 'if s = 1 && l = 2 && slope < 3 then 7'),
   (W, 'if s = 1 && l = 2 && 2 <= slope then 8', 'if s = 1 && l = 2 && 3 <= slope then 8'),
   (W, 'one (s = 1 && l = 2 && slope < 2)', 'one (s = 1 && l = 2 && slope < 3)'),
   (W, 'one (s = 1 && l = 2 && 2 <= slope)', 'one (s = 1 && l = 2 && 3 <= slope)'),
   (L, 'by_slope_def v 7 8 8 2 3', 'by_slope_def v 7 7 8 2 3')],
 'both: high land is an upper slope from 5 degrees': [(S, 'by_slope slope 7 8 8 2 3', 'by_slope slope 7 8 8 1 3'),
   (W, '7 8 8 2 3', '7 8 8 1 3'),
   (W, 's = 1 && l = 2 && slope < 2', 's = 1 && l = 2 && slope < 1'),
   (W, 's = 1 && l = 2 && 2 <= slope', 's = 1 && l = 2 && 1 <= slope'),
   (L, 'by_slope_def v 7 8 8 2 3', 'by_slope_def v 7 8 8 1 3')],
 'definition: digits of 5 degrees': [(S, '7_654_266_245Z', '7_654_200_000Z')],
 'definition: digits of 6 degrees': [(S, '11_046_900_270Z', '11_046_900_720Z')],
 'definition: 5.9 degrees for 6': [(S, '11_046_900_270Z', '10_679_000_000Z')],
 'code: positions beside the zone': (L, 'if value zone r i = 1 then begin', 'if value zone r i >= 0 then begin'),
 'both: positions beside the zone': [(S, 'if inside (at p.area r i) then is_position p.from p.ring r i v else v = none ()', 'is_position p.from p.ring r i v'),
   (L, '    if value zone r i = 1 then begin\n      let v = position_of g k t r i in\n      ghost_ (wanted_def w r i v; is_position_def g k r i v);\n      v\n    end else begin ghost_ (wanted_def w r i (none ())); none () end)',
       '    let v = position_of g k t r i in\n    ghost_ (wanted_def w r i v; is_position_def g k r i v);\n    v)')],
 'code: pixels without a size': (L, 'if m = 0 then true else 0 < length_of a (m - 1) && check_positive', 'if m = 0 then true else check_positive'),
}
LEFT = {
 'code: no end for a map of one row': [(L, '    let relief = sums_for clipped in', '    let rec wait () = if Iarray.length m.heights = 1 then wait () else () in wait ();\n    let relief = sums_for clipped in')],
 'code: a stop for a zone without a pixel': [(L, '    let relief = sums_for clipped in', '    let relief = sums_for clipped in\n    if Bigint.equal relief.n 0Z then failwith "empty zone";')],
}
RUNNER = {
 'runner: the first row twice': ('run', 'f ((r0 + r) * w + c0 + c)', 'f ((r0 + max r 1 - 1) * w + c0 + c)'),
 'runner: width and height exchanged': ('run', 'east = column fst; south = column snd', 'east = column snd; south = column fst'),
 'runner: a height out of range is 0': ('run', 'let ground : grid = of_map (fun i -> raise_ (i32 hs i)) in', 'let ground : grid = of_map (fun i -> let v = raise_ (i32 hs i) in if is_height v then v else 0) in'),
 'runner: the sizes of the first rows for every window': ('run', 'f survey.(r0 + r)', 'f survey.(r)'),
 'runner: a window without a margin': ('run', 'let margin = max (if given = None then 1 else 0) (if clip then 0 else max radii.(1) radii.(3)) in', 'let margin = 0 in'),
 'runner: a margin for the slopes alone': ('run', '(if clip then 0 else max radii.(1) radii.(3))', '0'),
 'runner: a window that cuts its zone': ('run', 'if !held <> Option.value', 'if false && !held <> Option.value'),
 'runner: a zone without a window': ('run', 'Hashtbl.iter (fun z _ -> failwith', 'Hashtbl.iter (fun z _ -> ignore'),
 'runner: any number is a slope': ('run', "if c > '\\004'", "if false && c > '\\004'"),
 'runner: the two rings exchanged': ('run', 'let rule = { small; large;', 'let rule = { small = large; large = small;'),
}
def build(change, t):
    for f in built.iterdir():
        if f.suffix in ('.ml', '.mli') or f.name in ('voxc', 'names'): shutil.copy(f, t)
    for part, a, b in change:
        p = t / f'{part}.ml'; s = p.read_text(); assert a in s, (part, a); p.write_text(s.replace(a, b))
    same = subprocess.run([sys.executable, here / 'lean/same.py', t / f'{S}.ml'], capture_output=True, text=True)
    if same.returncode: return same.stderr
    names = (t / 'names').read_text().split(); first = min([names.index(c[0]) for c in change if c[0] in names], default=len(names))
    for n in names[:first]:
        for f in built.glob(n + '.*'): shutil.copy(f, t)
    vox = lambda *a: subprocess.run([str(here.parent / 'areas/voxc'), '-O3', *a], cwd=t, capture_output=True, text=True)
    for n in names[first:]:
        r = vox('-c', n + '.ml')
        if r.returncode: return r.stdout + r.stderr
    for p in ('run', 'edges'):
        r = vox(*[n + '.cmx' for n in names], p + '.ml', '-o', p)
        if r.returncode: return r.stdout + r.stderr
    return ''
def one(item):
    name, change = item; kind = 'proof' if name in CHANGES else 'left' if name in LEFT else 'runner'
    with tempfile.TemporaryDirectory(dir=built) as t:
        t = pathlib.Path(t); out = build(change if isinstance(change, list) else [change], t)
        if kind == 'proof' or out:
            ok = kind == 'proof' and ('could not be proved' in out or 'is not the number of the theorem' in out)
            return ok, f"{'rejected ' if ok else 'ACCEPTED ' if not out else 'OTHER ERROR'} {name}{'' if ok else ' ' + out[:500]}"
        try: edges = subprocess.run([t / 'edges'], capture_output=True, text=True, timeout=20).returncode
        except subprocess.TimeoutExpired: edges = 'no end'
        made = subprocess.run([sys.executable, here / 'compare.py', 'made', '60', str(t / 'run')], capture_output=True, text=True).returncode
        for f in (built / 'data').glob(t.name + '-*'): f.unlink()
        seen = [n for n, r in (('edges', edges), ('second.py', made)) if r]
        return bool(seen), f"{'noticed by ' + ' and '.join(seen) if seen else 'NOT NOTICED'}: {name}"
if __name__ == '__main__':
    part = sys.argv[1] if len(sys.argv) > 1 else ''; bad = 0
    todo = {k: v for k, v in {**CHANGES, **LEFT, **RUNNER}.items() if part in k}
    with ThreadPoolExecutor(4) as pool:
        for ok, line in pool.map(one, todo.items()): bad += not ok; print(line, flush=True)
    print(f'{len(todo) - bad} of {len(todo)} rejected or noticed'); sys.exit(bad > 0)
