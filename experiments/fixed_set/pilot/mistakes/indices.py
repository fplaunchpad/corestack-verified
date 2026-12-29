"""The mistakes of indices. Each entry: the depth from which it is planted, the file, the text, what stands there then, and how often the text is there (1).
Hints of proofs that the changed text needs are changed with the definition, at depth 2. The laws that say the changed rule once more are in indices_laws.ml, indices_handover.ml and gamma/handover.ml.
Kinds 1, 2, 3, 4, 7, 10 and 12 have no such law, so depth 3 is depth 2."""
ONCE = set()
D, G, W, L, E, H, O = 'indices_spec.ml', 'indices_green.ml', 'indices_water.ml', 'indices_laws.ml', 'indices_season.ml', 'indices_handover.ml', '../gamma/handover.ml'
MAI = '(if p = 0 then 0 else if 2 * e <= p then 2 else if 4 * e <= 3 * p then 1 else 0)'
M = {
 # reflectance 0 is missing
 1: [(1, G, 'if 0 <= n && n <= 16_000 && 0 <= b && b <= 16_000', 'if 0 < n && n <= 16_000 && 0 < b && b <= 16_000'), (2, D, 'reflectance (x : int) = 0 <= x', 'reflectance (x : int) = 0 < x')],
 # the bit of the shadow is behind 5
 2: [(k, f, 'Int.Refined.rem (Int.Refined.div q 4) 2 = 0', 'Int.Refined.rem (Int.Refined.div q 5) 2 = 0') for k, f in ((1, G), (2, D))],
 # a pixel without a condition adds 0 and counts
 3: [(1, G, 'if f.bottom = 0 then near_of r ndvi ndwi crop (n + 1) t', 'if f.bottom = 0 then near_of r ndvi ndwi crop (n + 1) { known = t.known + 1; low = t.low }'),
     (1, G, 'if f.bottom = 0 then tally_of r ndvi ndwi crop (n + 1) t', 'if f.bottom = 0 then tally_of r ndvi ndwi crop (n + 1) { k = t.k + 1; sum = t.sum }'),
     (2, D, '(if a.bottom = 0 then 0 else 1)', '(if a.bottom = 0 then 1 else 1)'),
     (2, G, 'if f.bottom = 0 then () else begin', 'if f.bottom = 0 then Order.times (big k) (Bigint.add (big k) 1Z) s.den else begin'),
     (2, G, 'if f.bottom = 0 then near_of r', 'if f.bottom = 0 then let _hint = ghost_ (let s = total r ndvi ndwi crop n in Near.between_def s t.low t.known; Near.between_def s t.low (t.known + 1);\n        Order.times (Bigint.add (big t.low) (big t.known)) (Bigint.add (Bigint.add (big t.low) (big t.known)) 1Z) s.den) in near_of r')],
 # a year that does not count makes the lowest value missing, and with it the condition
 4: [(1, G, 'min_of s.least (if counted then b else 1_000_000)', 'min_of s.least (if counted then b else -1_000_000)'), (1, G, 'smaller_def s.least (if counted then b else 1_000_000)', 'smaller_def s.least (if counted then b else -1_000_000)'),
     (1, G, 'if s.last <> -1_000_000 && r.least', 'if s.last <> -1_000_000 && s.least <> -1_000_000 && r.least'),
     (2, D, 'then best r x (n - 1) p else 1_000_000)', 'then best r x (n - 1) p else -1_000_000)'), (2, D, 'if v <> -1_000_000 && r.least', 'if v <> -1_000_000 && a <> -1_000_000 && r.least'),
     (2, G, '((s.least = 1_000_000 && s.most = -1_000_000) ||', '((s.least = 1_000_000 && s.most = -1_000_000) || (s.least = -1_000_000 && (s.most = -1_000_000 || (-10_000 <= s.most && s.most <= 10_000))) ||'),
     (2, L, 'then best r x (n - 1) p else 1_000_000 in', 'then best r x (n - 1) p else -1_000_000 in', 2)],
 # the first number of each series is not worked out: it is given as missing
 5: [(1, E, '[: f 0; f 1;', '[: -1; f 1;', 2), (2, E, 'if 0 < n then right i of_', 'if 1 < n then right i of_'),
     (2, E, '(one : ((k : {k : int | 0 <= k && k < n})', '(one : ((k : {k : int | 1 <= k && k < n})'), (2, E, '(fewer @ total) (k : {k : int | 0 <= k && k < m})', '(fewer @ total) (k : {k : int | 1 <= k && k < m})'),
     (2, E, 'if n = 0 then () else begin\n    let m :', 'if n <= 1 then () else begin\n    let m :'), (2, E, 'let (one @ total) (k : week)', 'let (one @ total) (k : {k : int | 1 <= k && k < 25})'), (2, E, 'let (one @ total) (k : window)', 'let (one @ total) (k : {k : int | 1 <= k && k < 22})'),
     (3, H, '(k : {k : int | 0 <= k\n  && k < n})', '(k : {k : int | 1 <= k\n  && k < n})'), (3, H, 'is_season i s}) (k : week)', 'is_season i s}) (k : {k : int | 1 <= k && k < 25})'), (3, H, 'is_season i s}) (k : window)', 'is_season i s}) (k : {k : int | 1 <= k && k < 22})', 3)],
 # the MAI is of the year before
 6: [(1, E, 'mai_of i.et i.pet i.year (i.year - i.first_water) (19', 'mai_of i.et i.pet i.year (i.year - i.first_water - 1) (19'), (2, E, 'is_mai i.et i.pet i.year (i.year - i.first_water) (19', 'is_mai i.et i.pet i.year (i.year - i.first_water - 1) (19'),
     (3, H, 'let j : int = i.year - i.first_water in', 'let j : int = i.year - i.first_water - 1 in'), (3, H, 'let j = i.year - i.first_water in', 'let j = i.year - i.first_water - 1 in')],
 # number of weeks and week are exchanged in the normal; the ranges of the code allow a window of that many weeks
 7: [(1, W, 'past_of x first cells 1 w season', 'past_of x first cells w 1 season'), (2, D, 'past x first cells 1 w season', 'past x first cells w 1 season'),
     (2, W, '(m : {m : int | m = 1 || m = 4})', '(m : {m : int | 1 <= m && m <= 49})', 2), (2, W, '(w : {w : int | 1 <= w && w <= 49}) (j : int)', '(w : {w : int | 1 <= w && w <= 49 && w + m <= 53}) (j : int)'),
     (2, W, '(w : {w : int | 1 <= w && w <= 49}) (n : season) :\n    {s : int | s = past', '(w : {w : int | 1 <= w && w <= 49 && w + m <= 53}) (n : season) :\n    {s : int | s = past'),
     (2, W, '(n : {n : int | 0 <= n && n <= 60})', '(n : {n : int | 0 <= n && n <= 366})'), (2, W, '(m : {m : int | 0 <= m && m <= 60})', '(m : {m : int | 0 <= m && m <= 366})'), (2, W, '120_000_000 * n', '732_000_000 * n'),
     (2, W, '-1 <= s && s <= 12_000_000_000_000}', '-1 <= s && s <= 73_200_000_000_000}', 2), (2, W, '-1 <= s && s <= 12_000_000_000_000 * n}', '-1 <= s && s <= 73_200_000_000_000 * n}'), (2, W, 'r.all <= 12_000_000_000_000 * n', 'r.all <= 73_200_000_000_000 * n'),
     (2, W, 's <= 2_400_000_000_000_000}', 's <= 14_640_000_000_000_000}')],
 # the MAI is rounded down
 8: [(1, W, 'let m = divide Down (- (10_000 * e)) p in\n    let q = - m in', 'let q = divide Down (10_000 * e) p in'), (1, W, 'Exact.between_def (-100_000) 0 (- (10_000 * e)) p;\n            stays Down (-100_000) 0 (- (10_000 * e)) p m', 'Exact.between_def 0 100_000 (10_000 * e) p;\n            stays Down 0 100_000 (10_000 * e) p q'),
     (2, D, 'rounds Down (- (10_000 * e)) p (- q)', 'rounds Down (10_000 * e) p q'), (2, L, 'rounds_def Down (- (10_000 * e)) p (- q)', 'rounds_def Down (10_000 * e) p q', 3), (2, L, 'Exact.down_def (- (10_000 * e)) p (- q)', 'Exact.down_def (10_000 * e) p q', 3),
     (2, L, 'Exact.between_def (-100_000) 0 (- (10_000 * e)) p', 'Exact.between_def 0 100_000 (10_000 * e) p'), (2, L, 'stays Down (-100_000) 0 (- (10_000 * e)) p (- q)', 'stays Down 0 100_000 (10_000 * e) p q'),
     (3, L, '(if 2 * e <= p then 2 else if 4 * e <= 3 * p then 1 else 0)', '(if 10_000 * e < 5_001 * p then 2 else if 10_000 * e < 7_501 * p then 1 else 0)'), (3, H, MAI, '(if p = 0 then 0 else if 10_000 * e < 5_001 * p then 2 else if 10_000 * e < 7_501 * p then 1 else 0)')],
 # the lower of the two numbers for N(-1.5) is in millionths, H is in billionths
 9: [(1, W, '< 66_807_201 * season', '< 66_807 * season'), (2, D, '< 66_807_201 * season', '< 66_807 * season'), (3, L, '< 66_807_201 * season', '< 66_807 * season', 2), (3, O, '66_807_201Z n', '66_807Z n', 2)],
 # of two equal driest years the last is taken
 10: [(1, W, 'b < q.fewest', 'b <= q.fewest'), (2, D, 'a = 0 || b < a then b', 'a = 0 || b <= a then b')],
 # the MAI is over the pixels of the watershed, not over its cropland
 11: [(1, E, '(i.year - i.first_water) (19 + k) i.crop in', '(i.year - i.first_water) (19 + k) i.cells in'), (2, E, '(i.year - i.first_water) (19 + k) i.crop q', '(i.year - i.first_water) (19 + k) i.cells q'),
      (3, H, 'let n : int = Iarray.length i.crop in\n      let j', 'let n : int = Iarray.length i.cells in\n      let j'), (3, H, '(window_day i.year (19 + k)) i.crop n', '(window_day i.year (19 + k)) i.cells n', 5),
      (3, H, 'let n = Iarray.length i.crop in\n  let q = item s.mai', 'let n = Iarray.length i.cells in\n  let q = item s.mai'), (3, H, 'j (19 + k) i.crop q', 'j (19 + k) i.cells q')],
 # a cropland with a pixel twice is refused
 12: [(1, E, 'let (is_good @ total)', 'let rec (check_none @ total) (x : int iarray) (v : int) (n : {n : int | 0 <= n}) : bool =\n  if n = 0 then true else (Iarray.length x < n || get x (n - 1) <> v) && check_none x v (n - 1)\n[@@decreases let n : int = n in n]\n'
        'let rec (check_apart @ total) (x : int iarray) (n : {n : int | 0 <= n}) : bool =\n  if n = 0 then true else (Iarray.length x < n || check_none x (get x (n - 1)) (n - 1)) && check_apart x (n - 1)\n[@@decreases let n : int = n in n]\n\nlet (is_good @ total)'),
      (1, E, '&& check_in i.crop 0 (i.green_pixels - 1) (Iarray.length i.crop)', '&& check_in i.crop 0 (i.green_pixels - 1) (Iarray.length i.crop) && check_apart i.crop (Iarray.length i.crop)'),
      (2, E, 'let[@def] has_images', 'let[@def] rec none (x : int iarray) (v : int) (n : int) = if 0 < n then (Iarray.length x < n || item x (n - 1) <> v) && none x v (n - 1) else true\n[@@decreases let n : int = n in if 0 < n then n else 0]\n'
        'let[@def] rec apart (x : int iarray) (n : int) = if 0 < n then (Iarray.length x < n || none x (item x (n - 1)) (n - 1)) && apart x (n - 1) else true\n[@@decreases let n : int = n in if 0 < n then n else 0]\n\nlet[@def] has_images'),
      (2, E, '&& all_in i.crop 0 (i.green_pixels - 1) (Iarray.length i.crop)', '&& all_in i.crop 0 (i.green_pixels - 1) (Iarray.length i.crop) && apart i.crop (Iarray.length i.crop)'),
      (2, E, '(n : {n : int | 0 <= n}) : bool =\n  if n = 0 then true else (Iarray.length x < n || get', '(n : {n : int | 0 <= n}) : {t : bool | t = none x v n} =\n  ghost_ (none_def x v n);\n  if n = 0 then true else (Iarray.length x < n || get'),
      (2, E, '(n : {n : int | 0 <= n}) : bool =\n  if n = 0 then true else (Iarray.length x < n || check_none', '(n : {n : int | 0 <= n}) : {t : bool | t = apart x n} =\n  ghost_ (apart_def x n);\n  if n = 0 then true else (Iarray.length x < n || check_none')],
}
