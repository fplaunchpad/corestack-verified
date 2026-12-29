(* What the area of a cell is. The cell between the sides [w] and [e] from the height a to b, with heights as fractions: (1) cut at any height m its areas add up;
   (2) with a <= b and the west side to the west at both ends, it is not below the rectangle with the smaller width and not above that with the larger one.
   Only the area of a sum of thinner and thinner rectangles has both. *)
open Bigint
open Cell_spec
let[@def] at_mid (e : side) (a : item) (b : item) : item = { above = 0Z - (e.cut * mid_below a b + mid_above a b * e.lean); below = e.rise; of_ = e }
let[@def] between_sides (w : side) (e : side) (a : item) (b : item) : cell = { bottom = a; top = b; to_west = at_mid w a b; to_east = at_mid e a b; held = start () }
let[@def] mixed_ (k : t) (l : t) (d : t) (m : t) : t = k * d + l * m
let[@def] lead (w : side) (e : side) : t = e.cut * w.rise - w.cut * e.rise
let[@def] slope (w : side) (e : side) : t = e.lean * w.rise - w.lean * e.rise
(* The width at the height a, taken w.rise e.rise a.below times. *)
let[@def] width (w : side) (e : side) (a : item) : t = mixed_ (lead w e) (slope w e) a.below a.above
let (mid_sum @ total) (k : t) (l : t) (p : t) (q : t) (r : t) (s : t) : {u : unit | mixed_ k l (2Z * (q * s)) (p * s + r * q) = mixed_ k l q p * s + mixed_ k l s r * q} = mixed__def k l (2Z * (q * s)) (p * s + r * q); mixed__def k l q p; mixed__def k l s r
let (cross_out @ total) (w : side) (e : side) (d : t) (m : t) :
    {u : unit | (0Z - (w.cut * d + m * w.lean)) * e.rise - (0Z - (e.cut * d + m * e.lean)) * w.rise = mixed_ (lead w e) (slope w e) d m} = mixed__def (lead w e) (slope w e) d m; lead_def w e; slope_def w e
let[@def] opened (w : side) (e : side) (a : item) (b : item) : t = (at_mid w a b).above * e.rise - (at_mid e a b).above * w.rise
let[@def] tall (a : item) (b : item) : t = b.above * a.below - a.above * b.below
let[@def] both_widths (w : side) (e : side) (a : item) (b : item) : t = width w e a * b.below + width w e b * a.below
let (opened_is @ total) (w : side) (e : side) (a : item) (b : item) : {u : unit | opened w e a b = both_widths w e a b} =
  opened_def w e a b; both_widths_def w e a b; at_mid_def w a b; at_mid_def e a b; width_def w e a; width_def w e b; cross_out w e (mid_below a b) (mid_above a b); mid_sum (lead w e) (slope w e) a.above a.below b.above b.below
let[@def] wide_of (c : cell) : t = c.to_west.above * c.to_east.below - c.to_east.above * c.to_west.below
let[@def] tall_of (c : cell) : t = c.top.above * c.bottom.below - c.bottom.above * c.top.below
let (by_two @ total) (c : cell) : {u : unit | (cell_area c).n = wide_of c * tall_of c} = cell_area_def c; wide_of_def c; tall_of_def c
let (wide_so @ total) (w : side) (e : side) (a : item) (b : item) : {u : unit | wide_of (between_sides w e a b) = opened w e a b} =
  wide_of_def (between_sides w e a b); between_sides_def w e a b; at_mid_def w a b; at_mid_def e a b; opened_def w e a b
let (tall_so @ total) (w : side) (e : side) (a : item) (b : item) : {u : unit | tall_of (between_sides w e a b) = tall a b} = tall_of_def (between_sides w e a b); between_sides_def w e a b; tall_def a b
let (same_product @ total) (x : t) (y : {y : t | x = y}) (p : t) (q : {q : t | p = q}) : {u : unit | x * p = y * q} = ()
let (first_so @ total) (w : side) (e : side) (a : item) (b : item) : {u : unit | (cell_area (between_sides w e a b)).n = both_widths w e a b * tall a b} =
  let c = between_sides w e a b in by_two c; wide_so w e a b; tall_so w e a b; opened_is w e a b; same_product (wide_of c) (both_widths w e a b) (tall_of c) (tall a b)
let (below_so @ total) (w : side) (e : side) (a : item) (b : item) : {u : unit | (cell_area (between_sides w e a b)).d = (w.rise * e.rise) * (2Z * (a.below * b.below)) * (b.below * a.below)} =
  between_sides_def w e a b; at_mid_def w a b; at_mid_def e a b; cell_area_def (between_sides w e a b)
let (numbers @ total) (w : side) (e : side) (a : item) (b : item) :
    {u : unit | let f = cell_area (between_sides w e a b) in f.n = both_widths w e a b * tall a b && f.d = (w.rise * e.rise) * (2Z * (a.below * b.below)) * (b.below * a.below)} =
  first_so w e a b; below_so w e a b

(* Twice the area, over the same number for all three. *)
let[@def] part (p : t) (l : t) (a : t) (b : t) : t = (p * 2Z + l * (a + b)) * (b - a)
let (adds_whole @ total) (p : t) (l : t) (a : t) (m : t) (b : t) : {u : unit | part p l a m + part p l m b = part p l a b} = part_def p l a m; part_def p l m b; part_def p l a b
let (one_part @ total) (p : t) (l : t) (q : t) (x : t) (y : t) : {u : unit | ((p + l * x) * q + (p + l * y) * q) * (y * q - x * q) = (q * q) * part p l x y} =
  part_def p l x y; let s = ghost_ (p * 2Z + l * (x + y)) in let _ : {u : unit | (p + l * x) * q + (p + l * y) * q = s * q && y * q - x * q = (y - x) * q} = () in ()
(* The three heights over one number q, as any three fractions can be written. *)
let[@def] area_between (w : side) (e : side) (q : t) (a : t) (b : t) : fraction = cell_area (between_sides w e (height a q) (height b q))
let[@def] sum_ (k : t) (l : t) (q : t) (a : t) (b : t) : t = mixed_ k l q a * q + mixed_ k l q b * q
let[@def] rise_ (q : t) (a : t) (b : t) : t = b * q - a * q
let (sum_so @ total) (w : side) (e : side) (q : t) (a : t) (b : t) : {u : unit | both_widths w e (height a q) (height b q) = sum_ (lead w e) (slope w e) q a b} =
  height_def a q; height_def b q; both_widths_def w e (height a q) (height b q); width_def w e (height a q); width_def w e (height b q); sum__def (lead w e) (slope w e) q a b
let (rise_so @ total) (q : t) (a : t) (b : t) : {u : unit | tall (height a q) (height b q) = rise_ q a b} = height_def a q; height_def b q; tall_def (height a q) (height b q); rise__def q a b
let (parts_so @ total) (k : t) (l : t) (q : t) (a : t) (b : t) : {u : unit | sum_ k l q a b * rise_ q a b = (q * q) * part (k * q) l a b} =
  sum__def k l q a b; rise__def q a b; mixed__def k l q a; mixed__def k l q b; one_part (k * q) l q a b
let (area_n @ total) (w : side) (e : side) (q : t) (a : t) (b : t) : {u : unit | (area_between w e q a b).n = (q * q) * part (lead w e * q) (slope w e) a b} =
  area_between_def w e q a b; let h = height a q in let j = height b q in numbers w e h j; sum_so w e q a b; rise_so q a b; parts_so (lead w e) (slope w e) q a b;
  same_product (both_widths w e h j) (sum_ (lead w e) (slope w e) q a b) (tall h j) (rise_ q a b)
let (area_d @ total) (w : side) (e : side) (q : t) (a : t) (b : t) : {u : unit | (area_between w e q a b).d = (w.rise * e.rise) * (2Z * (q * q)) * (q * q)} =
  area_between_def w e q a b; height_def a q; height_def b q; numbers w e (height a q) (height b q)
let (area_is @ total) (w : side) (e : side) (q : t) (a : t) (b : t) :
    {u : unit | let f = area_between w e q a b in f.n = (q * q) * part (lead w e * q) (slope w e) a b && f.d = (w.rise * e.rise) * (2Z * (q * q)) * (q * q)} = area_n w e q a b; area_d w e q a b
let (areas_add @ total) (w : side) (e : side) (q : t) (a : t) (m : t) (b : t) :
    {u : unit | let f = area_between w e q a m in let g = area_between w e q m b in let h = area_between w e q a b in f.n + g.n = h.n && f.d = h.d && g.d = h.d} = ghost_ (
  area_is w e q a m; area_is w e q m b; area_is w e q a b; let p = lead w e * q in let l = slope w e in adds_whole p l a m b;
  let _ : {u : unit | (q * q) * (part p l a m + part p l m b) = (q * q) * part p l a m + (q * q) * part p l m b} = () in ())
(* Between two rectangles: the width at the height v / q is [width] / (w.rise e.rise q), and the height of the cell (b - a) / q. *)
let (squeezed @ total) (w : side) (e : side) (q : {q : t | 0Z < q}) (a : t) (b : {b : t | a <= b}) (low : {l : t | l <= width w e (height a q) && l <= width w e (height b q)}) (high : {h : t | width w e (height a q) <= h && width w e (height b q) <= h}) :
    {u : unit | let f = area_between w e q a b in (2Z * (low * q)) * ((b - a) * q) <= f.n && f.n <= (2Z * (high * q)) * ((b - a) * q) && f.d = (w.rise * e.rise) * (2Z * (q * q)) * (q * q)} = ghost_ (
  area_d w e q a b;
  area_between_def w e q a b; height_def a q; height_def b q; let h = height a q in let j = height b q in numbers w e h j; both_widths_def w e h j; rise_so q a b; rise__def q a b;
  let s = width w e h * q + width w e j * q in let _ : {u : unit | tall h j = (b - a) * q} = () in
  let up (k : {k : t | 0Z <= k}) (x : t) (y : {y : t | x <= y}) : {u : unit | k * x <= k * y} = let _ : {u : unit | k * (y - x) = k * y - k * x} = () in Distance_laws.not_below k (y - x) in
  up q low (width w e h); up q low (width w e j); up q (width w e h) high; up q (width w e j) high; Distance_laws.not_below (b - a) q;
  let k = (b - a) * q in up k (2Z * (low * q)) s; up k s (2Z * (high * q)))
(* The numbers are those of a rectangle: width low / (w.rise e.rise q) times height (b - a) / q, over the number below of the cell. *)
