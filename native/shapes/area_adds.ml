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
let (sum_named @ total) (k : t) (l : t) (q : t) (a : t) (b : t) : {u : unit | sum_ k l q a b = (k * q + l * a) * q + (k * q + l * b) * q} = sum__def k l q a b; mixed__def k l q a; mixed__def k l q b
let (parts_so @ total) (k : t) (l : t) (q : t) (a : t) (b : t) : {u : unit | sum_ k l q a b * rise_ q a b = (q * q) * part (k * q) l a b} =
  let p = k * q in one_part p l q a b; sum_named k l q a b; rise__def q a b; same_product (sum_ k l q a b) ((p + l * a) * q + (p + l * b) * q) (rise_ q a b) (b * q - a * q)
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

(* {1 The cells of the program have this form}  Their heights a and b have numbers of their own below them, so these are put over their product q. The area is
   then the same fraction, with both numbers taken q q times. *)
let[@def] over_both (c : cell) : t = c.bottom.below * c.top.below
let[@def] low_over (c : cell) : t = c.bottom.above * c.top.below
let[@def] high_over (c : cell) : t = c.top.above * c.bottom.below
let[@def transparent] same_place (i : item) (j : item) : bool = i.above = j.above && i.below = j.below
let (same_area @ total) (c : cell) (d : {d : cell | same_place c.bottom d.bottom && same_place c.top d.top && same_place c.to_west d.to_west && same_place c.to_east d.to_east}) : {u : unit | cell_area c === cell_area d} =
  cell_area_def c; cell_area_def d
let (on_side_at @ total) (i : item) (a : item) (b : {b : item | Sort_laws.passes (Sort_laws.At_mid (mid_above a b, mid_below a b)) i}) : {u : unit | same_place i (at_mid i.of_ a b)} =
  Sort_laws.passes_def (Sort_laws.At_mid (mid_above a b, mid_below a b)) i; at_mid_def i.of_ a b
let (its_sides @ total) (c : {c : cell | Good_laws.good_cell c}) : {u : unit | cell_area c === cell_area (between_sides c.to_west.of_ c.to_east.of_ c.bottom c.top)} =
  Good_laws.good_cell_def c; on_side_at c.to_west c.bottom c.top; on_side_at c.to_east c.bottom c.top; between_sides_def c.to_west.of_ c.to_east.of_ c.bottom c.top; same_area c (between_sides c.to_west.of_ c.to_east.of_ c.bottom c.top)
let (width_over @ total) (k : t) (l : t) (p : t) (q : t) (r : t) : {u : unit | mixed_ k l (q * r) (p * r) = r * mixed_ k l q p} = mixed__def k l (q * r) (p * r); mixed__def k l q p
let (both_over @ total) (p : t) (r : t) (x : t) (y : t) : {u : unit | (r * x) * (p * r) + (p * y) * (p * r) = (p * r) * (x * r + y * p)} = ()
let (product_over @ total) (q : t) (s : t) (h : t) : {u : unit | (q * s) * (q * h) = (q * q) * (s * h)} = ()
let (d_over @ total) (k : t) (q : t) : {u : unit | k * (2Z * (q * q)) * (q * q) = (q * q) * (k * (2Z * q) * q)} = ()
let (in_form @ total) (c : {c : cell | Good_laws.good_cell c}) :
    {u : unit | let q = over_both c in let f = cell_area c in let g = area_between c.to_west.of_ c.to_east.of_ q (low_over c) (high_over c) in
      0Z < q && low_over c <= high_over c && g.n = (q * q) * f.n && g.d = (q * q) * f.d} = ghost_ (
  let a = c.bottom in let b = c.top in let w = c.to_west.of_ in let e = c.to_east.of_ in let q = over_both c in let x = low_over c in let y = high_over c in
  over_both_def c; low_over_def c; high_over_def c; Good_laws.good_cell_def c; before_def a b; Point_laws.product a.below b.below; its_sides c; numbers w e a b;
  area_between_def w e q x y; height_def x q; height_def y q; numbers w e (height x q) (height y q);
  let k = lead w e in let l = slope w e in width_def w e (height x q); width_def w e (height y q); width_def w e a; width_def w e b;
  width_over k l a.above a.below b.below; width_over k l b.above b.below a.below;
  both_widths_def w e (height x q) (height y q); both_widths_def w e a b; both_over a.below b.below (width w e a) (width w e b);
  tall_def a b; rise_so q x y; rise__def q x y;
  let s = both_widths w e a b in let h = tall a b in
  let _ : {u : unit | rise_ q x y = q * h} = () in let _ : {u : unit | both_widths w e (height x q) (height y q) = q * s} = () in
  product_over q s h; same_product (both_widths w e (height x q) (height y q)) (q * s) (tall (height x q) (height y q)) (q * h);
  d_over (w.rise * e.rise) q)
