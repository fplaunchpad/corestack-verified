(* Section 2 with quick_sides.ml and quick_sums.ml. Proved to give what the definition gives. *)
open Bigint
open Basic_spec
open Outline_spec
open Cell_spec
open Grid_spec
open Point_laws
open Quick_sides
open Quick_sums

(* {1 One square} *)

let (enough_low @ total) (side : t) (least_ : t) (f : fraction) (s : {s : sums | holds_sum f s 18_446_744_073_709_551_616Z}) :
    {u : unit | (not (least_ * (side * side) * 18_446_744_073_709_551_616Z <= 1_000Z * s.low_) || is_enough side least_ f) && (not (1_000Z * s.high_ < least_ * (side * side) * 18_446_744_073_709_551_616Z) || not (is_enough side least_ f))} =
  is_enough_def side least_ f; let k = least_ * (side * side) in let u = 18_446_744_073_709_551_616Z in
  scaled f.d (k * u) (1_000Z * s.low_); scaled f.d (1_000Z * s.high_) (k * u); scaled u (k * f.d) (1_000Z * f.n);
  let _ : {w : unit | f.d * (k * u) = u * (k * f.d) && f.d * (1_000Z * s.low_) = 1_000Z * (s.low_ * f.d) && f.d * (1_000Z * s.high_) = 1_000Z * (s.high_ * f.d) && u * (1_000Z * f.n) = 1_000Z * (u * f.n)} = () in ()
let (quick_enough @ total) (side : t) (least_ : t) (l : cell list) (s : {s : sums | holds_sum (both_sum l) s 18_446_744_073_709_551_616Z}) : {b : bool | b === is_enough side least_ (both_sum l)} =
  ghost_ (enough_low side least_ (both_sum l) s); let k = least_ * (side * side) * 18_446_744_073_709_551_616Z in
  if k <= 1_000Z * s.low_ then true else if 1_000Z * s.high_ < k then false else is_enough side least_ (both_sum l)
let (share_between @ total) (side : {s : t | 0Z < s}) (f : fraction) (s : {s : sums | holds_sum f s 18_446_744_073_709_551_616Z}) :
    {u : unit | let u = side * side * 18_446_744_073_709_551_616Z in let r = millionths f { n = side * side; d = 1Z } in nearest (1_000_000Z * s.low_) u <= r && r <= nearest (1_000_000Z * s.high_) u} =
  let a = side * side in let u = a * 18_446_744_073_709_551_616Z in product side side; product f.d a; millionths_def f { n = a; d = 1Z }; let p = 1_000_000Z * (f.n * 1Z) in let q = f.d * a in
  let g = 1_000_000Z * a in scaled g (s.low_ * f.d) (18_446_744_073_709_551_616Z * f.n); scaled g (18_446_744_073_709_551_616Z * f.n) (s.high_ * f.d);
  let _ : {w : unit | g * (s.low_ * f.d) = 1_000_000Z * s.low_ * q && g * (18_446_744_073_709_551_616Z * f.n) = p * u && g * (s.high_ * f.d) = 1_000_000Z * s.high_ * q} = () in
  nearest_up (1_000_000Z * s.low_) u p q; nearest_up p q (1_000_000Z * s.high_) u
let (quick_share @ total) (side : {s : t | 0Z < s}) (l : cell list) (s : {s : sums | holds_sum (both_sum l) s 18_446_744_073_709_551_616Z}) : {r : t | r = millionths (both_sum l) { n = side * side; d = 1Z }} =
  ghost_ (share_between side (both_sum l) s); let u = side * side * 18_446_744_073_709_551_616Z in let a = nearest (1_000_000Z * s.low_) u in let b = nearest (1_000_000Z * s.high_) u in
  if a = b then a else millionths (both_sum l) { n = side * side; d = 1Z }

(* {1 All squares} *)

(* What stands for the kept squares: the number of each, its share as it is written, and the area of all of them together. *)
type written_kept = { ki : t; kj : t; share_ : t }
type kept_so_far = { of_kept : written_kept list; together_ : sums }
let[@def] rec stands (side : t) (k : written_kept list) (l : kept list) : bool =
  match k, l with [], [] -> true | a :: k, c :: l -> a.ki = c.i_ && a.kj = c.j_ && a.share_ = millionths c.shared { n = side * side; d = 1Z } && stands side k l | _ -> false
let[@def transparent] stands_all (side : t) (k : kept_so_far) (l : kept list) : bool = stands side k.of_kept l && holds_sum (kept_sum l) k.together_ 18_446_744_073_709_551_616Z

(* The sides that pass each row, from row [j] on. *)
let[@def] rec rows_near (f : box) (side : t) (all : side list) (j : t) : side list list =
  if last_j f side < j then [] else passing (f.south + j * side) (f.south + (j + 1Z) * side) all :: rows_near f side all (j + 1Z)
[@@decreases if last_j f side < j then 0Z else last_j f side + 1Z - j]
let rec (quick_kept @ total) (o : outline @ ghost) (f : box) (side : {s : t | 0Z < s}) (least_ : t)
    (s : {s : sided | s.all_sides === outline_sides 0Z 1Z o [] && (match s.all_sides with [] -> true | e :: rest -> s.begin_at = lowest e.low rest && s.end_at = highest e.high rest)})
    (i : t) (j : t) (near : {l : side list list | l === rows_near f side s.all_sides j}) (more : kept list @ ghost) (k : {k : kept_so_far | stands_all side k more}) : {r : kept_so_far | stands_all side r (kept_from o f side least_ i j more)} =
  ghost_ (kept_from_def o f side least_ i j more; rows_near_def f side s.all_sides j);
  match near with
  | [] -> k
  | here :: rest ->
    let later = quick_kept o f side least_ s i (j + 1Z) rest more k in let q = grid_square f side i j in
    ghost_ (grid_square_def f side i j; let _ : {u : unit | (j + 1Z) * side = j * side + side} = () in ()); let l = quick_cells o s q here in
    ghost_ (Area_laws.cells_good_both o (box_outline q); shared_area_def o (box_outline q)); let sum = sums_of l in
    if quick_enough side least_ l sum then begin
      let a = { ki = i; kj = j; share_ = quick_share side l sum } in let r = ghost_ (kept_from o f side least_ i (j + 1Z) more) in let c = ghost_ { i_ = i; j_ = j; shared = both_sum l } in
      ghost_ (stands_def side (a :: later.of_kept) (c :: r); kept_sum_def (c :: r)); { of_kept = a :: later.of_kept; together_ = added (ghost_ c.shared) sum (ghost_ (kept_sum r)) later.together_ } end
    else later
[@@decreases if last_j f side < j then 0Z else last_j f side + 1Z - j]
let rec (quick_all @ total) (o : outline @ ghost) (f : box) (side : {s : t | 0Z < s}) (least_ : t)
    (s : {s : sided | s.all_sides === outline_sides 0Z 1Z o [] && (match s.all_sides with [] -> true | e :: rest -> s.begin_at = lowest e.low rest && s.end_at = highest e.high rest)})
    (near : {l : side list list | l === rows_near f side s.all_sides 0Z}) (i : t) : {r : kept_so_far | stands_all side r (all_kept o f side least_ i)} =
  ghost_ (all_kept_def o f side least_ i);
  if last_i f side < i then begin ghost_ (stands_def side [] []; kept_sum_def []); { of_kept = []; together_ = no_sum () } end
  else quick_kept o f side least_ s i 0Z near (ghost_ (all_kept o f side least_ (i + 1Z))) (quick_all o f side least_ s near (i + 1Z))
[@@decreases if last_i f side < i then 0Z else last_i f side + 1Z - i]
let rec (quick_written @ total) (side : t) (k : written_kept list) (l : {l : kept list | stands side k l} @ ghost) (more : t list) : {r : t list | r === kept_written side l more} =
  ghost_ (stands_def side k l; kept_written_def side l more); match k with [] -> more | a :: rest -> a.ki :: a.kj :: a.share_ :: quick_written side rest (ghost_ (match l with [] -> [] | _ :: l -> l)) more
let rec (stand_long @ total) (side : t) (k : written_kept list) (l : {l : kept list | stands side k l}) : {u : unit | long_ k = long_ l} = stands_def side k l; long__def k; long__def l; match k, l with _ :: k, _ :: l -> stand_long side k l | _ -> ()

(* {1 What is left} *)

let (not_minus @ total) (a : {a : t | 0Z <= a}) (b : {b : t | 0Z <= b}) : {u : unit | 0Z <= a * b} = product a b
(* With the whole A between a / u and b / u and the kept part K between c / u and d / u, the part (A - K) / A is between (a - d) / a and (b - c) / b. *)
let (left_low @ total) (w : fraction) (k : {k : fraction | 0Z < w.d && 0Z < k.d && 0Z < w.n}) (u : {u : t | 0Z < u}) (a : {a : t | 0Z < a && a * w.d <= u * w.n}) (d : {d : t | u * k.n <= d * k.d && 0Z <= k.n}) :
    {x : unit | nearest (1_000_000Z * (a - d)) a <= millionths (less w k) w} =
  less_def w k; let r = less w k in millionths_def r w; product w.d k.d; product (w.d * k.d) w.n; let p = 1_000_000Z * (r.n * w.d) in let q = r.d * w.n in
  let y = u * w.n - a * w.d in let z = d * k.d - u * k.n in
  let _ : {x : unit | 0Z <= y * k.n} = not_minus y k.n in let _ : {x : unit | 0Z <= z * w.n} = not_minus z w.n in
  let _ : {x : unit | y * k.n = u * w.n * k.n - a * w.d * k.n && z * w.n = d * k.d * w.n - u * k.n * w.n} = () in
  let g = 1_000_000Z * w.d in scaled g (a * w.d * k.n) (d * k.d * w.n);
  let _ : {x : unit | p * a - 1_000_000Z * (a - d) * q = g * (d * k.d * w.n) - g * (a * w.d * k.n)} = () in nearest_up (1_000_000Z * (a - d)) a p q
let (left_high @ total) (w : fraction) (k : {k : fraction | 0Z < w.d && 0Z < k.d && 0Z < w.n}) (u : {u : t | 0Z < u}) (b : {b : t | 0Z < b && u * w.n <= b * w.d}) (c : {c : t | c * k.d <= u * k.n && 0Z <= k.n}) :
    {x : unit | millionths (less w k) w <= nearest (1_000_000Z * (b - c)) b} =
  less_def w k; let r = less w k in millionths_def r w; product w.d k.d; product (w.d * k.d) w.n; let p = 1_000_000Z * (r.n * w.d) in let q = r.d * w.n in
  let y = b * w.d - u * w.n in let z = u * k.n - c * k.d in
  let _ : {x : unit | 0Z <= y * k.n} = not_minus y k.n in let _ : {x : unit | 0Z <= z * w.n} = not_minus z w.n in
  let _ : {x : unit | y * k.n = b * w.d * k.n - u * w.n * k.n && z * w.n = u * k.n * w.n - c * k.d * w.n} = () in
  let g = 1_000_000Z * w.d in scaled g (c * k.d * w.n) (b * w.d * k.n);
  let _ : {x : unit | 1_000_000Z * (b - c) * q - p * b = g * (b * w.d * k.n) - g * (c * k.d * w.n)} = () in nearest_up p q (1_000_000Z * (b - c)) b
let rec (as_kept_up @ total) (l : {l : kept list | Left_laws.all_areas l}) : {u : unit | let s = kept_sum l in 0Z <= s.n && 0Z < s.d} =
  Left_laws.all_areas_def l; kept_sum_def l; nothing_def (); match l with [] -> () | c :: rest -> as_kept_up rest; Area_laws.plus_up c.shared (kept_sum rest)
let (quick_left @ total) (o : outline) (f : box) (side : t) (least_ : t) (l : {l : cell list | l === cells_of_both o (box_outline f)}) (k : {k : sums | holds_sum (kept_sum (all_kept o f side least_ 0Z)) k 18_446_744_073_709_551_616Z}) :
    {r : t option | r === left_out (shared_area o (box_outline f)) (all_kept o f side least_ 0Z)} =
  let w = ghost_ (shared_area o (box_outline f)) in let m = ghost_ (kept_sum (all_kept o f side least_ 0Z)) in
  ghost_ (Area_laws.cells_good_both o (box_outline f); shared_area_def o (box_outline f); left_out_def w (all_kept o f side least_ 0Z); Left_laws.all_kept_up o f side least_ 0Z; Area_laws.shared_up o (box_outline f);
    nothing_def (); as_kept_up (all_kept o f side least_ 0Z));
  let s = sums_of l in
  if s.low_ = 0Z && s.high_ = 0Z then begin ghost_ (product 18_446_744_073_709_551_616Z w.n); None end
  else if 0Z < s.low_ then begin
    ghost_ (product s.low_ w.d; product 18_446_744_073_709_551_616Z w.n; scaled w.d s.low_ s.high_; left_low w m 18_446_744_073_709_551_616Z s.low_ k.high_; left_high w m 18_446_744_073_709_551_616Z s.high_ k.low_);
    let a = nearest (1_000_000Z * (s.low_ - k.high_)) s.low_ in let b = nearest (1_000_000Z * (s.high_ - k.low_)) s.high_ in
    if a = b then Some a else left_out (both_sum l) (all_kept o f side least_ 0Z) end
  else left_out (both_sum l) (all_kept o f side least_ 0Z)

(* {1 One shape, and all} *)

let (quick_shape @ total) (side : {s : t | 0Z < s}) (least_ : t) (o : outline) (more : t list) : {r : t list | r === shape_answer side least_ o more} =
  ghost_ (shape_answer_def side least_ o more);
  match frame o with
  | None -> 0Z :: 0Z :: more
  | Some f ->
    let s = sided_of o in let k = quick_all o f side least_ s (rows_near f side s.all_sides 0Z) 0Z in
    let l = (if f.south < f.north then quick_cells o s f (passing f.south f.north s.all_sides) else cells_of_both o (box_outline f)) in
    ghost_ (stand_long side k.of_kept (all_kept o f side least_ 0Z)); let left = quick_left o f side least_ l k.together_ in
    long_ k.of_kept :: quick_written side k.of_kept (ghost_ (all_kept o f side least_ 0Z)) (maybe_written left more)
let rec (quick_shapes @ total) (side : {s : t | 0Z < s}) (least_ : t) (l : outline list) : {r : t list | r === shapes_answer side least_ l} =
  ghost_ (shapes_answer_def side least_ l); match l with [] -> [] | o :: rest -> quick_shape side least_ o (quick_shapes side least_ rest)
let (quick_grid @ total) (apart : bool) (filled : bool) (side : {s : t | 0Z < s}) (least_ : t) (o : outline) : {r : t list | r === cells_answer apart filled side least_ o} =
  ghost_ (cells_answer_def apart filled side least_ o); let l = shapes_of apart filled o in long_ l :: quick_shapes side least_ l
