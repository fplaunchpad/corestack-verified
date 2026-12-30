(* The unit of a list is above 0, and each fraction of the list is a whole number in it. *)
open Bigint
open Frac_spec
open Crop_spec
open Products

let[@def] divides (g : t) (x : t) : bool = 0Z < g && x mod g = 0Z
let (times_of @ total) (g : {g : t | 0Z < g}) (x : t) (k : {k : t | x = g * k}) : {u : unit | divides g x && x / g = k} =
  divides_def g x; let q = x / g in let r = x mod g in let _ : {u : unit | x = q * g + r && 0Z <= r && r < g} = () in let _ : {u : unit | (k - q) * g = r} = () in
  if q < k then (let _ : {u : unit | g <= (k - q) * g} = () in ()) else if k < q then (let _ : {u : unit | (k - q) * g = 0Z - (q - k) * g && g <= (q - k) * g} = () in ()) else ()
let (part_of @ total) (g : t) (x : {x : t | divides g x}) : {u : unit | x = g * (x / g)} = divides_def g x
let (in_a_row @ total) (g : t) (h : {h : t | divides g h}) (x : {x : t | divides h x}) : {u : unit | divides g x} = part_of g h; part_of h x; divides_def g h; brackets g (h / g) (x / h); times_of g x (h / g * (x / h))

let rec (shared_is @ total) (a : {a : t | 0Z < a}) (b : {b : t | 0Z <= b}) : {u : unit | let g = shared_part a b in divides g a && divides g b} =
  shared_part_def a b; let g = shared_part a b in
  if b = 0Z then begin times_of a a 1Z; times_of a 0Z 0Z end
  else begin
    let r = a mod b in let q = a / b in let _ : {u : unit | a = b * q + r && 0Z <= r && r < b} = () in shared_is b r; part_of g b; part_of g r; divides_def g b; brackets g (b / g) q; times_sum (b / g * q) (r / g) g; times_of g a (b / g * q + r / g) end
[@@decreases b]
let (with_is @ total) (u_ : {u : t | 0Z < u}) (low : {low : t | 0Z < low}) : {u : unit | let r = unit_with u_ low in 0Z < r && divides u_ r && divides low r} =
  let r = unit_with u_ low in unit_with_def u_ low; divides_def low u_; times_of u_ u_ 1Z;
  if u_ mod low = 0Z then ()
  else begin
    let g = shared_part u_ low in shared_is u_ low; part_of g u_; part_of g low; divides_def g u_; let a = u_ / g in let b = low / g in
    let _ : {u : unit | 0Z < a && 0Z < b} = () in brackets g a b; put_first g a b; Quotient_laws.product_up a low; times_of low r a; times_of u_ r b end

(* {1 A list of fractions}  Those that are there have a lower number above 0. *)

let[@def] rec are_up (l : frac option list) : bool = match l with [] -> true | v :: r -> (match v with None -> true | Some v -> 0Z < v.low) && are_up r
let[@def] fits_in (u : t) (v : frac option) : bool = match v with None -> true | Some v -> divides v.low u
let[@def] rec all_fit (u : t) (l : frac option list) : bool = match l with [] -> true | v :: r -> fits_in u v && all_fit u r
let rec (wider_fits @ total) (u_ : t) (w : {w : t | divides u_ w}) (l : {l : frac option list | all_fit u_ l}) : {u : unit | all_fit w l} =
  all_fit_def u_ l; all_fit_def w l; match l with [] -> () | v :: r -> wider_fits u_ w r; fits_in_def u_ v; fits_in_def w v; (match v with None -> () | Some v -> in_a_row v.low u_ w)
let rec (unit_fits @ total) (l : {l : frac option list | are_up l}) : {u : unit | 0Z < unit_of l && all_fit (unit_of l) l} =
  unit_of_def l; are_up_def l; all_fit_def (unit_of l) l;
  match l with [] -> () | v :: r -> unit_fits r; fits_in_def (unit_of l) v; (match v with None -> () | Some v -> with_is (unit_of r) v.low; wider_fits (unit_of r) (unit_of l) r)

(* [p] / [w] is [v]. *)
let[@def] is_whole (w : t) (p : t) (v : frac) : bool = p * v.low = v.top * w
let (whole_is @ total) (w : t) (v : {v : frac | fits_in w (Some v)}) : {u : unit | is_whole w (in_unit w v) v && 0Z < v.low} =
  fits_in_def w (Some v); divides_def v.low w; in_unit_def w v; is_whole_def w (in_unit w v) v; part_of v.low w; last_two v.top (w / v.low) v.low; brackets v.top v.low (w / v.low)
(* The same for another fraction with the value of [v]. *)
let (whole_same @ total) (w : t) (p : t) (v : {v : frac | 0Z < v.low && is_whole w p v}) (x : {x : frac | 0Z < x.low && v.top * x.low = x.top * v.low}) : {u : unit | is_whole w p x} =
  is_whole_def w p v; is_whole_def w p x; times_same (p * v.low) (v.top * w) x.low; last_two p v.low x.low; last_two v.top w x.low; times_same (v.top * x.low) (x.top * v.low) w; last_two x.top v.low w; Order_laws.same_top (p * x.low) (x.top * w) v.low
