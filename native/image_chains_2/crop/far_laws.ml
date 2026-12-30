(* The nearest centre: the distances of native/image_labels, whole numbers in the unit 1 / [w]^2, are those of plain_crop.ml, and the first of the nearest is the centre that
   none beats. *)
open Bigint
open Frac_spec
open Plain_middle
open Crop_form
open Crop_spec
open Plain_crop
open Date_laws
open Unit_laws
open Products

(* {1 One date and one number of a centre} *)

let rec (powers_part @ total) (e : {e : t | 0Z <= e}) (m : {m : t | e <= m}) : {u : unit | 0Z < Image_spec.two_to e && divides (Image_spec.two_to e) (Image_spec.two_to m)} =
  let a = Image_spec.two_to e in Image_laws.powers e; if e = m then times_of a a 1Z else begin powers_part e (m - 1Z); Image_spec.two_to_def m; let b = Image_spec.two_to (m - 1Z) in part_of a b; put_first 2Z a (b / a); times_of a (2Z * b) (2Z * (b / a)) end
[@@decreases m - e]
let (apart_is @ total) (w : t) (p : t) (v : {v : frac | 0Z < v.low && is_whole w p v}) (o : t) (n : t) (b : {b : t | 0Z < b && o * b = n * w}) :
    {u : unit | let x = apart_squared v n b in 0Z < x.low && (p - o) * (p - o) * x.low = x.top * (w * w)} =
  is_whole_def w p v; apart_squared_def v n b; let k = v.low * b in let x = n * v.low - v.top * b in Quotient_laws.product_up v.low b; Quotient_laws.product_up k k;
  times_same (p * v.low) (v.top * w) b; brackets p v.low b; last_two v.top w b; times_same (o * b) (n * w) v.low; brackets o b v.low; last_two n w v.low; let _ : {u : unit | b * v.low = v.low * b} = () in
  times_less p o k; times_less (n * v.low) (v.top * b) w; let y = p - o in let _ : {u : unit | y * k = 0Z - x * w} = () in pairs_cross y k y k; pairs_cross x w x w; let _ : {u : unit | (0Z - x * w) * (0Z - x * w) = (x * w) * (x * w)} = () in both_same (y * k) (0Z - x * w) (y * k) (0Z - x * w); brackets (y * y) k k
let (one_more_square @ total) (w : t) (a : t) (v : {v : frac | a * v.low = v.top * w}) (b : t) (top : t) (low : {low : t | b * low = top * w}) : {u : unit | (a + b) * (v.low * low) = (v.top * low + v.low * top) * w} =
  times_sum a b (v.low * low); times_same (a * v.low) (v.top * w) low; brackets a v.low low; last_two v.top w low; times_same (b * low) (top * w) v.low; brackets b low v.low; last_two top w v.low; times_sum (v.top * low) (v.low * top) w; let _ : {u : unit | low * v.low = v.low * low && top * v.low = v.low * top} = () in ()

(* {1 One centre}  [s] are the whole numbers of the series from day [d] on. *)

let[@def] is_series (q : crop) (w : t) (d : t) (v : t option) : bool = match v, full_at q  (fit_for q) d with None, None -> true | Some p, Some v -> 0Z < v.low && is_whole w p v | _ -> false
let[@def] rec are_series (q : crop) (w : t) (d : t) (s : t option list) : bool = match s with [] -> q.last < d | v :: r -> d <= q.last && is_series q w d v && are_series q w (d + q.step) r
(* The whole numbers of a centre. *)
let[@def] at_whole (w : t) (l : Chain_spec.stored list) : t option list = wholes w (numbers_of l)
let[@def] is_far (w : t) (d : t) (x : frac) : bool = 0Z < x.low && d * x.low = x.top * (w * w)
let[@def] far_from (q : crop) (d : t) (l : Chain_spec.stored list) : frac = let s = squares_from q  (fit_for q) d l in { top = Plain_means.all_top s; low = Plain_means.all_low s }
let[@def] good_unit (w : t) : bool = 0Z < w && divides (Image_spec.two_to 149Z) w
let (number_whole @ total) (w : {w : t | good_unit w}) (n : t) (e : {e : t | 0Z <= e && e <= 149Z}) : {u : unit | let b = Image_spec.two_to e in 0Z < b && b = Plain_image.power_of_2 e && in_unit w { top = n; low = b } * b = n * w} =
  good_unit_def w; powers_part e 149Z; Image_laws.powers e; let b = Image_spec.two_to e in in_a_row b (Image_spec.two_to 149Z) w; let v = { top = n; low = b } in fits_in_def w (Some v); whole_is w v; is_whole_def w (in_unit w v) v
let rec (dates_up @ total) (q : crop) (d : t) : {u : unit | 0Z <= dates_on q d} = dates_on_def q d; if q.step <= 0Z || q.last < d then () else dates_up q (d + q.step)
[@@decreases if q.last < d then 0Z else q.last - d + 1Z]
let rec (centre_is @ total) (q : {q : crop | 0Z < q.step}) (w : {w : t | good_unit w}) (d : t) (s : {s : t option list | are_series q w d s}) (l : {l : Chain_spec.stored list | many_stored l = dates_on q d && stored_there l}) :
    {u : unit | Centre_spec.covers s (at_whole w l) === not (has_hole q  (fit_for q) d l) && is_far w (Centre_spec.squares_of s (at_whole w l)) (far_from q d l)} =
  let f = fit_for q in let m = at_whole w l in are_series_def q w d s; at_whole_def w l; numbers_of_def l; wholes_def w (numbers_of l); many_stored_def l; dates_on_def q d; stored_there_def l; Centre_spec.covers_def s m; Centre_spec.squares_of_def s m; has_hole_def q f d l; far_from_def q d l; squares_from_def q f d l;
  let x = squares_from q f d l in Plain_means.all_top_def x; Plain_means.all_low_def x; is_far_def w (Centre_spec.squares_of s m) (far_from q d l);
  match s, l with
  | v :: r, c :: k ->
    centre_is q w (d + q.step) r k; at_whole_def w k; let more = far_from q (d + q.step) k in far_from_def q (d + q.step) k; let rest = Centre_spec.squares_of r (at_whole w k) in is_far_def w rest more; is_series_def q w d v; number_of_def c; Image_spec.stored_in_def c; Pixel_spec.in__def 0Z c.Chain_spec.e 149Z; maybe_in_unit_def w (number_of c);
    (match v, full_at q f d, c.Chain_spec.n with
      | Some p, Some y, Some n -> let e = c.Chain_spec.e in number_whole w n e; let b = Image_spec.two_to e in let o = in_unit w { top = n; low = b } in apart_is w p y o n b; let z = apart_squared y n b in one_more_square (w * w) ((p - o) * (p - o)) z rest more.top more.low; Quotient_laws.product_up z.low more.low
      | _ -> ())
  | _ -> (match l with [] -> () | _ :: k -> Form_laws.stored_up k); if q.last < d then () else dates_up q (d + q.step)

(* {1 The nearest}  First of all with fractions, from the last centre to the first, as native/image_labels goes. *)

let[@def] far_centre (q : crop) (c : one_centre) : frac = far_of q  (fit_for q) c
let[@def] rec all_low_far (q : crop) (l : one_centre list) : bool = match l with [] -> true | c :: r -> 0Z < (far_centre q c).low && all_low_far q r
let[@def] rec near_in (q : crop) (but : t option) (l : one_centre list) (i : t) : chosen option =
  match l with
  | [] -> None
  | c :: r ->
    let later = near_in q but r (i + 1Z) in
    if usable q  (fit_for q) but c then (match later with Some g -> if smaller_value (far_centre q g.centre_) (far_centre q c) then later else Some { at_number = i; centre_ = c } | None -> Some { at_number = i; centre_ = c }) else later
let (up_to_there @ total) (x : {x : frac | 0Z < x.low}) (g : {g : frac | 0Z < g.low && not (smaller_value g x)}) (y : {y : frac | 0Z < y.low && not (smaller_value y g)}) : {u : unit | not (smaller_value y x)} =
  smaller_value_def g x; smaller_value_def y g; smaller_value_def y x; let a = x.top * y.low in let b = y.top * x.low in
  if b < a then begin last_two x.top y.low g.low; last_two y.top x.low g.low; let _ : {u : unit | (a - b) * g.low = a * g.low - b * g.low && 0Z < (a - b) * g.low} = () in
    let _ : {u : unit | x.top * g.low * y.low = g.top * x.low * y.low - (g.top * x.low - x.top * g.low) * y.low && 0Z <= (g.top * x.low - x.top * g.low) * y.low} = () in
    let _ : {u : unit | y.top * g.low * x.low = g.top * y.low * x.low + (y.top * g.low - g.top * y.low) * x.low && 0Z <= (y.top * g.low - g.top * y.low) * x.low} = () in last_two g.top x.low y.low end else ()
let rec (nearer_still @ total) (q : crop) (but : t option) (x : {x : one_centre | 0Z < (far_centre q x).low}) (g : {g : one_centre | 0Z < (far_centre q g).low && not (smaller_value (far_centre q g) (far_centre q x))})
    (l : {l : one_centre list | all_low_far q l && none_nearer q  (fit_for q) but g l}) : {u : unit | none_nearer q  (fit_for q) but x l} =
  let f = fit_for q in none_nearer_def q f but g l; none_nearer_def q f but x l; all_low_far_def q l; match l with [] -> () | c :: r -> nearer_still q but x g r; far_centre_def q x; far_centre_def q g; far_centre_def q c; if smaller_value (far_centre q c) (far_centre q g) then () else up_to_there (far_centre q x) (far_centre q g) (far_centre q c)
let rec (none_used @ total) (q : crop) (but : t option) (l : one_centre list) (i : {i : t | near_in q but l i === None}) (x : one_centre) : {u : unit | none_nearer q  (fit_for q) but x l} =
  near_in_def q but l i; none_nearer_def q  (fit_for q) but x l; match l with [] -> () | _ :: r -> none_used q but r (i + 1Z) x
let rec (near_best @ total) (q : crop) (but : t option) (l : {l : one_centre list | all_low_far q l}) (i : t) :
    {u : unit | match near_in q but l i with None -> true | Some g -> usable q  (fit_for q) but g.centre_ && 0Z < (far_centre q g.centre_).low && none_nearer q  (fit_for q) but g.centre_ l} =
  let f = fit_for q in near_in_def q but l i; all_low_far_def q l;
  match l with
  | [] -> ()
  | c :: r ->
    near_best q but r (i + 1Z); far_centre_def q c; smaller_value_def (far_centre q c) (far_centre q c); none_nearer_def q f but c l;
    (match near_in q but r (i + 1Z) with
      | None -> none_used q but r (i + 1Z) c
      | Some g -> none_nearer_def q f but g.centre_ l; far_centre_def q g.centre_; smaller_value_def (far_centre q g.centre_) (far_centre q c); smaller_value_def (far_centre q c) (far_centre q g.centre_); if smaller_value (far_centre q g.centre_) (far_centre q c) then () else nearer_still q but c g.centre_ r)
(* [l] is [all] without its first [j] centres. *)
let[@def] rec is_end (all : one_centre list) (l : one_centre list) (j : t) : bool @ ghost = ghost_ (if j <= 0Z then all === l else match all with [] -> false | _ :: r -> is_end r l (j - 1Z))
[@@decreases if j <= 0Z then 0Z else j]
let rec (end_goes_on @ total) (all : one_centre list) (c : one_centre) (r : one_centre list) (j : {j : t | 0Z <= j && is_end all (c :: r) j}) : {u : unit | is_end all r (j + 1Z)} =
  is_end_def all (c :: r) j; is_end_def all r (j + 1Z); match all with [] -> () | _ :: s -> is_end_def s r 0Z; if j = 0Z then () else end_goes_on s c r (j - 1Z)
[@@decreases j]
let rec (none_at_end @ total) (q : crop) (but : t option) (x : one_centre) (all : {all : one_centre list | none_nearer q  (fit_for q) but x all}) (l : one_centre list) (j : {j : t | 0Z <= j && is_end all l j}) : {u : unit | none_nearer q  (fit_for q) but x l} =
  is_end_def all l j; none_nearer_def q  (fit_for q) but x all; match all with [] -> () | _ :: r -> if j = 0Z then () else none_at_end q but x r l (j - 1Z)
let rec (not_nearest @ total) (q : crop) (but : t option) (x : one_centre) (l : {l : one_centre list | none_nearer q  (fit_for q) but x l}) (i : t) : {u : unit | match near_in q but l i with None -> true | Some g -> not (smaller_value (far_centre q g.centre_) (far_centre q x))} =
  near_in_def q but l i; none_nearer_def q  (fit_for q) but x l; far_centre_def q x; match l with [] -> () | c :: r -> far_centre_def q c; not_nearest q but x r (i + 1Z)
let rec (chosen_is @ total) (q : crop) (but : t option) (all : one_centre list) (l : one_centre list) (j : {j : t | 0Z <= j && is_end all l j}) (i : {i : t | match near_in q but l i with None -> true | Some g -> none_nearer q  (fit_for q) but g.centre_ all}) :
    {u : unit | chosen_in q  (fit_for q) but all l i === near_in q but l i} =
  let f = fit_for q in chosen_in_def q f but all l i; near_in_def q but l i;
  match l with
  | [] -> ()
  | c :: r ->
    end_goes_on all c r j;
    if usable q f but c && none_nearer q f but c all then begin none_at_end q but c all r (j + 1Z); not_nearest q but c r (i + 1Z) end else chosen_is q but all r (j + 1Z) (i + 1Z)
let (chosen_first @ total) (q : crop) (but : t option) (l : {l : one_centre list | all_low_far q l}) : {u : unit | chosen_in q  (fit_for q) but l l 1Z === near_in q but l 1Z} = near_best q but l 1Z; is_end_def l l 0Z; chosen_is q but l l 0Z 1Z
