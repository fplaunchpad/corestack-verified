(* The same figures with less work. A median is found by the quick sorting of native/image_fits. The numbers of the series have one lower number, which is long, and those of a
   centre are short: so a sum of squares (S x - a c)^2 is worked out as S^2 times the sum of x^2, less 2 S a times that of x c, and a^2 times that of c^2. Only x c and c^2 are
   asked for each centre and date. *)
open Bigint
open Frac_spec
open Crop_form
open Crop_spec
open Unit_laws
open Products

(* {1 The dates} *)

let (quick_or_none @ total) (l : frac list) : {r : frac option | r === In_fits.Series_spec.middle_or_none l} =
  ghost_ (In_fits.Series_spec.middle_or_none_def l); match l with [] -> None | _ :: _ -> Some (if Order_laws.all_up l then Sorting.quick_middle l else middle l)
let (quick_quality @ total) (worst : bool) (l : frac list) : {r : frac | r === In_fits.Series_spec.quality_of worst l} =
  if not (Order_laws.all_up l) then In_fits.Series_spec.quality_of worst l
  else begin ghost_ (In_fits.Series_spec.quality_of_def worst l); match l with [] -> whole 3Z | _ :: _ -> if worst then (let k = Sorting.count_on l 0Z in highest_in (Sorting.sorted_part l k) k) else Sorting.quick_middle l end
let (quick_date @ total) (q : crop) (l : Image_spec.seen list) (d : t) : {r : In_fits.Series_spec.date | r === date_at q l d} =
  let s = series_of q in ghost_ (date_at_def q l d; series_of_def q; In_fits.Series_spec.date_of_def s d); let v = Means_spec.all_index (Means_spec.within 0Z (In_fits.Series_spec.own_window s d) l) in let w = In_fits.Series_spec.seen_window s d in
  { In_fits.Series_spec.own = quick_or_none v; count = many v; seen = quick_or_none (In_fits.Series_spec.greens_in w q.seens); grade = quick_quality q.worst (In_fits.Series_spec.qualities_in w q.seens) }
let rec (quick_dates @ total) (q : crop) (l : Image_spec.seen list) (d : t) : {r : In_fits.Series_spec.date list | r === dates_from q l d} =
  ghost_ (dates_from_def q l d); if q.last < d || q.step <= 0Z then [] else let e = quick_date q l d in let r = quick_dates q l (d + q.step) in e :: r
[@@decreases if q.last < d then 0Z else q.last - d + 1Z]
let (quick_told @ total) (q : crop) : {r : told list | r === told_series q} =
  ghost_ (told_series_def q); let l = quick_dates q (Image_spec.all_seen (chain_of q) q.shots) q.first in all_told q (Line_spec.sums_of (In_fits.Series_spec.pairs_of q.fit_to l)) l

(* {1 The powers of 2}  2^m, 2^(m - 1), ... 1. *)

let[@def] rec powers_from (m : t) : t list = if m < 0Z then [] else Image_spec.two_to m :: powers_from (m - 1Z)
[@@decreases if m < 0Z then 0Z else m + 1Z]
let rec (power_at @ total) (m : t) (e : {e : t | 0Z <= e && e <= m}) (l : {l : t list | l === powers_from m}) : {r : t | r = Image_spec.two_to (m - e)} =
  ghost_ (powers_from_def m); match l with p :: r -> if e = 0Z then p else power_at (m - 1Z) (e - 1Z) r | [] -> 1Z
[@@decreases e]
let rec (power_up @ total) (m : t) : {u : unit | 0Z < Image_spec.two_to m} = Image_spec.two_to_def m; if m <= 0Z then () else power_up (m - 1Z)
[@@decreases if m <= 0Z then 0Z else m]
let rec (power_split @ total) (e : {e : t | 0Z <= e}) (m : {m : t | e <= m}) : {u : unit | Image_spec.two_to m = Image_spec.two_to e * Image_spec.two_to (m - e)} =
  Image_spec.two_to_def e; if e = 0Z then () else begin Image_spec.two_to_def m; power_split (e - 1Z) (m - 1Z); brackets 2Z (Image_spec.two_to (e - 1Z)) (Image_spec.two_to (m - e)) end
[@@decreases e]

(* {1 One centre}  [a] is a unit for the series [v], [x] are its numbers in this unit, and [w] = [a] S is one for the centres too, with S = 2^149. *)

let[@def] big (u : unit) : t = Image_spec.two_to 149Z
let (series_whole @ total) (a : {a : t | 0Z < a}) (w : {w : t | w = a * big ()}) (v : {v : frac | fits_in a (Some v)}) : {u : unit | in_unit w v = big () * in_unit a v} =
  let s = big () in big_def (); power_up 149Z; fits_in_def a (Some v); in_unit_def w v; in_unit_def a v; divides_def v.low a; part_of v.low a; let k = a / v.low in brackets v.low k s; times_of v.low w (k * s); put_first s v.top k; brackets v.top k s; let _ : {u : unit | k * s = s * k} = () in ()
let (centre_whole @ total) (a : {a : t | 0Z < a}) (w : {w : t | w = a * big ()}) (n : t) (e : {e : t | 0Z <= e && e <= 149Z}) : {u : unit | in_unit w { top = n; low = Image_spec.two_to e } = a * (n * Image_spec.two_to (149Z - e))} =
  let b = Image_spec.two_to e in let c = Image_spec.two_to (149Z - e) in big_def (); power_up e; power_split e 149Z; put_first a b c; times_of b w (a * c); in_unit_def w { top = n; low = b }; put_first n a c
let[@def] rec squares_known (x : t option list) : t = match x with [] -> 0Z | v :: r -> (match v with None -> 0Z | Some v -> v * v) + squares_known r
type parts = { hole : bool; both : t; own : t }
let (square_apart @ total) (s : t) (x : t) (a : t) (c : t) : {u : unit | (s * x - a * c) * (s * x - a * c) = s * s * (x * x) - 2Z * (s * a) * (x * c) + a * a * (c * c)} =
  less_less (s * x) (a * c) (s * x) (a * c); pairs_cross s x s x; pairs_cross a c a c; pairs_cross s x a c; let _ : {u : unit | (a * c) * (s * x) = (s * x) * (a * c)} = () in ()
let (more_parts @ total) (s : t) (x : t) (a : t) (c : t) (k : t) (b : t) (o : t) : {u : unit | (s * x - a * c) * (s * x - a * c) + (s * s * k - 2Z * (s * a) * b + a * a * o) = s * s * (x * x + k) - 2Z * (s * a) * (x * c + b) + a * a * (c * c + o)} =
  square_apart s x a c; times_sum (x * x) k (s * s); times_sum (x * c) b (2Z * (s * a)); times_sum (c * c) o (a * a)
let rec (parts_of @ total) (table : {p : t list | p === powers_from 149Z}) (a : {a : t | 0Z < a}) (w : {w : t | w = a * big ()}) (v : {v : frac option list | all_fit a v}) (x : {x : t option list | x === wholes a v}) (l : Chain_spec.stored list) :
    {r : parts option | match r with None -> true | Some r -> let s = wholes w v in let m = wholes w (numbers_of l) in Centre_spec.covers s m === not r.hole
      && (r.hole || Centre_spec.squares_of s m = big () * big () * squares_known x - 2Z * (big () * a) * r.both + a * a * r.own)} =
  ghost_ (all_fit_def a v; wholes_def a v; wholes_def w v; numbers_of_def l; wholes_def w (numbers_of l); Centre_spec.covers_def (wholes w v) (wholes w (numbers_of l)); Centre_spec.squares_of_def (wholes w v) (wholes w (numbers_of l)); squares_known_def x);
  match x, l with
  | [], _ -> Some { hole = false; both = 0Z; own = 0Z }
  | _ :: _, [] -> Some { hole = true; both = 0Z; own = 0Z }
  | y :: r, c :: k ->
    let e = c.Chain_spec.e in
    if e < 0Z || 149Z < e then None
    else begin
      ghost_ (number_of_def c; maybe_in_unit_def w (number_of c)); let rest = (match v with _ :: rest -> rest | [] -> []) in
      match parts_of table a w rest r k with
      | None -> None
      | Some p ->
        ghost_ (match v with f :: _ -> maybe_in_unit_def a f; maybe_in_unit_def w f; (match f with Some f -> series_whole a w f | None -> ()) | [] -> ());
        (match y, c.Chain_spec.n with
          | None, _ -> Some p
          | Some _, None -> Some { hole = true; both = 0Z; own = 0Z }
          | Some y, Some n -> let o = n * power_at 149Z e table in ghost_ (centre_whole a w n e; more_parts (big ()) y a o (squares_known r) p.both p.own); Some { hole = p.hole; both = y * o + p.both; own = o * o + p.own }) end

(* {1 The nearest centre}  Each distance is worked out once, and asked for twice. *)

type row = { of_kind : t; its_far : t option }
let[@def] row_of (w : t) (s : t option list) (c : one_centre) : row =
  let m = wholes w (numbers_of c.numbers) in { of_kind = c.kind; its_far = (if Centre_spec.covers s m then Some (Centre_spec.squares_of s m) else None) }
let[@def] rec all_rows (w : t) (s : t option list) (l : one_centre list) : row list = match l with [] -> [] | c :: r -> row_of w s c :: all_rows w s r
let rec (rows_of @ total) (table : {p : t list | p === powers_from 149Z}) (a : {a : t | 0Z < a}) (w : {w : t | w = a * big ()}) (v : {v : frac option list | all_fit a v}) (x : {x : t option list | x === wholes a v})
    (k1 : {k : t | k = big () * big () * squares_known x}) (k2 : {k : t | k = 2Z * (big () * a)}) (k3 : {k : t | k = a * a}) (l : one_centre list) : {r : row list option | match r with None -> true | Some r -> r === all_rows w (wholes w v) l} =
  ghost_ (all_rows_def w (wholes w v) l);
  match l with
  | [] -> Some []
  | c :: r ->
    ghost_ (row_of_def w (wholes w v) c);
    (match parts_of table a w v x c.numbers with
      | None -> None
      | Some p -> let one = { of_kind = c.kind; its_far = (if p.hole then None else Some (k1 - k2 * p.both + k3 * p.own)) } in (match rows_of table a w v x k1 k2 k3 r with None -> None | Some m -> Some (one :: m)))
let rec (nearest_row @ total) (w : t) (s : t option list) (leave : t list) (i : t) (l : one_centre list) (m : {m : row list | m === all_rows w s l}) : {f : Centre_spec.found option | f === Centre_spec.nearest_in s leave i (whole_centres w l)} =
  ghost_ (all_rows_def w s l; whole_centres_def w l; Centre_spec.nearest_in_def s leave i (whole_centres w l));
  match l, m with
  | c :: r, o :: k ->
    ghost_ (row_of_def w s c; Centre_spec.in_use_def s leave { Centre_spec.kind = c.kind; at_dates = wholes w (numbers_of c.numbers) }); let later = nearest_row w s leave (i + 1Z) r k in
    (match o.its_far with
      | None -> later
      | Some far -> if Class_spec.is_among o.of_kind leave then later else (let this = { Centre_spec.at_place = i; its_kind = o.of_kind; far } in match later with Some f -> if f.Centre_spec.far < far then later else Some this | None -> Some this))
  | _ -> None
let (quick_nearest @ total) (q : crop) (a : {a : t | 0Z < a}) (w : {w : t | w = a * big ()}) (v : {v : frac option list | all_fit a v}) : {r : t option list | r === nearest_of q w v} =
  let x = wholes a v in let s = wholes w v in let b = Image_spec.two_to 149Z in ghost_ (big_def (); nearest_of_def q w v; Centre_spec.nearest_answer_def s q.leave q.least (whole_centres w q.centres));
  match rows_of (powers_from 149Z) a w v x (b * b * squares_known x) (2Z * (b * a)) (a * a) q.centres with
  | None -> nearest_of q w v
  | Some m ->
    let k = Figure_spec.long_ (Figure_spec.known_values s) in
    if k < q.least then [ None; Some 1Z; None; None; None; None; Some k ]
    else match nearest_row w s q.leave 1Z q.centres m with
      | None -> [ None; Some 2Z; None; None; None; None; Some k ]
      | Some f ->
        let next = nearest_row w s (f.Centre_spec.its_kind :: q.leave) 1Z q.centres m in
        [ Some f.Centre_spec.its_kind; Some 0Z; Some f.Centre_spec.at_place; Some f.Centre_spec.far; (match next with Some g -> Some g.Centre_spec.its_kind | None -> None); (match next with Some g -> Some g.Centre_spec.far | None -> None); Some k ]

(* {1 The figures}  That all lower numbers are above 0 is proved of a question that is not refused, and here it is looked at. *)

let (quick_figures @ total) (q : crop) : {r : t option list | r === figures q} =
  ghost_ (figures_def q); let l = quick_told q in let m = fill_series q l in let v = values_full m in
  if not (are_up v) then figures q
  else begin ghost_ (unit_fits v; one_unit_def v; big_def ()); let a = unit_of v in let w = a * Image_spec.two_to 149Z in kind_given q w (quick_nearest q a w v) (dates_given q l m) end
