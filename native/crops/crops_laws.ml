(* Facts about the definitions in [Crops_spec]. *)
open Crops_spec

let (sown_range @ total) (y : good) :
    {u : unit | 0 <= sown y && sown y <= 100_000_000_000_000 && sown y + y.gap <= y.zone
      && 0 <= in_kharif y && in_kharif y <= sown y} =
  fits_def y; sown_def y; in_kharif_def y; ()

(* Every sown field has one to three crops. *)
let (crops_range @ total) (y : good) :
    {u : unit | sown y <= crops y && crops y <= 3 * sown y && 0 <= crops y
      && crops y <= 300_000_000_000_000} =
  fits_def y; sown_def y; crops_def y; ()

(* So the intensity of a year with a crop is from 1 to 3. *)
let (intensity_range @ total) (y : {y : good | 0 < sown y})
    (q : {q : int | is_share (crops y) (sown y) q}) :
    {u : unit | 10_000 <= q && q <= 30_000} =
  crops_range y; sown_range y;
  is_share_def (crops y) (sown y) q;
  Quotient.whole_def (crops y * 10_000) (sown y) q;
  ()

let rec (largest_range @ total) (allowed : int) (ys : good list) :
    {u : unit | -1 <= largest allowed ys && largest allowed ys <= 100_000_000_000_000} =
  largest_def allowed ys;
  match ys with
  | [] -> ()
  | y :: rest -> sown_range y; largest_range allowed rest

(* No known year has more than [m] sown. *)
let[@def] rec none_above (allowed : int) (m : int) (ys : good list) =
  match ys with
  | [] -> true
  | y :: rest -> (if known allowed y then sown y <= m else true) && none_above allowed m rest

let rec (none_above_from @ total) (allowed : int) (ys : good list) (m : {m : int | largest allowed ys <= m}) :
    {u : unit | none_above allowed m ys} =
  largest_def allowed ys; none_above_def allowed m ys;
  match ys with
  | [] -> ()
  | _ :: rest -> none_above_from allowed rest m

(* No known year has more sown land than the largest. *)
let (largest_is_largest @ total) (allowed : int) (ys : good list) :
    {u : unit | none_above allowed (largest allowed ys) ys} =
  none_above_from allowed ys (largest allowed ys)

(* A share of an area that is at least as large is at most 100%. *)
let (share_range @ total) (y : good) (m : {m : int | sown y <= m && m <= 100_000_000_000_000})
    (q : {q : int | is_share (sown y) m q}) : {u : unit | -1 <= q && q <= 10_000} =
  sown_range y; is_share_def (sown y) m q;
  if 0 < m then begin Quotient.whole_def (sown y * 10_000) m q; () end else ()

(* The rounded share of two areas is one number. *)
let (share_unique @ total) (a : int) (b : int) (q : {q : int | is_share a b q}) (r : {r : int | is_share a b r}) :
    {u : unit | q = r} =
  is_share_def a b q; is_share_def a b r;
  if 0 <= a && 0 < b then begin
    Quotient.whole_def (a * 10_000) b q; Quotient.whole_def (a * 10_000) b r;
    if q < r then () else if r < q then () else ()
  end else ()
