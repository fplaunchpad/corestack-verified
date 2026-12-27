(* The areas of the rows of a grid. *)
open Shared_whole
open Ground_answer

let wrong () = failwith "an array was filled wrongly"

(* The last of the first [n] rows that has no pixel or no area. *)
let rec (fault @ total) (i : {i : input | frame_exact i.frame && counted i}) (n : {n : int | 0 <= n && n <= i.rows}) :
    {o : refusal option | match o with None -> true | Some f -> refusal_right i f} =
  if n = 0 then None
  else begin
    let r = i.first + (n - 1) in
    if not (Row.fits i.frame r) then (let f = No_pixel r in ghost_ (counted_def i; refusal_right_def i f); Some f)
    else if not (Row.has_area i.frame r) then (let f = No_area r in ghost_ (counted_def i; refusal_right_def i f); Some f)
    else fault i (n - 1)
  end
[@@decreases let n : int = n in n]

let (get @ total) (a : int iarray) (k : int) : {v : int | v = at a k} =
  ghost_ (at_def a k); if 0 <= k && k < Iarray.length a then Iarray.Refined.get a k else -1

let rec (checked @ total) (i : input) (a : int iarray) (n : {n : int | 0 <= n}) : {b : bool | b = are_areas i a n} =
  ghost_ (are_areas_def i a n);
  if n = 0 then true
  else begin
    let r = i.first + (n - 1) in
    Row.fits i.frame r && Row.has_area i.frame r && Bigint.( = ) (Bigint.of_int (get a (n - 1))) (Row.area i.frame r)
      && checked i a (n - 1)
  end
[@@decreases let n : int = n in n]

let rec (surely @ total) (i : input) (n : {n : int | 0 <= n}) : {b : bool | b = all_sure i n} =
  ghost_ (all_sure_def i n);
  if n = 0 then true else Row.sure i.frame (i.first + (n - 1)) && surely i (n - 1)
[@@decreases let n : int = n in n]

let number (v : Bigint.t) = match Bigint.to_int_opt v with Some k -> k | None -> -1

(* Library code fills the array, and then every row is compared. Not total: it stops when the array was filled
   wrongly. *)
let run (i : input) : {a : answer | right i a} =
  let refused (f : {f : refusal | refusal_right i f}) : {a : answer | right i a} =
    let a = Refused f in ghost_ (right_def i a); a in
  if not (frame_exact i.frame) then (ghost_ (refusal_right_def i Not_whole); refused Not_whole)
  else if not (counted i) then (ghost_ (refusal_right_def i Too_many); refused Too_many)
  else match (ghost_ (counted_def i); fault i i.rows) with
    | Some f -> refused f
    | None ->
      let cm2 = (Iarray.init : int -> local_ (int -> int) -> int iarray) i.rows (fun k -> number (Row.area i.frame (i.first +
        k))) in
      if Iarray.length cm2 = i.rows && checked i cm2 i.rows then begin
        let a = Areas { cm2; nearest = surely i i.rows } in ghost_ (right_def i a); a
      end else wrong ()
