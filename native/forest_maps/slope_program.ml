(* Program C, from the bytes of its file to those of the output and to the characters of the page. *)
open Bytes_spec
open Slope_spec
open Slope
module View = Vox_string_view

type plan = Stop of reason | Go of job
let[@def] plan_right (b : bytes) (p : plan) : bool @ ghost = ghost_ (match refused b, p with Some why, Stop said -> why === said | None, Go j -> is_job b j | _ -> false)
let (plan @ total) (s : string) : {p : plan | plan_right (View.contents s) p} =
  let j = job_of s in match check s j with
  | Some why -> ghost_ (plan_right_def (View.contents s) (Stop why)); Stop why
  | None -> ghost_ (plan_right_def (View.contents s) (Go j)); Go j
let (answer_of @ total) (s : string) (p : {p : plan | plan_right (View.contents s) p}) : {a : answer | right (View.contents s) a} =
  ghost_ (plan_right_def (View.contents s) p);
  match p with
  | Stop why -> ghost_ (right_def (View.contents s) (Refused why)); Refused why
  | Go j -> let m = { h = j.h_; w = j.w_ } in ghost_ (is_job_def (View.contents s) j; right_def (View.contents s) (Made m)); Made m
let (page_of @ total) (a : answer) : {t : int list | t === page a} = page a

(* An array for the bounds of all angles when there are many pixels. This is the one step without a proof that it ends, as Vox has no total
   function that makes an array: it stops the program when there is no memory. *)
let space (p : plan) : {t : level iarray | Iarray.length t = 0 || Iarray.length t = 90_000} =
  match p with
  | Go j when 4_000 < j.n -> Fill.blank 90_000 { low1 = 0Z; high1 = 0Z; low2 = 0Z; high2 = 0Z }
  | _ -> [: :]

(* {1 The bytes of OUT}  Those of one pixel after those of the other. *)

type place = { p : int }
let[@def] is_place (j : job) (q : place) = 0 <= q.p && q.p <= j.n
let[@def] can_write (b : bytes) (j : job) : bool @ ghost = ghost_ (refused b === None && is_job b j)
(* The slope that the bytes stand for, for the proof alone. *)
type written = { of_pixel : slope @@ ghost }
type step = Done | Bytes of int list @@ aliased * written @@ aliased * place

let (first @ total) (s : string) (j : {j : job | can_write (View.contents s) j}) : {q : place | is_place j q && q.p = 0} @ unique =
  ghost_ (let b = View.contents s in can_write_def b j; is_job_def b j; accepted b; pixels_def b; spot_is (cols b) (rows b) 0; is_place_def j { p = 0 }); { p = 0 }
let (next @ total) (s : string) (j : {j : job | can_write (View.contents s) j}) (t : {t : level iarray | levels_right t}) (q : {q : place | is_place j q} @ unique) :
    {r : step | match r with
      | Done -> q.p = j.n
      | Bytes (l, v, later) -> q.p < j.n && is_part (View.contents s) q.p v.of_pixel l && later.p = q.p + 1 && is_place j later} @ unique =
  let p = q.p in
  ghost_ (let b = View.contents s in can_write_def b j; is_job_def b j; accepted b; pixels_def b; spot_is (cols b) (rows b) 0; is_place_def j { p }; is_place_def j { p = p + 1 });
  if p < j.n then begin
    let v = result_of s j t p in let l = four v.s (one (if v.sure then 1 else 0) []) in
    ghost_ (slope_bytes_def v; is_part_def (View.contents s) p v l); Bytes (l, { of_pixel = ghost_ v }, { p = p + 1 }) end
  else Done
(* What the runner writes from: nothing after a refusal. *)
type output = Nothing | Ready of job
let (output_of @ total) (s : string) (p : {p : plan | plan_right (View.contents s) p}) :
    {o : output | match o, refused (View.contents s) with Nothing, Some _ -> true | Ready j, None -> can_write (View.contents s) j | _ -> false} =
  ghost_ (plan_right_def (View.contents s) p); match p with Stop _ -> Nothing | Go j -> ghost_ (can_write_def (View.contents s) j); Ready j
