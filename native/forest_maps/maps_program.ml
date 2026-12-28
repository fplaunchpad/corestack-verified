(* Program A, from the bytes of its file to those of the output and to the characters of the page. *)
open Bytes_spec
open Maps_spec
open Maps_read
open Maps
open Threshold
open Walk_spec
module View = Vox_string_view

(* {1 What is asked for}  The sides of the new grid and its pixels. *)

type want = { h_ : int; d_ : int; n_ : int }
type plan = Stop of reason | Go of job * sides * want
let[@def] wanted (b : bytes) (w : want) =
  Bigint.of_int w.h_ = new_rows b && Bigint.of_int w.d_ = new_cols b && w.n_ = spot w.d_ w.h_ 0 && 1 <= w.h_ && w.h_ <= 16_777_216 && 1 <= w.d_ && w.d_ <= 16_777_216 && 1 <= w.n_ && w.h_ <= w.n_ && w.d_ <= w.n_
let[@def] plan_right (b : bytes) (p : plan) : bool @ ghost = ghost_ (
  match refused b, p with
  | Some why, Stop said -> why === said
  | None, Go (j, o, w) -> is_job b j && is_sides b o && wanted b w
  | _ -> false)
(* How long the two arrays have to be that the runner makes: one with a number for each pixel, and one with a row for each new row. *)
let[@def] pixels_asked (p : plan) = match p with Stop _ -> 0 | Go (_, _, w) -> w.n_
let[@def] rows_asked (p : plan) = match p with Stop _ -> 0 | Go (_, _, w) -> w.h_
let[@def] room_asked (p : plan) = 0 <= pixels_asked p && 0 <= rows_asked p

let (plan @ total) (s : string) : {p : plan | plan_right (View.contents s) p && room_asked p} =
  let j = job_of s in
  match check s j with
  | Bad why -> ghost_ (pixels_asked_def (Stop why); rows_asked_def (Stop why); is_checked_def (View.contents s) (Bad why); plan_right_def (View.contents s) (Stop why); room_asked_def (Stop why)); Stop why
  | Good o ->
    ghost_ (is_checked_def (View.contents s) (Good o); is_sides_def (View.contents s) o; new_sides (View.contents s));
    let h_ = whole o.tall_side in let d_ = whole o.wide_side in
    ghost_ (whole_def o.tall_side; whole_def o.wide_side; spot_is d_ h_ 0 0; Count.inside 0Z (Bigint.of_int h_) (Bigint.of_int d_); Count.inside 0Z (Bigint.of_int d_) (Bigint.of_int h_));
    let w = { h_; d_; n_ = spot d_ h_ 0 } in
    ghost_ (wanted_def (View.contents s) w; plan_right_def (View.contents s) (Go (j, o, w)); pixels_asked_def (Go (j, o, w)); rows_asked_def (Go (j, o, w)); room_asked_def (Go (j, o, w)));
    Go (j, o, w)

let (pixels_of @ total) (p : {p : plan | room_asked p}) : {n : int | 0 <= n && n = pixels_asked p} = ghost_ (room_asked_def p; pixels_asked_def p); match p with Stop _ -> 0 | Go (_, _, w) -> w.n_
let (rows_of @ total) (p : {p : plan | room_asked p}) : {n : int | 0 <= n && n = rows_asked p} = ghost_ (room_asked_def p; rows_asked_def p); match p with Stop _ -> 0 | Go (_, _, w) -> w.h_

(* {1 The answer}  It begins with an array for the pixels and one for the rows. What is in them does not matter. *)

let (answer_of @ total) (s : string) (p : {p : plan | plan_right (View.contents s) p}) (for_pixels : {r : int iarray | Iarray.length r = pixels_asked p}) (for_lines : {r : int iarray iarray | Iarray.length r = rows_asked p}) : {a : answer | right (View.contents s) a} =
  ghost_ (plan_right_def (View.contents s) p; pixels_asked_def p; rows_asked_def p);
  match p with
  | Stop why -> ghost_ (right_def (View.contents s) (Refused why)); Refused why
  | Go (j, o, w) ->
    let b = ghost_ (View.contents s) in
    ghost_ (accepted b; is_job_def b j; wanted_def b w; is_sides_def b o; axes b);
    let for_rows = Vox_iarray.sub for_pixels 0 w.h_ in let for_cols = Vox_iarray.sub for_pixels 0 w.d_ in
    let down = Axis.sources (axis_down (ghost_ b) j) j.rows_ w.h_ for_rows in
    let across = Axis.sources (axis_across (ghost_ b) j) j.cols_ w.d_ for_cols in
    let g = { h = w.h_; d = w.d_; from_rows = down.of_each; from_cols = across.of_each } in
    let f = ghost_ { b = View.contents s; g } in
    let sure = o.sides_sure && down.all_sure && across.all_sure in
    ghost_ (grid_from_def f; grid_sure_def f; places_def g);
    let mark1 = marks_of s j f g 1 for_cols for_lines in
    let far1 = distances_of s j f g 1 mark1 for_cols for_lines w.n_ for_pixels in
    let limit = limit_of s j f g (ghost_ mark1) w.n_ far1 in
    let mark2 = marks_of s j f g 2 for_cols for_lines in
    let far2 = distances_of s j f g 2 mark2 for_cols for_lines w.n_ for_pixels in
    let mark3 = marks_of s j f g 3 for_cols for_lines in
    let far3 = distances_of s j f g 3 mark3 for_cols for_lines w.n_ for_pixels in
    let m = { grid = g; sure; far1; far2; far3; limit; mark1 = ghost_ mark1; mark2 = ghost_ mark2; mark3 = ghost_ mark3 } in
    ghost_ (made_right_def b m; right_def b (Made m)); Made m

(* {1 What is written} *)

let (page_of @ total) (a : answer) : {t : int list | t === page a} = page a

(* OUT comes in parts. The next one is [k]. *)
type place = { k : int }
let[@def] is_place (m : made) (q : place) = 0 <= q.k && q.k <= parts m
let[@def] can_write (b : bytes) (m : made) : bool @ ghost = ghost_ (refused b === None && made_right b m)

type step = Done | Bytes of int list @@ aliased * place

let (parts_are @ total) (b : bytes) (m : {m : made | can_write b m}) : {u : unit | parts m = m.grid.h + m.grid.d + places m.grid && 3 <= parts m && parts m <= 50_331_648} =
  can_write_def b m; made_right_def b m; grid_is { b; g = m.grid }; parts_def m

(* What the runner writes from: nothing after a refusal. *)
type output = Nothing | Ready of job * made
let[@def] is_output (b : bytes) (a : answer) (o : output) : bool @ ghost = ghost_ (
  match o, a with Nothing, Refused _ -> true | Ready (j, m), Made n -> is_job b j && can_write b m && m === n | _ -> false)
let (output_of @ total) (s : string) (p : {p : plan | plan_right (View.contents s) p}) (a : {a : answer | right (View.contents s) a}) :
    {o : output | is_output (View.contents s) a o && (match o with Nothing -> true | Ready (j, m) -> is_job (View.contents s) j && can_write (View.contents s) m)} =
  ghost_ (let b = View.contents s in plan_right_def b p; right_def b a; is_output_def b a Nothing);
  match p, a with
  | Go (j, _, _), Made m -> ghost_ (can_write_def (View.contents s) m; is_output_def (View.contents s) a (Ready (j, m))); Ready (j, m)
  | _ -> Nothing

let (first @ total) (s : string) (m : {m : made | can_write (View.contents s) m}) : {q : place | is_place m q && q.k = 0} @ unique =
  ghost_ (parts_are (View.contents s) m; is_place_def m { k = 0 }); { k = 0 }

(* A place is used up by asking for its bytes, and they come with the next place. After the last part there is none. *)
let (next @ total) (s : string) (j : {j : job | is_job (View.contents s) j}) (m : {m : made | can_write (View.contents s) m}) (q : {q : place | is_place m q} @ unique) :
    {r : step | match r with
      | Done -> q.k = parts m
      | Bytes (l, later) -> q.k < parts m && l === part (View.contents s) m q.k && later.k = q.k + 1 && is_place m later} @ unique =
  let k = q.k in let g = m.grid in let f = ghost_ { b = View.contents s; g } in
  ghost_ (parts_are f.b m; can_write_def f.b m; made_right_def f.b m; grid_is f; is_place_def m { k }; is_place_def m { k = k + 1 }; part_def f.b m k; is_job_def f.b j);
  if k < g.h then Bytes (four (at g.from_rows k) [], { k = k + 1 })
  else if k < g.h + g.d then Bytes (four (at g.from_cols (k - g.h)) [], { k = k + 1 })
  else begin
    let p = k - g.h - g.d in
    if p < Iarray.length m.far1 then begin
      ghost_ (distances_right_def { x = { f; y = 1 }; l = m.mark1 } m.far1; place_is f p);
      let r = row g.d p in let c = col g.d p in
      let o = origin_of f g j.cols_ r c in let q = states_of s j f r c o in
      let d1 = at m.far1 p in let d2 = at m.far2 p in let d3 = at m.far3 p in
      ghost_ (pixel_bytes_def f r c d1 d2 d3);
      let l = one (taken_of s j.n f r c o 0) (four (taken_of s j.n f r c o 1) (one q.#s1 (one q.#s2 (one q.#s3 (one q.#t1 (one q.#t2 (one q.#t3
        (periods q.#s1 q.#s2 q.#s3 (periods q.#t1 q.#t2 q.#t3 (four d1 (four d2 (four d3 [])))))))))))) in
      Bytes (l, { k = k + 1 }) end
    else begin ghost_ (distances_right_def { x = { f; y = 1 }; l = m.mark1 } m.far1); Done end end
