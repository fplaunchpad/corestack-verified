(* The program, from the bytes of the input file to those of the output file and to the characters of the page. *)
open Walk_spec
open Window_spec
open File_spec
open File
open Answer_spec
open Around_spec
open Patch
open Around
open Alone

(* {1 What an accepted file has} *)

let (accepted @ total) (b : {b : bytes | refused b === None}) :
    {u : unit | 0 < rows b && rows b <= 1_000_000_000 && 0 < cols b && cols b <= 1_000_000_000 && 0 < pixels b && pixels b <= 1_000_000_000 && Bigint.equal (Bigint.of_int (pixels b)) (Size.places b)
      && (not (on_ground (entry b)) || rows_right b (rows b)) && arguments_right b && maps (entry b) <> 0 && maps_right b (maps (entry b)) && Size.has_length b && 64 <= Iarray.length b} =
  refused_def b; Size.grid_right_def b; pixels_def b; whole_def (Size.places b); Size.places_def b;
  let h = Bigint.of_int (rows b) in let d = Bigint.of_int (cols b) in
  if 1 <= rows b && 1 <= cols b then begin Window.Grid.inside 0Z h d; Window.Grid.inside 0Z d h end else ()

(* The new grid has pixels, and not more than the old one. *)
let (new_grid @ total) (b : {b : bytes | refused b === None}) : {u : unit | 0 < out_cols b && 0 < out_rows b && 0 < out_pixels b && out_pixels b <= pixels b} =
  accepted b; out_rows_def b; out_cols_def b; out_pixels_def b; new_side_def (rows b); new_side_def (cols b); Size.places_def b;
  let h = Bigint.of_int (rows b) in let d = Bigint.of_int (cols b) in let h1 = Bigint.of_int (new_side (rows b)) in let d1 = Bigint.of_int (new_side (cols b)) in
  if entry b = 216 then begin
    Window.Grid.inside 0Z h1 d1; Window.Nearer.grows h1 h d1; Window.Nearer.grows d1 d h; whole_def (Bigint.( * ) h1 d1) end else ()

(* {1 Room}  This is the one step without a proof that it ends: it stops the program when there is no memory. *)

let space (n : {n : int | 0 <= n}) (more : {m : int | 0 <= m}) (h : {h : int | 0 <= h}) : {r : rooms | Iarray.length r.cells = n && Iarray.length r.more = more && Iarray.length r.lists = h} =
  let nothing : int list = [] in
  { cells = Fill.blank n 0; more = Fill.blank more 0; lists = Fill.blank h nothing }

(* What is asked for, and [None] when the file is refused. *)
type want = { cells_ : int; more_ : int; lists_ : int }
type plan = Stop of reason | Go of job * sides * want
let[@def] has_room (b : bytes) (w : want) (r : rooms) = Iarray.length r.cells = w.cells_ && Iarray.length r.more = w.more_ && Iarray.length r.lists = w.lists_
let[@def] wanted (b : bytes) (w : want) =
  w.cells_ = (if on_ground (entry b) then pixels b else out_pixels b) && w.more_ = (if on_ground (entry b) then pixels b + 1 else 0) && w.lists_ = (if on_ground (entry b) then rows b else 0)
let[@def] plan_right (b : bytes) (p : plan) : bool @ ghost = ghost_ (
  match refused b, p with
  | Some why, Stop said -> why === said
  | None, Go (j, o, w) -> is_job b j && is_sides b o && wanted b w && 0 <= w.cells_ && 0 <= w.more_ && 0 <= w.lists_
  | _ -> false)

let (plan @ total) (s : string) : {p : plan | plan_right (View.contents s) p} =
  let j = job_of s in
  match refusal s j with
  | Some why -> ghost_ (plan_right_def (View.contents s) (Stop why)); Stop why
  | None ->
    ghost_ (accepted (View.contents s); new_grid (View.contents s); is_job_def (View.contents s) j);
    let o = sides_of (ghost_ (View.contents s)) j in
    ghost_ (is_sides_def (View.contents s) o);
    let on = on_ground j.e in
    let w = { cells_ = if on then j.n else o.n_; more_ = if on then j.n + 1 else 0; lists_ = if on then j.h else 0 } in
    ghost_ (wanted_def (View.contents s) w; plan_right_def (View.contents s) (Go (j, o, w)));
    Go (j, o, w)

(* {1 The answer} *)

let (asked @ total) (b : {b : bytes | refused b === None && on_ground (entry b)}) :
    {u : unit | (entry b = 207 || entry b = 217 || entry b = 209) && (entry b = 209 || patches_asked b) && (entry b = 217 || far_asked b) && out_pixels b = pixels b && out_rows b = rows b && out_cols b = cols b} =
  accepted b; on_ground_def (entry b); arguments_right_def b; patches_asked_def b; far_asked_def b; out_pixels_def b; out_rows_def b; out_cols_def b

let (answer_of @ total) (s : string) (p : {p : plan | plan_right (View.contents s) p}) (r : {r : rooms | match p with Stop _ -> true | Go (_, _, w) -> has_room (View.contents s) w r}) :
    {a : answer | right (View.contents s) a} =
  ghost_ (plan_right_def (View.contents s) p);
  match p with
  | Stop why -> ghost_ (right_def (View.contents s) (Refused why)); Refused why
  | Go (j, o, w) ->
    let b = ghost_ (View.contents s) in
    ghost_ (accepted b; new_grid b; is_job_def b j; is_sides_def b o; wanted_def b w; has_room_def b w r; room_for_def b r);
    let finish (m : {m : made | made_right (View.contents s) m}) : {a : answer | right (View.contents s) a} = ghost_ (right_def (View.contents s) (Made m)); Made m in
    if on_ground j.e then begin
      ghost_ (asked b);
      if j.e = 209 then begin
        let lists = views_of s (ghost_ b) j Round r.lists in
        let c = among_of s (ghost_ b) j r lists in
        let out = context_of s (ghost_ b) j r lists c in
        let m = { h = o.h_; d = o.d_; out; inner = ghost_ c.parts } in
        ghost_ (is_parts_def b c; made_right_def b m); finish m end
      else begin
        let k = sizes_of s (ghost_ b) j r in
        ghost_ (is_sized_def b k; sizes_right_def { b; i = k.all });
        if j.e = 217 then begin
          let m = { h = o.h_; d = o.d_; out = k.sizes_; inner = ghost_ k.all } in ghost_ (made_right_def b m); finish m end
        else begin
          let out = ring_of s (ghost_ b) j r k in
          let m = { h = o.h_; d = o.d_; out; inner = ghost_ k.all } in ghost_ (made_right_def b m); finish m end end end
    else begin
      let out = Made.table is_alone (ghost_ b) o.n_ (fun p -> ghost_ (is_alone_def b p (alone b p)); value_of s j o p) r.cells in
      let g = ghost_ { t = out; rows = 0; cols = 0; out = 0 } in
      let m = { h = o.h_; d = o.d_; out; inner = ghost_ { ground = g; own = out; first = out; steps = 0Z; sizes = out; among = g } } in
      ghost_ (on_ground_def (entry b); made_right_def b m); finish m end

(* The whole. Between two steps that end it asks for the room. *)
let run (s : string) : {a : answer | right (View.contents s) a} =
  let p = plan s in
  ghost_ (plan_right_def (View.contents s) p);
  match p with
  | Stop _ -> let none = space 0 0 0 in answer_of s p none
  | Go (_, _, w) -> let r = space w.cells_ w.more_ w.lists_ in ghost_ (has_room_def (View.contents s) w r); answer_of s p r

(* {1 What is written} *)

let (page_of @ total) (a : answer) : {t : int list | t === page a} =
  ghost_ (page_def a);
  match a with
  | Refused _ -> page a
  | Made m -> Words.append [109; 97; 100; 101; 32] (Digits.write (Bigint.of_int m.h) (32 :: Digits.write (Bigint.of_int m.d) [10]))

(* The bytes of the output file, one pixel at a time. The next pixel is [p]. *)
type place = { p : int }
let[@def] is_place (m : made) (q : place) = 0 <= q.p && q.p <= Iarray.length m.out
let (first @ total) (m : made) : {q : place | is_place m q && q.p = 0} @ unique = ghost_ (is_place_def m { p = 0 }); { p = 0 }

type step = Done | Bytes of int list @@ aliased * place

(* A place is used up by asking for its bytes, and they come with the place of the next pixel. After the last pixel there is none. *)
let (next @ total) (m : made) (q : {q : place | is_place m q} @ unique) :
    {r : step | match r with
      | Done -> q.p = Iarray.length m.out
      | Bytes (l, later) -> q.p < Iarray.length m.out && l === four (at m.out q.p) && later.p = q.p + 1 && is_place m later} @ unique =
  let p = q.p in
  ghost_ (is_place_def m q; is_place_def m { p = p + 1 });
  if p < Iarray.length m.out then Bytes (four (item m.out p), { p = p + 1 }) else Done
