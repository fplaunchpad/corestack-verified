(* The code for the watersheds of a tehsil. The area of each region is worked out once, and a shared area only where the boxes meet. *)
open Form_spec
open Shape_spec
open Region_spec
open Shape_code
open Tehsil_spec

type listed = { rows_ : cell list list; empty : Bigint.t }
let rec (listed_of @ total) (meet : int) (least : int) (t : {b : boxed | is_boxed b}) (l : region list) : {r : listed | r.rows_ === chosen meet least t.o l && r.empty = empty_count l} =
  ghost_ (chosen_def meet least t.o l; empty_count_def l);
  match l with
  | [] -> { rows_ = []; empty = 0Z }
  | g :: later ->
    let r = listed_of meet least t later in let own = area g.shape in let b = boxed g.shape in
    ghost_ (is_chosen_def meet least t.o g);
    let empty = if positive own then Bigint.add 0Z r.empty else Bigint.add 1Z r.empty in
    if meet = 1 then (if touch_of b t then { rows_ = [ N (big g.number); share (shared_of b t) own ] :: r.rows_; empty } else { rows_ = r.rows_; empty })
    else begin
      let s = shared_of b t in
      if positive s && enough (big least) s own then { rows_ = [ N (big g.number); share s own ] :: r.rows_; empty } else { rows_ = r.rows_; empty } end
let (answer_of @ total) (q : question) : {r : cell list list | r === answer q} =
  ghost_ (answer_def q); let r = Region_code.regions_of q.two in let l = listed_of q.a q.b (boxed (tehsil q.asked q.one)) r in
  [ N (found_count q.asked q.one); N (blank_count q.one); N l.empty ] :: l.rows_
