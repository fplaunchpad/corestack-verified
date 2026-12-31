(* When an outline has reason 3, and that an outline without an edge has reason 2. *)
open Bigint
open Edge_spec
open Part_spec

(* What the walk finds for an outline. *)
let[@def] walked (fill : t) (o : Land_spec.outline) : Part_walk.answer = Part_walk.find_parts (pieces_in_order (Border_spec.border (Question_spec.fill_of fill) (Question_spec.shape_of o)))
let[@def] edges_for (fill : t) (o : Land_spec.outline) : arrow list = repaired (Question_spec.fill_of fill) (Question_spec.shape_of o)
let (reason_is_3 @ total) (fill : t) (o : Land_spec.outline) : {u : unit | (Rule_plain.reason_of fill (Some o) = 3Z) === not (passes_all (edges_for fill o) (walked fill o))} =
  let f = Question_spec.fill_of fill in let s = Question_spec.shape_of o in walked_def fill o; edges_for_def fill o; repaired_def f s;
  Rule_plain.reason_of_def fill (Some o); Rule_plain.parts_of_def fill o; parts_given_def f s; parts_of_def f s; parts_from_def (Border_spec.border f s)

(* Nothing goes in, so nothing comes out, and that passes. *)
let (no_piece @ total) (b : Border_spec.piece list) : {u : unit | match in_order (arrows_of b) with [] -> (match b with [] -> true | _ :: _ -> false) | _ :: _ -> true} =
  let l = arrows_of b in arrows_of_def b;
  match b with [] -> () | p :: _ -> let x = arrow_of p in let none : arrow list = [] in Part_laws.often_ordered x l; Part_plain.often_def x l; Part_plain.often_def x none; Part_laws.edge_same x x; (match l with [] -> () | _ :: more -> Sum_laws.none_less x more)
let rec (laid_none @ total) (n : t) : {u : unit | (match lay_in n [] with [] -> true | _ :: _ -> false)} = let e : laid_piece list list = [] in lay_in_def n e; lay_two_def e; lay_all_def e; if 0Z < n then laid_none (n - 1Z) else ()
[@@decreases if 0Z < n then n else 0Z]
let rec (woven_none @ total) (n : t) : {u : unit | (match Part_walk.weave_in n [] with [] -> true | _ :: _ -> false)} = let e : Part_walk.bend list list = [] in Part_walk.weave_in_def n e; Part_walk.weave_two_def e; Part_walk.weave_all_def e; if 0Z < n then woven_none (n - 1Z) else ()
[@@decreases if 0Z < n then n else 0Z]
let rec (joined_none @ total) (n : t) : {u : unit | (match joined_in n [] with [] -> true | _ :: _ -> false)} = let e : arrow list list = [] in joined_in_def n e; joined_by_two_def e; all_joined_def e; if 0Z < n then joined_none (n - 1Z) else ()
[@@decreases if 0Z < n then n else 0Z]
let rec (in_one_none @ total) (n : t) : {u : unit | (match Part_check.in_one_in n [] with [] -> true | _ :: _ -> false)} = let e : Row_check.marked list list = [] in Part_check.in_one_in_def n e; Part_check.in_one_by_two_def e; Part_check.all_in_one_def e; if 0Z < n then in_one_none (n - 1Z) else ()
[@@decreases if 0Z < n then n else 0Z]
let (nothing_passes @ total) (u : unit) : {u : unit | passes_all [] (Part_walk.find_parts (pieces_in_order []))} =
  let b : Border_spec.piece list = [] in let lp : laid_piece list = [] in
  pieces_in_order_def b; with_arrows_def b; laid_none 32Z; pieces_only_def lp;
  let bare : t Part_walk.table = Part_walk.Bare in let marks : bool Part_walk.table = Part_walk.Bare in let j = { Part_walk.next = bare; corner = bare; number = 1Z; last_out = None; waiting = None } in
  let r = { Part_walk.path = []; there = marks; used = marks; loops = [] } in let no_bend : Part_walk.bend list = [] in
  let s = { Part_walk.holes_in = Part_walk.Bare; outers = [] } in let lists : t list Part_walk.table = Part_walk.Bare in let nests : Part_walk.nest Part_walk.table = Part_walk.Bare in let ps : Border_spec.piece Part_walk.table = Part_walk.Bare in
  Part_walk.find_parts_def b; Part_walk.many_pieces_def b; Part_walk.all_ends_def b 1Z; woven_none 32Z; Part_walk.join_all_def no_bend j; Part_walk.all_loops_def 0Z j b 1Z r; Part_walk.by_number_def b 1Z Part_walk.Bare; Part_walk.heights_of_def no_bend; Part_walk.loops_by_first_def [] Part_walk.Bare;
  Part_walk.sort_out_def 0Z lists nests s; Part_walk.parts_with_def [] lists nests s bare ps;
  let a = Part_walk.find_parts (pieces_in_order b) in let none : arrow list = [] in let f : Part_walk.found list = [] in let l : Part_check.loops list = [] in let w : Row_check.marked list = [] in let g : Part_plain.part_ list = [] in
  passes_all_def none a; parts_only_def f; of_all_def l; in_order_def none; each_alone_def none; joined_none 32Z; same_arrows_def none none; rings_pass_def f; Part_check.nested_def a.Part_walk.heights l; Part_check.right_parts_def l; Part_check.all_deeper_def l; Part_check.of_parts_def 0Z l;
  Part_check.by_height_def w; Part_check.one_by_one_def w; in_one_none 32Z; Sweep_check.without_fault_def a.Part_walk.heights w; Sweep_check.is_empty_def w; given_parts_def f; Part_plain.in_right_order_def g; Part_plain.each_in_order_def g; Part_plain.first_of_parts_def g; Edge_plain.all_in_order_def none
let (without_edges_2 @ total) (fill : t) (o : Land_spec.outline) : {u : unit | match edges_for fill o with [] -> Rule_plain.reason_of fill (Some o) = 2Z | _ :: _ -> true} =
  let f = Question_spec.fill_of fill in let s = Question_spec.shape_of o in let b = Border_spec.border f s in edges_for_def fill o; repaired_def f s; no_piece b;
  match edges_for fill o with _ :: _ -> () | [] -> nothing_passes (); reason_is_3 fill o; walked_def fill o; Reply_laws.two_for_no_edge fill o; Reply_laws.edges_behind_def fill o

(* {1 For a reader}  For each outline of a question that is not refused. *)
let (three_when_not_passed @ total) (q : Asked_form.question) (i : {i : t | 1Z <= i}) (o : {o : Land_spec.outline | Answer_plain.outline_at q.Asked_form.lands i === Some (Some o)}) :
    {u : unit | let a = Question_spec.reply (Asked_form.asked q) in not (Plain.out a 0Z === Some 0Z) || (Plain.out a (Answer_plain.place_of q i) === Some 3Z) === not (passes_all (edges_for q.Asked_form.fill o) (walked q.Asked_form.fill o))} =
  Answer_laws.told_at q i; let a = Question_spec.reply (Asked_form.asked q) in let p = Answer_plain.place_of q i in let fill = q.Asked_form.fill in Rule_plain.outline_told_def fill a p (Some o); Plain.gives_def a p (Rule_plain.reason_of fill (Some o)); reason_is_3 fill o
let (two_without_an_edge @ total) (q : Asked_form.question) (i : {i : t | 1Z <= i}) (o : {o : Land_spec.outline | Answer_plain.outline_at q.Asked_form.lands i === Some (Some o)}) :
    {u : unit | let a = Question_spec.reply (Asked_form.asked q) in not (Plain.out a 0Z === Some 0Z) || (Plain.out a (Answer_plain.place_of q i) === Some 2Z) === (match repaired (Question_spec.fill_of q.Asked_form.fill) (Question_spec.shape_of o) with [] -> true | _ :: _ -> false)} =
  Answer_laws.told_at q i; let a = Question_spec.reply (Asked_form.asked q) in let p = Answer_plain.place_of q i in let fill = q.Asked_form.fill in Rule_plain.outline_told_def fill a p (Some o); Plain.gives_def a p (Rule_plain.reason_of fill (Some o));
  without_edges_2 fill o; edges_for_def fill o; Reply_laws.two_for_no_edge fill o; Reply_laws.edges_behind_def fill o
