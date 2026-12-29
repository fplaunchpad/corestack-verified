(* The code for works in an area and facilities inside villages. Each outline goes with its box, and the numbers that were seen with a tree. *)
open Form_spec
open Shape_spec
open Region_spec
open Shape_code
open Within_spec

type held = { n : int; b : boxed }
let[@def] rec all_held (h : held list) (l : line list) : bool @ ghost = ghost_ (
  match h with [] -> (match l with [] -> true | _ -> false) | k :: h -> (match l with [] -> false | g :: l -> k.n = village_number g && k.b.o === shape_of g && is_boxed k.b && all_held h l))
let rec (held_of @ total) (l : line list) : {h : held list | all_held h l} =
  match l with [] -> ghost_ (all_held_def [] []); [] | g :: later -> let h = { n = village_number g; b = boxed (shape_of g) } :: held_of later in ghost_ (all_held_def h l); h

let rec (in_some_of @ total) (p : corner) (h : held list) (l : line list @ ghost) (fact : {u : unit | all_held h l} @ ghost) : {r : bool | r = in_some p l} =
  ghost_ (all_held_def h l; in_some_def p l);
  match h with [] -> false | k :: later -> inside_of p k.b || in_some_of p later (ghost_ (match l with [] -> [] | _ :: more -> more)) (ghost_ ())
let rec (works_of @ total) (h : held list) (l : line list @ ghost) (fact : {u : unit | all_held h l} @ ghost) (w : line list) : {r : cell list | r === works l w} =
  ghost_ (works_def l w);
  match w with
  | [] -> []
  | k :: later -> ghost_ (work_def l k.place); let c = (match k.place with At p -> if in_some_of p h (ghost_ l) (ghost_ ()) then N 1Z else N 0Z | _ -> M) in c :: works_of h (ghost_ l) (ghost_ ()) later
let (works_answer_of @ total) (q : question) : {r : cell list list | r === works_answer q} =
  ghost_ (works_answer_def q); let l = works_of (held_of q.one) (ghost_ q.one) (ghost_ ()) q.two in [ N (count_cell (N 1Z) l); N (count_cell (N 0Z) l); N (count_cell M l) ] :: one_each l

(* The villages that hold a point, and whether it is in the land without a number. *)
type found = { numbers : int list; loose : bool }
let rec (found_of @ total) (p : corner) (h : held list) (l : line list @ ghost) (fact : {u : unit | all_held h l} @ ghost) : {r : found | r.numbers === holders p l && r.loose = in_loose p l} =
  ghost_ (all_held_def h l; holders_def p l; in_loose_def p l);
  match h with
  | [] -> { numbers = []; loose = false }
  | k :: later ->
    let r = found_of p later (ghost_ (match l with [] -> [] | _ :: more -> more)) (ghost_ ()) in
    if inside_of p k.b then begin
      ghost_ (match l with [] -> () | g :: _ -> village_number_def g);
      if 1 <= k.n then { r with numbers = put_in k.n r.numbers } else { r with loose = true } end else r
let rec (fates_of @ total) (s : {s : Seen_code.seen | Seen_code.is_seen s}) (h : held list) (l : line list @ ghost) (fact : {u : unit | all_held h l} @ ghost) (m : line list) : {r : fate list | r === fates s.Seen_code.list l m} =
  ghost_ (fates_def s.Seen_code.list l m);
  match m with
  | [] -> []
  | k :: later ->
    ghost_ (fate_def s.Seen_code.list l k); let n = facility_number k in
    let f = (if Seen_code.has s n then Repeat else match k.place with
      | At p -> ghost_ (places_of_def p l); let r = found_of p h (ghost_ l) (ghost_ ()) in Counts (n, has_name k, (match r.numbers with [] -> if r.loose then [ 0 ] else [] | v :: more -> v :: more))
      | _ -> No_position) in
    f :: fates_of (Seen_code.with_ s n) h (ghost_ l) (ghost_ ()) later
let (facilities_answer_of @ total) (q : question) : {r : cell list list | r === facilities_answer q} =
  ghost_ (facilities_answer_def q); let l = fates_of (Seen_code.none ()) (held_of q.one) (ghost_ q.one) (ghost_ ()) q.two in let c = counts l in [ N c.held; N c.twice; N c.repeats; N c.placeless ] :: pairs l
