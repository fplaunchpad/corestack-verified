(* The code for the refusals. Whether a class stands twice in a group is seen with a tree. *)
open Form_spec
open Refusal_spec

let[@def] rec none_of (l : int list) (s : int list) : bool = match l with [] -> true | v :: later -> not (member v s) && none_of later s
let rec (one_more @ total) (l : int list) (v : int) (s : int list) : {u : unit | none_of l (v :: s) = (not (member v l) && none_of l s)} =
  none_of_def l (v :: s); none_of_def l s; member_def v l; match l with [] -> () | w :: later -> member_def w (v :: s); one_more later v s
let rec (none_of_none @ total) (l : int list) : {u : unit | none_of l []} = none_of_def l []; match l with [] -> () | v :: later -> member_def v []; none_of_none later
let rec (apart_of @ total) (s : {s : Seen_code.seen | Seen_code.is_seen s}) (l : int list) : {r : bool | r = (distinct l && none_of l s.Seen_code.list)} =
  ghost_ (distinct_def l; none_of_def l s.Seen_code.list);
  match l with [] -> true | v :: later -> if Seen_code.has s v then false else begin ghost_ (one_more later v s.Seen_code.list); apart_of (Seen_code.with_ s v) later end
let (distinct_of @ total) (l : int list) : {r : bool | r = distinct l} = ghost_ (none_of_none l); apart_of (Seen_code.none ()) l
let rec (rows_of @ total) (l : row list) : {r : bool | r = distinct_rows l} =
  ghost_ (distinct_rows_def l); match l with [] -> true | h :: later -> (match h with None -> true | Some t -> distinct_of t) && rows_of later
let rec (lines_of @ total) (l : line list) : {r : bool | r = distinct_lines l} = ghost_ (distinct_lines_def l); match l with [] -> true | h :: later -> rows_of h.rows && lines_of later
let (sizes_of @ total) (q : question) : {r : bool | r = sizes_right q} =
  ghost_ (sizes_right_def q);
  within q.one 10_000_000 && within q.two 10_000_000 && 0 <= left_lines q.two (left_lines q.one 100_000_000)
  && (if q.section = 9 then within q.two 1_000 && has_size q.one q.c && lines_of q.two else short_rows q.asked && short_lines q.one && short_lines q.two)
let (reason_of @ total) (q : question) : {r : int | r = reason q} =
  ghost_ (reason_def q); if not (arguments_right q) then 10 else if not (sizes_of q) then 11 else if not (ranges_right q) then 12 else 0
