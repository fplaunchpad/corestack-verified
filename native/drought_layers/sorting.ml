(* The figures of all groups after sorting the members by group and value: the code for section 3. groups.ml proves that it gives [figures] of
   figure_spec.ml. *)
open Bigint
open Figure_spec

(* Members are sorted by group and then by value. A missing value is the lowest. *)

let[@def] before (p : member) (q : member) : bool =
  p.group < q.group || (p.group = q.group && (match p.first, q.first with Missing, _ -> true | Known _, Missing -> false | Known a, Known b -> a <= b))
let[@def] rec size (l : member list) : t = match l with [] -> 0Z | _ :: rest -> 1Z + size rest
let rec (size_up @ total) (l : member list) : {u : unit | 0Z <= size l} = size_def l; match l with [] -> () | _ :: rest -> size_up rest

let[@def] rec merged (a : member list) (b : member list) : member list =
  match a with
  | [] -> b
  | p :: later ->
    (match b with
     | [] -> a
     | q :: more -> ghost_ (size_def a; size_def b; size_up later; size_up more); if before p q then p :: merged later (q :: more) else q :: merged (p :: later) more)
[@@decreases size a + size b]
let[@def] rec by_two (l : member list list) : member list list = match l with [] -> [] | a :: later -> (match later with [] -> [ a ] | b :: rest -> merged a b :: by_two rest)
let[@def] rec all_merged (l : member list list) : member list = match l with [] -> [] | a :: later -> merged a (all_merged later)
let[@def] rec merged_in (rounds : t) (l : member list list) : member list = if 0Z < rounds then merged_in (rounds - 1Z) (by_two l) else all_merged l
[@@decreases if 0Z < rounds then rounds else 0Z]
let[@def] rec single (l : member list) : member list list = match l with [] -> [] | m :: rest -> [ m ] :: single rest
(* 24 rounds leave one list of up to 16,777,216 members. *)
let[@def] sorted (l : member list) : member list = merged_in 24Z (single l)

(* The members of the group [g] at the front, and those behind them. *)
type run = { front : member list; behind : member list }
let[@def] rec run_of (g : t) (l : member list) : run =
  match l with [] -> { front = []; behind = [] } | m :: rest -> if m.group = g then (let r = run_of g rest in { front = m :: r.front; behind = r.behind }) else { front = []; behind = l }

(* The value at which the weights, added to [sum], reach half of [all]. *)
let[@def] rec middle (all : t) (sum : t) (l : member list) : value =
  match l with
  | [] -> Missing
  | m :: rest -> (match m.first with Missing -> middle all sum rest | Known v -> let sum = sum + m.weight in if all <= 2Z * sum then Known v else middle all sum rest)
let[@def] figure_of_run (figure : figure) (turn : turn) (times : t) (g : t) (l : member list) : value =
  match figure with Median -> middle (total Weights g l) 0Z l | _ -> figure_of figure turn times g l
let[@def] rec each (figure : figure) (turn : turn) (times : t) (l : member list) (g : t) (last : t) : value list =
  if g <= last then (let r = run_of g l in figure_of_run figure turn times g r.front :: each figure turn times r.behind (g + 1Z) last) else []
[@@decreases if g <= last then last + 1Z - g else 0Z]
