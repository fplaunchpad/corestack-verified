(* Every node of a tree but node 0 is named once. The definition halves the list of the names, and the second statement counts them for each node. *)
open Bigint
open Asked_spec
open Range_spec
open Plain_range

let rec (not_below_0 @ total) (k : t) (l : t list) : {u : unit | 0Z <= times_there k l} = times_there_def k l; match l with [] -> () | _ :: r -> not_below_0 k r
let rec (children_count @ total) (k : t) (l : node list) (front : t list) : {u : unit | times_there k (children_of l front) = times_named k l + times_there k front} =
  children_of_def l front; times_named_def k l;
  match l with
  | [] -> ()
  | Leaf _ :: r -> children_count k r front
  | Split s :: r -> times_there_def k (s.at_most :: s.beyond :: front); times_there_def k (s.beyond :: front); children_count k r (s.at_most :: s.beyond :: front)

(* All numbers of the list are from [low] on and in front of [high]. *)
let[@def] rec between (low : t) (high : t) (l : t list) : bool = match l with [] -> true | v :: r -> low <= v && v < high && between low high r
let rec (children_between @ total) (n : t) (i : {i : t | 0Z <= i}) (l : {l : node list | nodes_in n i l}) (front : {f : t list | between 1Z n f}) : {u : unit | between 1Z n (children_of l front)} =
  children_of_def l front; nodes_in_def n i l;
  match l with
  | [] -> ()
  | v :: r -> node_in_def n i v; (match v with Leaf _ -> children_between n (i + 1Z) r front | Split s -> between_def 1Z n (s.at_most :: s.beyond :: front); between_def 1Z n (s.beyond :: front); children_between n (i + 1Z) r (s.at_most :: s.beyond :: front))

let rec (cut_count @ total) (k : t) (m : t) (l : t list) (h : halves) :
    {u : unit | let c = cut_at m l h in times_there k c.under = times_there k h.under + (if k < m then times_there k l else 0Z) && times_there k c.over = times_there k h.over + (if k < m then 0Z else times_there k l)} =
  cut_at_def m l h; times_there_def k l;
  match l with
  | [] -> ()
  | v :: r -> times_there_def k (v :: h.under); times_there_def k (v :: h.over); cut_count k m r (if v < m then { under = v :: h.under; over = h.over } else { under = h.under; over = v :: h.over })
let rec (cut_between @ total) (low : t) (m : t) (high : t) (l : {l : t list | between low high l}) (h : {h : halves | between low m h.under && between m high h.over}) : {u : unit | let c = cut_at m l h in between low m c.under && between m high c.over} =
  cut_at_def m l h; between_def low high l;
  match l with
  | [] -> ()
  | v :: r -> between_def low m (v :: h.under); between_def m high (v :: h.over); cut_between low m high r (if v < m then { under = v :: h.under; over = h.over } else { under = h.under; over = v :: h.over })

(* A list with each number once has it once. *)
let rec (once_counts @ total) (k : t) (low : t) (size : t) (l : {l : t list | each_once low size l}) : {u : unit | times_there k l = (if low <= k && k < low + size then 1Z else 0Z)} =
  each_once_def low size l; times_there_def k l; times_there_def k [];
  if size <= 0Z || size = 1Z then () else begin
    let half = size / 2Z in let e = { under = []; over = [] } in let h = cut_at (low + half) l e in cut_count k (low + half) l e; once_counts k low half h.under; once_counts k (low + half) (size - half) h.over end
[@@decreases if size <= 0Z then 0Z else size]

(* Each of the [size] numbers from [low] on is there once, said by counting. *)
let[@def] rec counted_once (low : t) (size : t) (l : t list) : bool = size <= 0Z || (times_there (low + size - 1Z) l = 1Z && counted_once low (size - 1Z) l)
[@@decreases if size <= 0Z then 0Z else size]
let rec (fewer_once @ total) (low : t) (size : t) (less : {s : t | s <= size}) (l : {l : t list | counted_once low size l}) : {u : unit | counted_once low less l} =
  counted_once_def low size l; if less = size then () else (counted_once_def low less l; if size <= 0Z then () else fewer_once low (size - 1Z) less l)
[@@decreases if size <= 0Z then 0Z else size]
let rec (under_once @ total) (low : t) (m : t) (size : {s : t | low + s <= m}) (l : {l : t list | counted_once low size l}) (h : {h : halves | h === cut_at m l { under = []; over = [] }}) : {u : unit | counted_once low size h.under} =
  counted_once_def low size l; counted_once_def low size h.under; let k = low + size - 1Z in cut_count k m l { under = []; over = [] }; times_there_def k []; if size <= 0Z then () else under_once low m (size - 1Z) l h
[@@decreases if size <= 0Z then 0Z else size]
let rec (over_once @ total) (low : t) (half : {h : t | 0Z <= h}) (size : t) (l : {l : t list | counted_once low (half + size) l}) (h : {h : halves | h === cut_at (low + half) l { under = []; over = [] }}) : {u : unit | counted_once (low + half) size h.over} =
  counted_once_def low (half + size) l; counted_once_def (low + half) size h.over; let k = low + half + size - 1Z in cut_count k (low + half) l { under = []; over = [] }; times_there_def k []; if size <= 0Z then () else over_once low half (size - 1Z) l h
[@@decreases if size <= 0Z then 0Z else size]
let rec (counts_once @ total) (low : t) (size : t) (l : {l : t list | between low (low + size) l && counted_once low size l}) : {u : unit | each_once low size l} =
  each_once_def low size l; between_def low (low + size) l; counted_once_def low size l;
  if size <= 0Z then ()
  else if size = 1Z then (times_there_def low l; match l with [] -> () | v :: r -> between_def low (low + size) r; times_there_def low r; (match r with [] -> () | _ :: rest -> not_below_0 low rest))
  else begin
    let half = size / 2Z in let e = { under = []; over = [] } in let h = cut_at (low + half) l e in between_def low (low + half) []; between_def (low + half) (low + size) []; cut_between low (low + half) (low + size) l e;
    fewer_once low size half l; under_once low (low + half) half l h; over_once low half (size - half) l h; counts_once low half h.under; counts_once (low + half) (size - half) h.over end
[@@decreases if size <= 0Z then 0Z else size]

let rec (named_counts @ total) (n : t) (l : node list) : {u : unit | counted_once 1Z n (children_of l []) === not (some_misnamed n l)} =
  let c = children_of l [] in counted_once_def 1Z n c; some_misnamed_def n l; children_count n l []; times_there_def n []; if n <= 0Z then () else named_counts (n - 1Z) l
[@@decreases if n <= 0Z then 0Z else n]
let rec (once_counted @ total) (n : t) (size : {s : t | s <= n}) (l : {l : t list | each_once 1Z n l}) : {u : unit | counted_once 1Z size l} =
  counted_once_def 1Z size l; once_counts size 1Z n l; if size <= 0Z then () else once_counted n (size - 1Z) l
[@@decreases if size <= 0Z then 0Z else size]
let (named_is @ total) (n : t) (l : {l : node list | nodes_in n 0Z l}) : {u : unit | each_once 1Z (n - 1Z) (children_of l []) === not (some_misnamed (n - 1Z) l)} =
  let c = children_of l [] in named_counts (n - 1Z) l; between_def 1Z n []; children_between n 0Z l []; if each_once 1Z (n - 1Z) c then once_counted (n - 1Z) (n - 1Z) c else if counted_once 1Z (n - 1Z) c then counts_once 1Z (n - 1Z) c else ()
