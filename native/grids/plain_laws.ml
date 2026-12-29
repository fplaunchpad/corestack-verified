(* The words of plain.ml say the same as those of basic_spec.ml. *)
open Bigint
open Basic_spec
open Plain

let rec (amount_is @ total) (l : ('a : immutable_data) list) : {u : unit | amount l = long_ l && 0Z <= long_ l} = amount_def l; long__def l; match l with [] -> () | _ :: rest -> amount_is rest
let rec (follow_is @ total) (a : t list) (b : t list) : {u : unit | follow a b === join a b} = follow_def a b; join_def a b; match a with [] -> () | _ :: rest -> follow_is rest b
let rec (follow_join @ total) (a : t list) (b : t list) (c : t list) : {u : unit | follow (follow a b) c === follow a (follow b c)} =
  follow_def a b; follow_def a (follow b c); follow_def (follow a b) c; match a with [] -> () | _ :: rest -> follow_join rest b c
let (counted_is @ total) (l : t list) (more : t list) : {u : unit | follow (counted l) more === list_written l more} = counted_def l; list_written_def l more; amount_is l; follow_def (counted l) more; follow_is l more
let (maybe_is @ total) (v : t option) (more : t list) : {u : unit | follow (maybe_said v) more === maybe_written v more} =
  maybe_said_def v; maybe_written_def v more; let l = maybe_said v in follow_def l more; follow_def [] more; match v with None -> () | Some v -> follow_def [ v ] more
let rec (maybes_is @ total) (l : t option list) (more : t list) : {u : unit | follow (maybes_said l) more === maybes_written l more} =
  maybes_said_def l; maybes_written_def l more; follow_def [] more; match l with [] -> () | v :: rest -> maybes_is rest more; follow_join (maybe_said v) (maybes_said rest) more; maybe_is v (maybes_written rest more)
let (yes_is @ total) (b : bool) : {u : unit | yes b = one_if b} = yes_def b; one_if_def b
let (floor_is @ total) (a : t) (b : {b : t | 0Z < b}) (q : {q : t | q * b <= a && a < q * b + b}) : {u : unit | a / b = q} =
  let r = ghost_ (a - q * b) in let k = a / b - q in let _ : {u : unit | a = b * (a / b) + a mod b && 0Z <= a mod b && a mod b < b} = () in
  let _ : {u : unit | b * k = r - a mod b} = let _ : {u : unit | b * (a / b - q) = b * (a / b) - q * b} = () in () in
  if 1Z <= k then (let _ : {u : unit | b <= b * k} = () in ()) else if k <= -1Z then (let _ : {u : unit | b * k <= 0Z - b} = () in ()) else ()
let (rounded_is @ total) (a : t) (b : {b : t | 0Z < b}) : {u : unit | rounded a b = nearest a b} =
  rounded_def a b; nearest_def a b; let q = a / b in let r = a - q * b in let _ : {u : unit | a = b * (a / b) + a mod b && 0Z <= a mod b && a mod b < b} = () in
  let v = if b <= 2Z * r then q + 1Z else q in let _ : {u : unit | v * (2Z * b) = 2Z * (q * b) + (if b <= 2Z * r then 2Z * b else 0Z)} = () in floor_is (2Z * a + b) (2Z * b) v
let rec (one_of_is @ total) (v : t) (l : t list) : {u : unit | one_of v l === is_in v l} = one_of_def v l; is_in_def v l; match l with [] -> () | _ :: rest -> one_of_is v rest

let (out_is @ total) (low : t) (v : t) (high : t) : {u : unit | out low v high === not (from_to low v high)} = out_def low v high; from_to_def low v high
let rec (some_out_is @ total) (low : t) (high : t) (l : t list) : {u : unit | some_out low high l === not (all_from_to low high l)} =
  some_out_def low high l; all_from_to_def low high l; match l with [] -> () | v :: rest -> out_is low v high; some_out_is low high rest
let (maybe_out_is @ total) (low : t) (v : t option) (high : t) : {u : unit | maybe_out low v high === not (maybe_from_to low v high)} =
  maybe_out_def low v high; maybe_from_to_def low v high; match v with None -> () | Some v -> out_is low v high
let rec (one_out_is @ total) (low : t) (high : t) (l : t option list) : {u : unit | one_out low high l === not (known_from_to low high l)} =
  one_out_def low high l; known_from_to_def low high l; match l with [] -> () | v :: rest -> maybe_out_is low v high; one_out_is low high rest
let rec (one_row_out_is @ total) (low : t) (high : t) (l : t option list list) : {u : unit | one_row_out low high l === not (rows_from_to low high l)} =
  one_row_out_def low high l; rows_from_to_def low high l; match l with [] -> () | r :: rest -> one_out_is low high r; one_row_out_is low high rest
let rec (amount_all_is @ total) (l : t option list list) : {u : unit | amount_all l = all_long l} = amount_all_def l; all_long_def l; match l with [] -> () | r :: rest -> amount_is r; amount_all_is rest

(* The first reason of two or more. *)
let (reasons_end @ total) (u : unit) : {u : unit | first_reason [] === []} = first_reason_def []
let (reason_next @ total) (g : t list) (h : bool) (l : reason list) : {u : unit | first_reason ({ given_out = g; holds_ = h } :: l) === (if h then g else first_reason l)} = first_reason_def ({ given_out = g; holds_ = h } :: l)
