(* The second statement of sections 3 and 7. *)
open Bigint
open Plain

(* {1 Section 3}  By classes: how many pixels have the class [k], and the sum of this for the classes from 1 to [k]. *)

let[@def] rec times_seen (k : t) (l : t option list) : t = match l with [] -> 0Z | v :: rest -> times_seen k rest + (match v with None -> 0Z | Some c -> yes (c = k))
let[@def] rec seen_up_to (k : t) (l : t option list) : t = if k <= 0Z then 0Z else seen_up_to (k - 1Z) l + times_seen k l
[@@decreases if k <= 0Z then 0Z else k]
let[@def] rec crops_up_to (k : t) (crops : t list) (l : t option list) : t = if k <= 0Z then 0Z else crops_up_to (k - 1Z) crops l + (if one_of k crops then times_seen k l else 0Z)
[@@decreases if k <= 0Z then 0Z else k]
let[@def] cell_said (over : t) (crops : t list) (l : t option list) : t list =
  let a = crops_up_to 13Z crops l in let b = seen_up_to 13Z l in
  amount l :: b :: follow (maybe_said (if b = 0Z then None else Some (rounded (a * 1_000_000Z) b))) [ yes (b <> 0Z && 0Z < 1_000Z * a - over * b) ]
let[@def] rec crops_said (over : t) (crops : t list) (cells : t option list list) : t list = match cells with [] -> [] | l :: rest -> follow (cell_said over crops l) (crops_said over crops rest)
let[@def] crops_reasons (over : t) (crops : t list) (cells : t option list list) : reason list =
  [ { given_out = [ 30Z ]; holds_ = 10_000_000Z < amount cells || 1_000_000_000Z < amount_all cells }; { given_out = [ 31Z ]; holds_ = out 0Z over 1_000Z };
    { given_out = [ 32Z ]; holds_ = some_out 1Z 13Z crops }; { given_out = [ 33Z ]; holds_ = one_row_out 1Z 13Z cells } ]

(* {1 Section 7}  A value stays where the class is one of [wanted]. Two of the five numbers are counted, and the others are what is left. *)

let[@def] is_wanted_land (wanted : t list) (c : t option) : bool = match c with None -> false | Some c -> one_of c wanted
let[@def] value_said (wanted : t list) (v : t option) (c : t option) : t option = if is_wanted_land wanted c then v else None
let[@def] rec soil_said_values (wanted : t list) (l : t option list) (m : t option list) : t option list = match l, m with v :: l, c :: m -> value_said wanted v c :: soil_said_values wanted l m | _ -> []
let[@def] rec known_ones (l : t option list) : t = match l with [] -> 0Z | v :: rest -> known_ones rest + (match v with None -> 0Z | Some _ -> 1Z)
let[@def] rec wanted_pixels (wanted : t list) (m : t option list) : t = match m with [] -> 0Z | c :: rest -> wanted_pixels wanted rest + yes (is_wanted_land wanted c)
let[@def] rec values_without_class (l : t option list) (m : t option list) : t =
  match l, m with v :: l, c :: m -> values_without_class l m + (match v, c with Some _, None -> 1Z | _ -> 0Z) | _ -> 0Z
let[@def] soil_said (wanted : t list) (l : t option list) (m : t option list) : t list =
  let kept = soil_said_values wanted l m in
  let first = known_ones kept in let second = wanted_pixels wanted m - first in let fourth = values_without_class l m in let third = known_ones l - first - fourth in
  follow (maybes_said kept) [ first; second; third; fourth; amount l - (first + second + third + fourth) ]
let[@def] soil_reasons (wanted : t list) (l : t option list) (m : t option list) : reason list =
  [ { given_out = [ 70Z ]; holds_ = 1_000_000_000Z < amount l || 1_000_000_000Z < amount m }; { given_out = [ 71Z ]; holds_ = amount l <> amount m };
    { given_out = [ 72Z ]; holds_ = some_out 1Z 13Z wanted }; { given_out = [ 73Z ]; holds_ = one_out 1Z 13Z m };
    { given_out = [ 74Z ]; holds_ = one_out (-1_000_000_000_000Z) 1_000_000_000_000Z l } ]
