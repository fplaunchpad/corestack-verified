(* Section 7 of the rule: does the mix of landforms differ from that of the tehsil, and the two largest. Definition.

   A question is [7 on limit n m], n cells with the shares of the watershed and m cells with those of the tehsil. *)
open Bigint
open Word_spec
open Cell_spec

(* [on] is 0 for distance and 1 for divergence, and [limit] is in thousandths: D is compared with t^2 or with t, here in millionths. *)
let[@def] level (on : t) (limit : t) : t = if on = 0Z then limit * limit else 1_000Z * limit
(* The two are the same shares of their sums. *)
let[@def] rec same_mix (s : t) (q : t) (a : cell list) (b : cell list) : bool =
  match a, b with x :: a, y :: b -> num x * q = num y * s && same_mix s q a b | _ -> true
let[@def] five (a : cell list) (b : cell list) (limit : t) : t =
  match a, b with
  | [ a1; a2; a3; a4; a5 ], [ b1; b2; b3; b4; b5 ] ->
    Numbers_spec.verdict (num a1) (num a2) (num a3) (num a4) (num a5) (num b1) (num b2) (num b3) (num b4) (num b5) limit
  | _ -> 2Z
let[@def] rec joined (a : cell list) (b : cell list) : cell list = match a with [] -> b | c :: rest -> c :: joined rest b
(* Whether they differ, with reason 6 when the numbers do not tell. *)
let[@def] differ (level : t) (a : cell list) (b : cell list) : cell =
  let why = first_missing (joined a b) in let s = sum a in let q = sum b in
  if why <> 0Z then missing why else if s = 0Z || q = 0Z then missing 5Z
  else if level = 0Z then known (one_if (not (same_mix s q a b)))
  else let v = five a b level in if v = 2Z then missing 6Z else known v

(* The largest one but for number [skip], from number [i] on: its number and its share. Of equal ones the first. The number 0 stands for none. *)
type leader = { place : t; share : t }
let[@def] rec leads (skip : t) (i : t) (l : cell list) : leader =
  match l with
  | [] -> { place = 0Z; share = 0Z }
  | c :: rest -> let later = leads skip (i + 1Z) rest in if i <> skip && (later.place = 0Z || later.share <= num c) then { place = i; share = num c } else later
let[@def] rec alike (v : t) (l : cell list) : t = match l with [] -> 0Z | c :: rest -> one_if (num c = v) + alike v rest
let[@def] two_largest (l : cell list) (rest : t option list) : t option list =
  let first = leads 0Z 1Z l in let second = leads first.place 1Z l in let answer = sum l <> 0Z in
  put (figure l answer first.place) (put (figure l answer second.place) (put (figure l answer (alike first.share l)) rest))

let[@def] mix_reply (l : word list) : t option list =
  match l with
  | _ :: on :: limit :: Word (Some n) :: Word (Some k) :: rest ->
    if not (0Z <= n && 0Z <= k && words rest = 2Z * (n + k)) then refuse 2Z
    else if not (is_from_to 0Z on 1Z && is_from_to 0Z limit 1_000Z) then refuse 11Z
    else if n <> 5Z || k <> 5Z then refuse 12Z
    else
      let all = cells_of rest in
      if not (are_cells 0Z 1_000_000Z all) then refuse 13Z
      else let a = first_cells 5Z all in let b = cells_behind 5Z all in Some 0Z :: put (differ (level (number on) (number limit)) a b) (two_largest a (two_largest b []))
  | _ -> refuse 2Z
