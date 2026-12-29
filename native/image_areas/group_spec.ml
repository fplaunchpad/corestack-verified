(* Section 2 of the rule for pixels in a list: which are members of a group, their sums, the reason and the mean. Definition. A missing class or value is
   [None], so no number stands for it. *)
open Pixel_spec

type pixel = { weight : Bigint.t; kind : int option; value : Bigint.t option }
type group = All | Listed of int list

(* {1 Values and members} *)

(* Step 1: a value outside the limits is missing, like M itself. *)
let[@def] kept (lo : int) (v : int) (hi : int) : Bigint.t option = if v = missing || v < lo || hi < v then None else Some (Bigint.of_int v)
let[@def] rec among (c : int) (l : int list) : bool = match l with [] -> false | d :: later -> c = d || among c later
(* Step 3. A pixel without a class is only in [All]. *)
let[@def] is_member (g : group) (p : pixel) : bool = match g with All -> true | Listed l -> (match p.kind with None -> false | Some c -> among c l)
let[@def] rec members (g : group) (l : pixel list) : pixel list = match l with [] -> [] | p :: later -> if is_member g p then p :: members g later else members g later
(* Step 4. *)
let[@def] rec knowns (l : pixel list) : pixel list = match l with [] -> [] | p :: later -> (match p.value with None -> knowns later | Some _ -> p :: knowns later)
let[@def] rec without_class (l : pixel list) : pixel list = match l with [] -> [] | p :: later -> (match p.kind with None -> p :: without_class later | Some _ -> without_class later)

(* {1 Sums} *)

let[@def] rec size (l : pixel list) : Bigint.t = match l with [] -> 0Z | _ :: later -> Bigint.add 1Z (size later)
let[@def] rec weights (l : pixel list) : Bigint.t = match l with [] -> 0Z | p :: later -> Bigint.add p.weight (weights later)
(* Weight times value, over the pixels with a value. *)
let[@def] product (p : pixel) : Bigint.t = match p.value with None -> 0Z | Some v -> Bigint.mul p.weight v
let[@def] rec products (l : pixel list) : Bigint.t = match l with [] -> 0Z | p :: later -> Bigint.add (product p) (products later)

(* What is known of a group: m and S over its members, k, K and Q over those with a value. *)
type tally = { m : Bigint.t; s : Bigint.t; k : Bigint.t; ks : Bigint.t; q : Bigint.t }
let[@def] tally_of (g : group) (l : pixel list) : tally =
  let own = members g l in let seen = knowns own in { m = size own; s = weights own; k = size seen; ks = weights seen; q = products seen }

(* {1 The figures} *)

let[@def] millionths (a : Bigint.t) (b : Bigint.t) : Bigint.t = nearest (Bigint.mul 1_000_000Z a) b
(* Step 5: the first that holds. [n] is the number of all pixels. *)
let[@def] reason (least : Bigint.t) (n : Bigint.t) (t : tally) : int =
  if Bigint.equal n 0Z then 1
  else if Bigint.equal t.m 0Z then 2
  else if Bigint.equal t.k 0Z then 3
  else if Bigint.( < ) (Bigint.mul t.ks 1_000_000Z) (Bigint.mul least t.s) then 4
  else 0
(* Step 6. *)
let[@def] average (least : Bigint.t) (a : Bigint.t) (b : Bigint.t) (n : Bigint.t) (t : tally) : field =
  if reason least n t = 0 then Number (nearest (Bigint.mul t.q a) (Bigint.mul t.ks b)) else Nothing

(* The answer for the area, for a group, and for a group and an image, and then [rest]. *)
let[@def] area_fields (l : pixel list) (rest : field list) : field list = Number (size l) :: Number (weights l) :: Number (weights (without_class l)) :: rest
let[@def] group_fields (n : Bigint.t) (whole : Bigint.t) (t : tally) (rest : field list) : field list =
  Number t.m :: Number t.s :: (if Bigint.equal n 0Z then Nothing else Number (millionths t.s whole)) :: rest
let[@def] image_fields (least : Bigint.t) (a : Bigint.t) (b : Bigint.t) (n : Bigint.t) (t : tally) (rest : field list) : field list =
  average least a b n t :: Number (Bigint.of_int (reason least n t)) :: Number t.k :: Number t.ks :: (if Bigint.equal t.m 0Z then Nothing else Number (millionths t.ks t.s)) :: rest
