(* Section 3, share of crops in a cell, and section 7, soil values on wanted land. Definition. A pixel is its class, from 1 to 13, or missing. *)
open Bigint
open Basic_spec

(* {1 Section 3} *)

let[@def] rec known_count (l : t option list) : t = match l with [] -> 0Z | v :: rest -> (match v with None -> 0Z | Some _ -> 1Z) + known_count rest
let[@def] rec count_in (wanted : t list) (l : t option list) : t =
  match l with [] -> 0Z | v :: rest -> (match v with None -> 0Z | Some c -> one_if (is_in c wanted)) + count_in wanted rest
(* a of b in millionths. *)
let[@def] share_of (a : t) (b : t) : t option = if b = 0Z then None else Some (nearest (1_000_000Z * a) b)
let[@def] is_kept (over : t) (a : t) (b : t) : bool = 0Z < b && over * b < 1_000Z * a
(* For each cell: its pixels, those with a class, the share, and 1 when it is kept. *)
let[@def] rec crops_answer (over : t) (crops : t list) (cells : t option list list) : t list =
  match cells with
  | [] -> []
  | l :: rest -> let a = count_in crops l in let b = known_count l in long_ l :: b :: maybe_written (share_of a b) (one_if (is_kept over a b) :: crops_answer over crops rest)

(* {1 Section 7} *)

(* 1 wanted land with a value, 2 wanted land without one, 3 other land with a value, 4 no class and a value, 5 neither a wanted class nor a value. *)
let[@def] soil_case (land_ : t list) (v : t option) (c : t option) : t =
  match c with
  | None -> (match v with None -> 5Z | Some _ -> 4Z)
  | Some c -> if is_in c land_ then (match v with None -> 2Z | Some _ -> 1Z) else (match v with None -> 5Z | Some _ -> 3Z)
let[@def] rec soil_values (land_ : t list) (l : t option list) (m : t option list) (more : t list) : t list =
  match l, m with v :: l, c :: m -> maybe_written (if soil_case land_ v c = 1Z then v else None) (soil_values land_ l m more) | _ -> more
let[@def] rec soil_count (land_ : t list) (k : t) (l : t option list) (m : t option list) : t =
  match l, m with v :: l, c :: m -> one_if (soil_case land_ v c = k) + soil_count land_ k l m | _ -> 0Z
let[@def] soil_answer (land_ : t list) (l : t option list) (m : t option list) : t list =
  soil_values land_ l m [ soil_count land_ 1Z l m; soil_count land_ 2Z l m; soil_count land_ 3Z l m; soil_count land_ 4Z l m; soil_count land_ 5Z l m ]
