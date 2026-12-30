(* Words for the laws of answer_laws.ml: where a value stands in an answer. [a] are the values behind the 0. *)
open Bigint
open Land_spec

(* {1 Section 2} *)

(* The number [i] is one of the first [k] values. *)
let[@def] rec among_first (k : t) (i : t) (a : t option list) : bool =
  if k <= 0Z then false else match a with [] -> false | v :: r -> (match v with None -> false | Some v -> v = i) || among_first (k - 1Z) i r
[@@decreases if k < 0Z then 0Z else k]
(* The answer of section 2 says that the watershed [i] remains. *)
let[@def] says_remains (i : t) (a : t option list) : bool = match a with [] -> false | k :: r -> (match k with None -> false | Some k -> among_first k i r)
let[@def] with_least (q : sheds) (least : t) : sheds = { source = q.source; least; lands = q.lands; stored = q.stored }

(* {1 Section 3} *)

(* The pair at the place [i], from 0 on: a state and a number. *)
let[@def] rec pair_at (i : t) (a : t option list) : (t option * t option) option =
  match a with [] -> None | s :: r -> (match r with [] -> None | n :: r -> if i <= 0Z then Some (s, n) else pair_at (i - 1Z) r)
(* The last [n] values. *)
let[@def] rec last (n : t) (a : t option list) : t option list = if many a <= n then a else match a with [] -> [] | _ :: r -> last n r
let[@def] rec position_at (i : t) (l : Area_spec.corner option list) : Area_spec.corner option option = match l with [] -> None | p :: r -> if i <= 0Z then Some p else position_at (i - 1Z) r
(* The pairs of the wells are the last values of the answer. *)
let[@def] of_wells (q : village) (a : t option list) : t option list = last (2Z * many q.wells) a
