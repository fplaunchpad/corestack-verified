(* The distance of a group of services, section 9 of the rule. Definition. *)
open Form_spec
open Shape_spec

(* The distance of class [k], counted from 1, when it is known. *)
let[@def] rec known (l : line list) (k : int) : int option = match l with [] -> None | h :: later -> if k = 1 then h.number else known later (k - 1)
type service = { metres : int; of_class : int }
(* The first of the farthest, or with [near] the first of the nearest. *)
let[@def] rec chosen (near : bool) (l : line list) (group : int list) : service option =
  match group with
  | [] -> None
  | k :: later ->
    (match known l k with
     | None -> chosen near l later
     | Some d ->
       (match chosen near l later with
        | None -> Some { metres = d; of_class = k }
        | Some s -> if (if near then s.metres < d else d < s.metres) then Some s else Some { metres = d; of_class = k }))
let[@def] rec known_count (l : line list) (group : int list) : Bigint.t =
  match group with [] -> 0Z | k :: later -> Bigint.add (match known l k with None -> 0Z | Some _ -> 1Z) (known_count l later)
let[@def] rec length (group : int list) : Bigint.t = match group with [] -> 0Z | _ :: later -> Bigint.add 1Z (length later)
let[@def] group (near : bool) (skip : bool) (l : line list) (r : row) : cell list =
  match r with
  | None -> []
  | Some g ->
    let n = length g in let k = known_count l g in
    match chosen near l g with
    | Some s when skip || Bigint.equal k n -> [ N (big s.metres); N (big s.of_class); N k; N n ]
    | _ -> [ M; N 0Z; N k; N n ]
let[@def] rec groups (near : bool) (skip : bool) (l : line list) (m : line list) : cell list list =
  match m with [] -> [] | h :: later -> (match h.rows with [] -> [] | r :: _ -> group near skip l r) :: groups near skip l later
let[@def] answer (q : question) : cell list list = groups (q.a = 1) (q.b = 1) q.one q.two
