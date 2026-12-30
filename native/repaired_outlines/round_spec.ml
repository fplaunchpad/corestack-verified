(* Rings as they are given out: the corners alone. The edges go from each corner to the next one, and from the last to the first. *)
open Bigint
open Edge_spec
let[@def] rec on_from (first : point) (l : point list) : arrow list =
  match l with [] -> [] | p :: rest -> (match rest with [] -> [ { from_ = p; to_ = first } ] | q :: _ -> { from_ = p; to_ = q } :: on_from first rest)
let[@def] round (l : point list) : arrow list = match l with [] -> [] | p :: _ -> on_from p l
let[@def] rec corners_of (l : arrow list) : point list = match l with [] -> [] | a :: rest -> a.from_ :: corners_of rest
