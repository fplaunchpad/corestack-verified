(* The way of the answers of a pixel through a tree. The laws speak of it, and the second statement does not. *)
open Bigint
open Asked_spec
open Plain_forest

(* The node to which a split sends the pixel. *)
let[@def] sent_to (q : question) (p : pixel) (s : split) : t = if is_above q p s.feature s.limit then s.beyond else s.at_most
(* The way of the pixel from node [k] comes to node [i]. *)
let[@def] rec leads (q : question) (p : pixel) (l : node list) (k : t) (i : t) : bool =
  k = i || (k < i && (match node_at l k with Some (Split s) -> k < sent_to q p s && leads q p l (sent_to q p s) i | Some (Leaf _) | None -> false))
[@@decreases if k < i then i - k else 0Z]
let[@def] is_leaf (v : node option) : bool = match v with Some (Leaf _) -> true | Some (Split _) | None -> false
