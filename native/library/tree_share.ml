(* The share of the pixels of a map that have trees, class 6, in hundredths of a percent and
   rounded down, or -1 for a map without pixels. *)

let[@def] is_tree_share (map : int iarray) (q : int) =
  Shares.is_share Rounding.Down Shares.Per_ten_thousand (Mode.votes map 6 (Iarray.length map)) (Iarray.length map) (-1) q

let (tree_share @ total) (map : {m : int iarray | Iarray.length m <= 1_000_000}) : {q : int | is_tree_share map q} =
  ghost_ (Mode.votes_range map 6 (Iarray.length map));
  let q = Shares.share_of Rounding.Down Shares.Per_ten_thousand (Mode.votes_of map 6) (Iarray.length map) (-1) in
  ghost_ (is_tree_share_def map q);
  q
