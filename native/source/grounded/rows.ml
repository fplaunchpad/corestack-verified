(* Two smallest windows of one outline have the same rows. So a row that has no area for one of them has none for the other.
   Used in the proofs only. *)
open Parts

let[@def] bounded (w : Outline_answer.window) =
  0 <= w.height && w.height <= 40_000 && -1_000_000_000_000 < w.row && w.row < 1_000_000_000_000

(* When both frame the corners and [b] begins or ends inside [a], then [a] can lose a row there. *)
let rec (narrower @ total) (g : Outline_spec.grid) (a : Outline_answer.window) (b : Outline_answer.window)
    (ps : {ps : Outline_spec.point list | Outline_answer.all_framed g a.row a.col a.height a.width ps
      && Outline_answer.all_framed g b.row b.col b.height b.width ps && bounded a && bounded b}) :
    {u : unit | (b.row <= a.row || Outline_answer.all_framed g (a.row + 1) a.col (a.height - 1) a.width ps)
      && (a.row + a.height <= b.row + b.height || Outline_answer.all_framed g a.row a.col (a.height - 1) a.width ps)} =
  let open Outline_answer in
  bounded_def a; bounded_def b;
  all_framed_def g a.row a.col a.height a.width ps; all_framed_def g b.row b.col b.height b.width ps;
  all_framed_def g (a.row + 1) a.col (a.height - 1) a.width ps; all_framed_def g a.row a.col (a.height - 1) a.width ps;
  match ps with
  | [] -> ()
  | p :: rest ->
    narrower g a b rest; framed_def g a.row a.col a.height a.width p; framed_def g b.row b.col b.height b.width p;
    framed_def g (a.row + 1) a.col (a.height - 1) a.width p; framed_def g a.row a.col (a.height - 1) a.width p;
    if a.row < b.row then Outline_window.rows_go_south g a.row (b.row - 1) else ();
    if b.row + b.height < a.row + a.height then Outline_window.rows_go_south g (b.row + b.height) (a.row + (a.height - 1)) else ()

let[@def] tight (g : Outline_spec.grid) (o : Outline_spec.region) (w : Outline_answer.window) =
  bounded w && Outline_answer.all_framed g w.row w.col w.height w.width (Outline_answer.corners o)
    && Outline_answer.smallest g o w
let (same_rows @ total) (g : Outline_spec.grid) (o : Outline_spec.region) (a : {w : Outline_answer.window | tight g o w})
    (b : {w : Outline_answer.window | tight g o w}) : {u : unit | a.height = b.height && (a.height = 0 || a.row = b.row)} =
  let open Outline_answer in
  tight_def g o a; tight_def g o b; smallest_def g o a; smallest_def g o b; bounded_def a; bounded_def b;
  match corners o with
  | [] -> ()
  | _ :: _ -> narrower g a b (corners o); narrower g b a (corners o)

let (is_tight @ total) (g : Outline_spec.grid) (o : Outline_spec.region)
    (w : {w : Outline_answer.window | Outline_answer.window_right g o w
      && Outline_answer.smallest g o w}) : {u : unit | tight g o w} =
  tight_def g o w; bounded_def w; Outline_answer.window_right_def g o w
