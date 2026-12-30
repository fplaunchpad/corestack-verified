(* Section 2 where the areas are whole. *)
open Bigint
open Areas_spec

(* {1 Whole areas}  Where each drawn area is a whole number the reasons and areas are those that native/shapes proves for its section 3. *)

let[@def] rec all_whole (l : Area_spec.fraction option list) (s : t option list) : In_shapes.Map_spec.shape list = 
  match l, s with d :: l, v :: s -> { In_shapes.Map_spec.drawn = (match d with None -> None | Some f -> Some f.Area_spec.n); stored = v } :: all_whole l s | _ -> []
let[@def] rec are_whole (l : Area_spec.fraction option list) : bool = match l with [] -> true | d :: r -> (match d with None -> true | Some f -> f.Area_spec.d = 1Z && 0Z <= f.Area_spec.n) && are_whole r
let[@def] source_of (s : t) : In_shapes.Map_spec.source = if s = 0Z then In_shapes.Map_spec.Column else if s = 1Z then In_shapes.Map_spec.Each else In_shapes.Map_spec.Drawn
let[@def] rec shapes_out (l : In_shapes.Map_spec.verdict list) : t option list = match l with [] -> [] | v :: r -> Some v.In_shapes.Map_spec.reason :: v.In_shapes.Map_spec.area :: shapes_out r
let rec (same_column @ total) (l : {l : Area_spec.fraction option list | are_whole l}) (s : t option list) : {u : unit | has_column l s === In_shapes.Map_spec.some_stored (all_whole l s)} =
  are_whole_def l; has_column_def l s; all_whole_def l s; In_shapes.Map_spec.some_stored_def (all_whole l s); match l, s with _ :: l, _ :: s -> same_column l s | _ -> ()
let rec (same_step @ total) (source : {s : t | 0Z <= s && s <= 2Z}) (column : bool) (limit : t) (l : {l : Area_spec.fraction option list | are_whole l}) (s : t option list) :
    {u : unit | verdicts_out (judged_all source column limit l s) === shapes_out (In_shapes.Map_spec.judged_all (source_of source) column limit (all_whole l s))} =
  are_whole_def l; let v = judged_all source column limit l s in judged_all_def source column limit l s; verdicts_out_def v; all_whole_def l s; let w = In_shapes.Map_spec.judged_all (source_of source) column limit (all_whole l s) in
  In_shapes.Map_spec.judged_all_def (source_of source) column limit (all_whole l s); shapes_out_def w; source_of_def source;
  match l, s with
  | d :: l, x :: s ->
    same_step source column limit l s; judged_def source column limit d x; whole_def x; let o = (match d with None -> None | Some f -> Some f.Area_spec.n) in In_shapes.Map_spec.judged_def (source_of source) column limit { In_shapes.Map_spec.drawn = o; stored = x };
    let u = judged source column limit d x in shown_def u.size_; (match u.size_ with None -> () | Some g -> nearest_def g; let _ : {u : unit | (2Z * g.Area_spec.n + 1Z) / 2Z = g.Area_spec.n} = () in ())
  | _ -> ()
