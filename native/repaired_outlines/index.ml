(* native/watershed_texts asks this name for the answer to a line. *)
open Bigint
open Word_spec
open Land_spec
open Asked_form
open Question_spec

let (quick_outline @ total) (fill : In_shapes.Shape_spec.fill) (o : outline option) (l : t option list) : {r : t option list | r === outline_out fill o l} =
  ghost_ (outline_out_def fill o l);
  match o with
  | None -> Some 1Z :: Some 0Z :: l
  | Some o -> let e = Edge_code.quick_repaired fill (shape_of o) in Some (match e with [] -> 2Z | _ -> 0Z) :: Some (Edge_spec.length e) :: edges_out e l
let rec (quick_outlines @ total) (fill : In_shapes.Shape_spec.fill) (l : outline option list) : {r : t option list | r === outlines_out fill l} =
  ghost_ (outlines_out_def fill l); match l with [] -> [] | o :: r -> quick_outline fill o (quick_outlines fill r)
let (quick_reply @ total) (l : word list) : {r : t option list | r === reply l} =
  ghost_ (reply_def l);
  match Reading.question_in l with
  | Nothing -> Cell_spec.refuse 2Z
  | Question q -> ghost_ (answered_def q); let why = refusal q in if why <> 0Z then Cell_spec.refuse why else Some 0Z :: quick_outlines (fill_of q.fill) q.lands
