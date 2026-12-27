(* From the numbers of the files to the figures of one watershed, with the ground areas worked out here. *)
open Stages
open Parts
open Shared_whole
open Grounded_spec
module S = Source_spec
module L = Grounded_laws

(* The areas of the rows of the smallest window that holds the outline, or why the input is refused. *)
type ready = Ready of L.case | Stop of refusal

let[@def] is_ready (i : input) (o : ready) =
  match o with
  | Ready k -> L.serves k && Outline_answer.smallest (scene i).grid (scene i).region k.w
  | Stop f -> refusal_right i f

let prepare (i : input) : {o : ready | is_ready i o && (match o with Ready k -> k.i === i | Stop _ -> true)} =
  let b = bare i in
  let stop (f : {f : refusal | refusal_right i f}) : {o : ready | is_ready i o
      && (match o with Ready _ -> false | Stop _ -> true)} =
    let o = Stop f in ghost_ (is_ready_def i o); o in
  match Source_kernel.fault b with
  | Some c -> let f = Not c in ghost_ (refusal_right_def i f); stop f
  | None ->
    let s = scene i in
    let g = s.grid in let o = s.region in
    let found = Outline_kernel.outline g o in
    ghost_ (Outline_answer.right_def g o found);
    match found with
    | Outline w ->
      let f = frame_of i.covers in
      ghost_ (Outline_answer.window_right_def g o w; S.good_def b; S.holds_def Numbers b; bare_def i;
        with_ground_def i { frame = f; first = 0; cm2 = no_area });
      (match Earth.areas f w.row w.height with
       | Areas cm2 ->
         let k : L.case = { i; first = w.row; cm2; w } in let o = Ready k in
         ghost_ (L.serves_def k; Source_laws.fits_def s w; is_ready_def i o); o
       | Lack l -> let f = No_area (w, l) in ghost_ (refusal_right_def i f); stop f)
    | _ -> let f = No_window found in ghost_ (refusal_right_def i f); stop f

(* Not total: memory can run out, and it stops when library code fills an array wrongly. *)
let run (i : input) : {a : answer | right i a} =
  match prepare i with
  | Stop f -> let a = Refused f in ghost_ (is_ready_def i (Stop f); right_def i a); a
  | Ready k ->
    ghost_ (is_ready_def i (Ready k));
    let a = Source_kernel.run (L.filled k) in
    ghost_ (L.carried k a; L.seen_def a);
    match L.seen a with
    | Some b -> b
    | None -> let never : {n : int | n < n} = 0 in Refused (No_area (k.w, Size never))
