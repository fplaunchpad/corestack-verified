(* The code for an outline. It gives what outline_spec.ml says. *)
open Bigint
open Outline_spec

let (outline @ total) (u : t) (l : part list) (w : wanted) : {r : answer | right u l w r} =
  match wrong u l with
  | Some why -> ghost_ (right_def u l w (Refused why)); Refused why
  | None ->
    let sums = of_outline l in
    let centre = centre_of u sums in
    let scales = Zone.scales centre.cy in
    let s = { centre; scales; shape_area = area_of u sums scales } in
    ghost_ (shape_right_def u l s);
    match w with
    | Watershed -> ghost_ (right_def u l w (Centre s)); Centre s
    | Body (prefer, stored, round) ->
      let a = used_area prefer stored s.shape_area in
      if area_in a then begin let z = Zone.zone round a in ghost_ (right_def u l w (Zone (s, a, z))); Zone (s, a, z) end
      else begin ghost_ (right_def u l w (Area_out_of_range s)); Area_out_of_range s end
