(* Words for the laws of kept_laws.ml: that what native/places gets is the question itself, thing by thing, with the same numbers. *)
open Bigint
open Land_spec
open In_places
open Handed

let[@def] same_corner (c : Area_spec.corner) (d : Form_spec.corner) : bool = of_int d.Form_spec.x = c.Area_spec.x && of_int d.Form_spec.y = c.Area_spec.y
let[@def] rec same_ring (r : ring) (s : Form_spec.corner list) : bool = match r, s with [], [] -> true | c :: r, d :: s -> same_corner c d && same_ring r s | _ -> false
let[@def] rec same_part (p : part) (s : Form_spec.corner list list) : bool = match p, s with [], [] -> true | r :: p, q :: s -> same_ring r q && same_part p s | _ -> false
let[@def] rec same_land (o : outline) (s : Form_spec.outline) : bool = match o, s with [], [] -> true | p :: o, q :: s -> same_part p q && same_land o s | _ -> false
(* A watershed and a line: the same number and the same outline. *)
let[@def] same_line (w : shed) (h : Form_spec.line) : bool =
  (match h.Form_spec.number with None -> false | Some n -> of_int n = w.number) && (match h.Form_spec.place with Form_spec.Shape s -> same_land w.land_ s | _ -> false)
let[@def] rec same_lines (l : shed list) (s : Form_spec.line list) : bool = match l, s with [], [] -> true | w :: l, h :: s -> same_line w h && same_lines l s | _ -> false
let[@def] same_place (p : Area_spec.corner option) (f : Form_spec.place) : bool =
  match p with None -> (match f with Form_spec.Nowhere -> true | _ -> false) | Some c -> (match f with Form_spec.At d -> same_corner c d | _ -> false)
(* Each position is handed on so. *)
let[@def] rec places_kept (l : Area_spec.corner option list) : bool = match l with [] -> true | p :: r -> same_place p (place_of p) && places_kept r
