(* How the watersheds and the positions of a question are given to native/places. Definition, and shared by both statements. native/places takes numbers of the machine:
   [small] makes them, and villages_laws.ml says that no number in range changes. *)
open Bigint
open Land_spec
open In_places

let[@def] small (v : t) : int = match to_int_opt v with Some n -> n | None -> 0
let[@def] corner_of (c : Area_spec.corner) : Form_spec.corner = { Form_spec.x = small c.Area_spec.x; y = small c.Area_spec.y }
let[@def] rec ring_of (r : ring) : Form_spec.corner list = match r with [] -> [] | c :: s -> corner_of c :: ring_of s
let[@def] rec part_of (p : part) : Form_spec.corner list list = match p with [] -> [] | r :: s -> ring_of r :: part_of s
let[@def] rec land_of (o : outline) : Form_spec.outline = match o with [] -> [] | p :: s -> part_of p :: land_of s
(* A watershed as a line of the list that native/places takes, and a settlement or a well as a feature. *)
let[@def] rec lines_of (l : shed list) : Form_spec.line list =
  match l with [] -> [] | w :: r -> { Form_spec.number = Some (small w.number); rows = []; place = Form_spec.Shape (land_of w.land_) } :: lines_of r
let[@def] place_of (p : Area_spec.corner option) : Form_spec.place = match p with None -> Form_spec.Nowhere | Some c -> Form_spec.At (corner_of c)
