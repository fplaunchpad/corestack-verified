(* The questions of this folder and how a line says them. Definition, and shared by both statements: [asked] is the format, and reading.ml says that a line has a question exactly
   when it is written like this for it. Regions are written as in native/shape_chains. *)
open Bigint
open Word_spec
open Land_spec
open Works_spec
open Body_spec
open Rivers_spec

type question = Works of jobs | Body of pond | Rivers of basin
(* What a line says: a question, or none. *)
type said = Nothing | Question of question

(* A text is the mark alone, or how many characters it has and the number of each. *)
let[@def] rec put_signs (s : t list) (l : word list) : word list = match s with [] -> l | c :: r -> Word (Some c) :: put_signs r l
let[@def] put_text (b : In_texts.Cell_spec.bag) (l : word list) : word list = match b with In_texts.Cell_spec.Blank -> Word None :: l | In_texts.Cell_spec.Full s -> Word (Some (many s)) :: put_signs s l
let[@def] rec put_works (n : work list) (l : word list) : word list = match n with [] -> l | w :: r -> put_place w.where (put_text w.stamp (put_text w.sort (put_works r l)))
(* A map is where it begins, the steps of its pixels, and its rows, each with how many values it has. *)
let[@def] rec put_rows (n : t option list list) (l : word list) : word list = match n with [] -> l | r :: s -> Word (Some (many r)) :: In_chains.Asked_form.put_values r (put_rows s l)
let[@def] put_map (m : In_shapes.Map_spec.map) (l : word list) : word list =
  Word (Some m.In_shapes.Map_spec.x0) :: Word (Some m.In_shapes.Map_spec.y0) :: Word (Some m.In_shapes.Map_spec.dx) :: Word (Some m.In_shapes.Map_spec.dy) ::
  Word (Some (many m.In_shapes.Map_spec.rows)) :: put_rows m.In_shapes.Map_spec.rows l
(* A line is its name, how many parts it has, and these, written as the rings of a part; a lake is its name and its outline. *)
let[@def] rec put_lines (n : line list) (l : word list) : word list = match n with [] -> l | x :: r -> put_text x.name (Word (Some (many x.ways)) :: put_rings x.ways (put_lines r l))
let[@def] rec put_lakes (n : lake list) (l : word list) : word list = match n with [] -> l | x :: r -> put_text x.called (put_outline x.shore (put_lakes r l))
(* The words of a question. The first is the section of the rule. *)
let[@def] asked (q : question) : word list =
  match q with
  | Works s ->
    Word (Some 4Z) :: Word (Some s.from) :: Word (Some s.upto) :: Word (Some s.unknown) :: Word (Some s.shared) :: Word (Some s.enough) ::
    Word (Some (many s.areas)) :: In_chains.Asked_form.put_sheds s.areas (Word (Some (many s.works)) :: put_works s.works [])
  | Body p -> Word (Some 5Z) :: Word (Some p.grow) :: Word (Some p.small_) :: Word (Some p.touched) :: put_outline p.land_ (put_map p.order (put_map p.catchment []))
  | Rivers b -> Word (Some 6Z) :: put_outline b.rim (Word (Some (many b.lines)) :: put_lines b.lines (Word (Some (many b.lakes)) :: put_lakes b.lakes []))

(* Every number of a text is that of a character of Unicode. Other numbers are no text, and then the line has no question. *)
let[@def] is_text (b : In_texts.Cell_spec.bag) : bool = match b with In_texts.Cell_spec.Blank -> true | In_texts.Cell_spec.Full s -> In_texts.Words_spec.all_characters s
let[@def] rec are_texts (n : work list) : bool = match n with [] -> true | w :: r -> is_text w.stamp && is_text w.sort && are_texts r
let[@def] rec are_named (n : line list) : bool = match n with [] -> true | x :: r -> is_text x.name && are_named r
let[@def] rec are_called (n : lake list) : bool = match n with [] -> true | x :: r -> is_text x.called && are_called r
let[@def] is_said (q : question) : bool = match q with Works s -> are_texts s.works | Body _ -> true | Rivers b -> are_named b.lines && are_called b.lakes
