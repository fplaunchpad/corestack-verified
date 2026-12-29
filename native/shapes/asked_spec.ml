(* Which numbers of a line are which: [asked] writes a question down as the numbers of its line, one after the other. A line is a question when it is what
   [asked] writes for one. The reader in reading.ml is proved to be the way back, and has no part in what is said here. *)
open Bigint
open Shape_spec
open Map_spec
open Text_order
open Meet_spec
open Census_spec
open Question_spec

let[@def] fill_code (f : fill) : t = match f with Odd -> 0Z | Round -> 1Z | Side -> 2Z
let[@def] source_code (s : source) : t = match s with Column -> 0Z | Each -> 1Z | Drawn -> 2Z
let[@def] take_code (k : take) : t = match k with Centre -> 0Z | Touched -> 1Z
let[@def] meet_code (m : meet) : t = match m with Touch -> 0Z | Area -> 1Z
let[@def] join_code (j : join) : t = match j with Groups -> 0Z | Each_body -> 1Z
let[@def] noarea_code (n : noarea) : t = match n with Zero -> 0Z | Only -> 1Z
let[@def] keep_code (k : keep) : t = match k with Closest -> 0Z | First -> 1Z

let[@def] rec shapes_asked (l : shape list) (more : t list) : t list = match l with [] -> more | s :: rest -> maybe_written s.drawn (maybe_written s.stored (shapes_asked rest more))
let[@def] rec row_asked (l : t option list) (more : t list) : t list = match l with [] -> more | v :: rest -> maybe_written v (row_asked rest more)
let[@def] rec rows_asked (l : t option list list) (more : t list) : t list = match l with [] -> more | r :: rest -> cols_count r :: row_asked r (rows_asked rest more)
let[@def] rec rows_count (l : t option list list) : t = match l with [] -> 0Z | _ :: rest -> 1Z + rows_count rest
let[@def] map_asked (m : map) (more : t list) : t list = m.x0 :: m.y0 :: m.dx :: m.dy :: rows_count m.rows :: rows_asked m.rows more
let[@def] rec outlines_asked (l : outline list) (more : t list) : t list = match l with [] -> more | o :: rest -> outline_written o (outlines_asked rest more)
let[@def] rec places_asked (l : place list) (more : t list) : t list = match l with [] -> more | p :: rest -> name_written p.name (outline_written p.land_ (places_asked rest more))
let[@def] rec places_count (l : place list) : t = match l with [] -> 0Z | _ :: rest -> 1Z + places_count rest
let[@def] rec waters_count (l : water list) : t = match l with [] -> 0Z | _ :: rest -> 1Z + waters_count rest
let[@def] fields_asked (l : letters option list) (more : t list) : t list = length l :: fields_written l more
let[@def] rec waters_asked (l : water list) (more : t list) : t list = match l with [] -> more | w :: rest -> w.size_ :: fields_asked w.own (outline_written w.land_ (waters_asked rest more))
let[@def] rec points_asked (l : point list) (more : t list) : t list =
  match l with [] -> more | p :: rest -> p.px :: p.py :: p.pkx :: p.pky :: maybe_written p.psize (fields_asked p.fields (points_asked rest more))
let[@def] villages_asked (v : place list option) (more : t list) : t list = match v with None -> -1Z :: more | Some l -> places_count l :: places_asked l more

(* The number of the section comes first. *)
let[@def] asked (q : question) : t list =
  match q with
  | Repair (fill, kx, ky, o, l) -> 2Z :: fill_code fill :: kx :: ky :: outline_written o (corners_count l :: ring_written l [])
  | Remain (source, least, l) -> 3Z :: source_code source :: least :: shapes_count l :: shapes_asked l []
  | Pixels (b, m, n, o) -> 4Z :: take_code b.take :: b.kx :: b.ky :: b.size :: b.grow :: b.small :: outline_written o (map_asked m (map_asked n []))
  | Places (how, l, w, v) -> 5Z :: meet_code how :: number_of_outlines l :: outlines_asked l (places_count w :: places_asked w (villages_asked v []))
  | Records c ->
    6Z :: noarea_code c.noarea :: keep_code c.keep :: c.reach :: how_many c.columns :: names_written c.columns (how_many c.census_columns :: names_written c.census_columns
      (waters_count c.waters :: waters_asked c.waters (points_count c.points :: points_asked c.points [])))
  | Merge (how, join, l, k) -> 7Z :: meet_code how :: join_code join :: number_of_outlines l :: outlines_asked l (number_of_outlines k :: outlines_asked k [])

(* {1 Characters}  Of Unicode: from 0 to 1,114,111, without 55,296 to 57,343, which stand for no character. *)

let[@def] is_letter (c : t) : bool = 0Z <= c && c <= 1_114_111Z && not (55_296Z <= c && c <= 57_343Z)
let[@def] rec all_letters (n : letters) : bool = match n with [] -> true | c :: rest -> is_letter c && all_letters rest
let[@def] letters_or_none (n : letters option) : bool = match n with None -> true | Some n -> all_letters n
let[@def] rec all_texts (l : letters list) : bool = match l with [] -> true | n :: rest -> all_letters n && all_texts rest
let[@def] rec all_names (l : place list) : bool = match l with [] -> true | p :: rest -> letters_or_none p.name && all_names rest
let[@def] rec all_fields (l : letters option list) : bool = match l with [] -> true | n :: rest -> letters_or_none n && all_fields rest
let[@def] rec all_waters (l : water list) : bool = match l with [] -> true | w :: rest -> all_fields w.own && all_waters rest
let[@def] rec all_points (l : point list) : bool = match l with [] -> true | p :: rest -> all_fields p.fields && all_points rest
let[@def] in_unicode (q : question) : bool =
  match q with
  | Places (_, _, w, v) -> all_names w && all_names (or_none v)
  | Records c -> all_texts c.columns && all_texts c.census_columns && all_waters c.waters && all_points c.points
  | _ -> true
