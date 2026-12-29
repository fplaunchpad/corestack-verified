(* From the numbers of a line to the question: the way back from asked_spec.ml. Each reader returns what it read and what is left, or nothing. That what
   it read is what was written is part of its type, and [.._back] proves that nothing that was written is missed. *)
open Bigint
open Shape_spec
open Map_spec
open Text_order
open Meet_spec
open Census_spec
open Question_spec
open Asked_spec

type 'a got = Not | Got of 'a * t list

let[@def] rec ring_read (n : t) (l : t list) : {r : corner list got | match r with Not -> true | Got (v, rest) -> l === ring_written v rest && corners_count v = n} =
  if n <= 0Z then (if n = 0Z then begin ghost_ (ring_written_def [] l; corners_count_def []); Got ([], l) end else Not)
  else
    (match l with [] -> Not | x :: rx ->
    (match rx with [] -> Not | y :: ry ->
    (match ring_read (n - 1Z) ry with Not -> Not | Got (later, rest) -> let v = { x = x; y = y } :: later in ghost_ (ring_written_def v rest; corners_count_def v); Got (v, rest))))
[@@decreases if n < 0Z then 0Z else n]
let rec (ring_read_back @ total) (v : corner list) (more : t list) : {u : unit | 0Z <= corners_count v && ring_read (corners_count v) (ring_written v more) === Got (v, more)} =
  ring_written_def v more; corners_count_def v; ring_read_def (corners_count v) (ring_written v more);
  match v with [] -> () | _ :: later -> ring_read_back later more

let[@def] one_ring (l : t list) : {r : ring got | match r with Not -> true | Got (v, rest) -> l === corners_count v :: ring_written v rest} =
  match l with [] -> Not | n :: later -> (match ring_read n later with Not -> Not | Got (v, rest) -> Got (v, rest))
let (one_ring_back @ total) (v : ring) (more : t list) : {u : unit | one_ring (corners_count v :: ring_written v more) === Got (v, more)} = one_ring_def (corners_count v :: ring_written v more); ring_read_back v more

let[@def] rec rings_read (n : t) (l : t list) : {r : ring list got | match r with Not -> true | Got (v, rest) -> l === rings_written v rest && rings_count v = n} =
  if n <= 0Z then (if n = 0Z then begin ghost_ (rings_written_def [] l; rings_count_def []); Got ([], l) end else Not)
  else
    (match one_ring l with Not -> Not | Got (g, rg) ->
    (match rings_read (n - 1Z) rg with Not -> Not | Got (later, rest) -> let v = g :: later in ghost_ (rings_written_def v rest; rings_count_def v); Got (v, rest)))
[@@decreases if n < 0Z then 0Z else n]
let rec (rings_read_back @ total) (v : ring list) (more : t list) : {u : unit | 0Z <= rings_count v && rings_read (rings_count v) (rings_written v more) === Got (v, more)} =
  rings_written_def v more; rings_count_def v; rings_read_def (rings_count v) (rings_written v more);
  match v with [] -> () | e :: later -> rings_read_back later more; let w = rings_written later more in one_ring_back e w

let[@def] one_part (l : t list) : {r : part got | match r with Not -> true | Got (v, rest) -> l === rings_count v :: rings_written v rest} =
  match l with [] -> Not | n :: later -> (match rings_read n later with Not -> Not | Got (v, rest) -> Got (v, rest))
let (one_part_back @ total) (v : part) (more : t list) : {u : unit | one_part (rings_count v :: rings_written v more) === Got (v, more)} = one_part_def (rings_count v :: rings_written v more); rings_read_back v more

let[@def] rec parts_read (n : t) (l : t list) : {r : part list got | match r with Not -> true | Got (v, rest) -> l === parts_written v rest && parts_count v = n} =
  if n <= 0Z then (if n = 0Z then begin ghost_ (parts_written_def [] l; parts_count_def []); Got ([], l) end else Not)
  else
    (match one_part l with Not -> Not | Got (g, rg) ->
    (match parts_read (n - 1Z) rg with Not -> Not | Got (later, rest) -> let v = g :: later in ghost_ (parts_written_def v rest; parts_count_def v); Got (v, rest)))
[@@decreases if n < 0Z then 0Z else n]
let rec (parts_read_back @ total) (v : part list) (more : t list) : {u : unit | 0Z <= parts_count v && parts_read (parts_count v) (parts_written v more) === Got (v, more)} =
  parts_written_def v more; parts_count_def v; parts_read_def (parts_count v) (parts_written v more);
  match v with [] -> () | e :: later -> parts_read_back later more; let w = parts_written later more in one_part_back e w

let[@def] outline_read (l : t list) : {r : outline got | match r with Not -> true | Got (v, rest) -> l === outline_written v rest} =
  match l with [] -> Not | n :: later -> (match parts_read n later with Not -> Not | Got (v, rest) -> ghost_ (outline_written_def v rest); Got (v, rest))
let (outline_read_back @ total) (v : outline) (more : t list) : {u : unit | outline_read (outline_written v more) === Got (v, more)} =
  outline_written_def v more; outline_read_def (outline_written v more); parts_read_back v more

let[@def] rec outlines_read (n : t) (l : t list) : {r : outline list got | match r with Not -> true | Got (v, rest) -> l === outlines_asked v rest && number_of_outlines v = n} =
  if n <= 0Z then (if n = 0Z then begin ghost_ (outlines_asked_def [] l; number_of_outlines_def []); Got ([], l) end else Not)
  else
    (match outline_read l with Not -> Not | Got (o, ro) ->
    (match outlines_read (n - 1Z) ro with Not -> Not | Got (later, rest) -> let v = o :: later in ghost_ (outlines_asked_def v rest; number_of_outlines_def v); Got (v, rest)))
[@@decreases if n < 0Z then 0Z else n]
let rec (outlines_read_back @ total) (v : outline list) (more : t list) : {u : unit | 0Z <= number_of_outlines v && outlines_read (number_of_outlines v) (outlines_asked v more) === Got (v, more)} =
  outlines_asked_def v more; number_of_outlines_def v; outlines_read_def (number_of_outlines v) (outlines_asked v more);
  match v with [] -> () | e :: later -> outlines_read_back later more; let w = outlines_asked later more in outline_read_back e w

let[@def] maybe_read (l : t list) : {r : t option got | match r with Not -> true | Got (v, rest) -> l === maybe_written v rest} =
  match l with
  | [] -> Not
  | n :: later -> if n = 0Z then begin ghost_ (maybe_written_def None later); Got (None, later) end
    else if n = 1Z then (match later with [] -> Not | v :: rest -> ghost_ (maybe_written_def (Some v) rest); Got (Some v, rest)) else Not
let (maybe_read_back @ total) (v : t option) (more : t list) : {u : unit | maybe_read (maybe_written v more) === Got (v, more)} =
  maybe_written_def v more; maybe_read_def (maybe_written v more); ()

let[@def] rec shapes_read (n : t) (l : t list) : {r : shape list got | match r with Not -> true | Got (v, rest) -> l === shapes_asked v rest && shapes_count v = n} =
  if n <= 0Z then (if n = 0Z then begin ghost_ (shapes_asked_def [] l; shapes_count_def []); Got ([], l) end else Not)
  else
    (match maybe_read l with Not -> Not | Got (drawn, rdrawn) ->
    (match maybe_read rdrawn with Not -> Not | Got (stored, rstored) ->
    (match shapes_read (n - 1Z) rstored with Not -> Not | Got (later, rest) -> let v = { drawn = drawn; stored = stored } :: later in ghost_ (shapes_asked_def v rest; shapes_count_def v); Got (v, rest))))
[@@decreases if n < 0Z then 0Z else n]
let rec (shapes_read_back @ total) (v : shape list) (more : t list) : {u : unit | 0Z <= shapes_count v && shapes_read (shapes_count v) (shapes_asked v more) === Got (v, more)} =
  shapes_asked_def v more; shapes_count_def v; shapes_read_def (shapes_count v) (shapes_asked v more);
  match v with [] -> () | e :: later -> shapes_read_back later more; let w = shapes_asked later more in maybe_read_back e.stored w; maybe_read_back e.drawn (maybe_written e.stored w)

let[@def] rec row_read (n : t) (l : t list) : {r : t option list got | match r with Not -> true | Got (v, rest) -> l === row_asked v rest && cols_count v = n} =
  if n <= 0Z then (if n = 0Z then begin ghost_ (row_asked_def [] l; cols_count_def []); Got ([], l) end else Not)
  else
    (match maybe_read l with Not -> Not | Got (p, rp) ->
    (match row_read (n - 1Z) rp with Not -> Not | Got (later, rest) -> let v = p :: later in ghost_ (row_asked_def v rest; cols_count_def v); Got (v, rest)))
[@@decreases if n < 0Z then 0Z else n]
let rec (row_read_back @ total) (v : t option list) (more : t list) : {u : unit | 0Z <= cols_count v && row_read (cols_count v) (row_asked v more) === Got (v, more)} =
  row_asked_def v more; cols_count_def v; row_read_def (cols_count v) (row_asked v more);
  match v with [] -> () | e :: later -> row_read_back later more; let w = row_asked later more in maybe_read_back e w

let[@def] one_row (l : t list) : {r : t option list got | match r with Not -> true | Got (v, rest) -> l === cols_count v :: row_asked v rest} =
  match l with [] -> Not | n :: later -> (match row_read n later with Not -> Not | Got (v, rest) -> Got (v, rest))
let (one_row_back @ total) (v : t option list) (more : t list) : {u : unit | one_row (cols_count v :: row_asked v more) === Got (v, more)} = one_row_def (cols_count v :: row_asked v more); row_read_back v more

let[@def] rec rows_read (n : t) (l : t list) : {r : t option list list got | match r with Not -> true | Got (v, rest) -> l === rows_asked v rest && rows_count v = n} =
  if n <= 0Z then (if n = 0Z then begin ghost_ (rows_asked_def [] l; rows_count_def []); Got ([], l) end else Not)
  else
    (match one_row l with Not -> Not | Got (p, rp) ->
    (match rows_read (n - 1Z) rp with Not -> Not | Got (later, rest) -> let v = p :: later in ghost_ (rows_asked_def v rest; rows_count_def v); Got (v, rest)))
[@@decreases if n < 0Z then 0Z else n]
let rec (rows_read_back @ total) (v : t option list list) (more : t list) : {u : unit | 0Z <= rows_count v && rows_read (rows_count v) (rows_asked v more) === Got (v, more)} =
  rows_asked_def v more; rows_count_def v; rows_read_def (rows_count v) (rows_asked v more);
  match v with [] -> () | e :: later -> rows_read_back later more; let w = rows_asked later more in one_row_back e w

let[@def] map_read (l : t list) : {r : map got | match r with Not -> true | Got (v, rest) -> l === map_asked v rest} =
  match l with
  | x0 :: y0 :: dx :: dy :: n :: later -> (match rows_read n later with Not -> Not | Got (rows, rest) -> let v = { x0 = x0; y0 = y0; dx = dx; dy = dy; rows = rows } in ghost_ (map_asked_def v rest); Got (v, rest))
  | _ -> Not
let (map_read_back @ total) (v : map) (more : t list) : {u : unit | map_read (map_asked v more) === Got (v, more)} =
  map_asked_def v more; map_read_def (map_asked v more); rows_read_back v.rows more

let[@def] rec chars_read (n : t) (l : t list) : {r : letters got | match r with Not -> true | Got (v, rest) -> l === join v rest && letters v = n && all_letters v} =
  if n <= 0Z then (if n = 0Z then begin ghost_ (join_def [] l; letters_def []; all_letters_def []); Got ([], l) end else Not)
  else match l with [] -> Not | c :: later -> if is_letter c then (match chars_read (n - 1Z) later with Not -> Not | Got (k, rest) -> let v = c :: k in ghost_ (join_def v rest; letters_def v; all_letters_def v); Got (v, rest)) else Not
[@@decreases if n < 0Z then 0Z else n]
let rec (chars_read_back @ total) (v : {v : letters | all_letters v}) (more : t list) : {u : unit | 0Z <= letters v && chars_read (letters v) (join v more) === Got (v, more)} =
  join_def v more; letters_def v; all_letters_def v; chars_read_def (letters v) (join v more); match v with [] -> () | _ :: later -> chars_read_back later more

let[@def] text_read (l : t list) : {r : letters got | match r with Not -> true | Got (v, rest) -> l === text_written v rest && all_letters v} =
  match l with [] -> Not | n :: later -> (match chars_read n later with Not -> Not | Got (v, rest) -> ghost_ (text_written_def v rest); Got (v, rest))
let (text_read_back @ total) (v : {v : letters | all_letters v}) (more : t list) : {u : unit | text_read (text_written v more) === Got (v, more)} =
  text_written_def v more; text_read_def (text_written v more); all_letters_def v; chars_read_back v more

let[@def] name_read (l : t list) : {r : letters option got | match r with Not -> true | Got (v, rest) -> l === name_written v rest && letters_or_none v} =
  match l with
  | [] -> Not
  | n :: later ->
    if n = -1Z then begin ghost_ (name_written_def None later; letters_or_none_def None); Got (None, later) end
    else (match text_read l with Not -> Not | Got (v, rest) -> ghost_ (name_written_def (Some v) rest; letters_or_none_def (Some v)); Got (Some v, rest))
let (name_read_back @ total) (v : {v : letters option | letters_or_none v}) (more : t list) : {u : unit | name_read (name_written v more) === Got (v, more)} =
  name_written_def v more; name_read_def (name_written v more); letters_or_none_def v; (match v with None -> () | Some n -> text_written_def n more; chars_read_back n more; text_read_back n more)

let[@def] rec texts_read (n : t) (l : t list) : {r : letters list got | match r with Not -> true | Got (v, rest) -> l === names_written v rest && how_many v = n && all_texts v} =
  if n <= 0Z then (if n = 0Z then begin ghost_ (names_written_def [] l; how_many_def []; all_texts_def []); Got ([], l) end else Not)
  else
    (match text_read l with Not -> Not | Got (p, rp) ->
    (match texts_read (n - 1Z) rp with Not -> Not | Got (later, rest) -> let v = p :: later in ghost_ (names_written_def v rest; how_many_def v; all_texts_def v); Got (v, rest)))
[@@decreases if n < 0Z then 0Z else n]
let rec (texts_read_back @ total) (v : {v : letters list | all_texts v}) (more : t list) : {u : unit | 0Z <= how_many v && texts_read (how_many v) (names_written v more) === Got (v, more)} =
  names_written_def v more; how_many_def v; texts_read_def (how_many v) (names_written v more); all_texts_def v;
  match v with [] -> () | e :: later -> texts_read_back later more; let w = names_written later more in text_read_back e w

let[@def] rec names_read (n : t) (l : t list) : {r : letters option list got | match r with Not -> true | Got (v, rest) -> l === fields_written v rest && length v = n && all_fields v} =
  if n <= 0Z then (if n = 0Z then begin ghost_ (fields_written_def [] l; length_def []; all_fields_def []); Got ([], l) end else Not)
  else
    (match name_read l with Not -> Not | Got (p, rp) ->
    (match names_read (n - 1Z) rp with Not -> Not | Got (later, rest) -> let v = p :: later in ghost_ (fields_written_def v rest; length_def v; all_fields_def v); Got (v, rest)))
[@@decreases if n < 0Z then 0Z else n]
let rec (names_read_back @ total) (v : {v : letters option list | all_fields v}) (more : t list) : {u : unit | 0Z <= length v && names_read (length v) (fields_written v more) === Got (v, more)} =
  fields_written_def v more; length_def v; names_read_def (length v) (fields_written v more); all_fields_def v;
  match v with [] -> () | e :: later -> names_read_back later more; let w = fields_written later more in name_read_back e w

let[@def] fields_read (l : t list) : {r : letters option list got | match r with Not -> true | Got (v, rest) -> l === fields_asked v rest && all_fields v} =
  match l with [] -> Not | n :: later -> (match names_read n later with Not -> Not | Got (v, rest) -> ghost_ (fields_asked_def v rest); Got (v, rest))
let (fields_read_back @ total) (v : {v : letters option list | all_fields v}) (more : t list) : {u : unit | fields_read (fields_asked v more) === Got (v, more)} =
  fields_asked_def v more; fields_read_def (fields_asked v more); all_fields_def v; names_read_back v more

let[@def] rec places_read (n : t) (l : t list) : {r : place list got | match r with Not -> true | Got (v, rest) -> l === places_asked v rest && places_count v = n && all_names v} =
  if n <= 0Z then (if n = 0Z then begin ghost_ (places_asked_def [] l; places_count_def []; all_names_def []); Got ([], l) end else Not)
  else
    (match name_read l with Not -> Not | Got (name, rname) ->
    (match outline_read rname with Not -> Not | Got (land_, rland_) ->
    (match places_read (n - 1Z) rland_ with Not -> Not | Got (later, rest) -> let v = { name = name; land_ = land_ } :: later in ghost_ (places_asked_def v rest; places_count_def v; all_names_def v); Got (v, rest))))
[@@decreases if n < 0Z then 0Z else n]
let rec (places_read_back @ total) (v : {v : place list | all_names v}) (more : t list) : {u : unit | 0Z <= places_count v && places_read (places_count v) (places_asked v more) === Got (v, more)} =
  places_asked_def v more; places_count_def v; places_read_def (places_count v) (places_asked v more); all_names_def v;
  match v with [] -> () | e :: later -> places_read_back later more; let w = places_asked later more in outline_read_back e.land_ w; name_read_back e.name (outline_written e.land_ w)

let[@def] rec waters_read (n : t) (l : t list) : {r : water list got | match r with Not -> true | Got (v, rest) -> l === waters_asked v rest && waters_count v = n && all_waters v} =
  if n <= 0Z then (if n = 0Z then begin ghost_ (waters_asked_def [] l; waters_count_def []; all_waters_def []); Got ([], l) end else Not)
  else
    (match l with [] -> Not | size_ :: rsize_ ->
    (match fields_read rsize_ with Not -> Not | Got (own, rown) ->
    (match outline_read rown with Not -> Not | Got (land_, rland_) ->
    (match waters_read (n - 1Z) rland_ with Not -> Not | Got (later, rest) -> let v = { land_ = land_; size_ = size_; own = own } :: later in ghost_ (waters_asked_def v rest; waters_count_def v; all_waters_def v); Got (v, rest)))))
[@@decreases if n < 0Z then 0Z else n]
let rec (waters_read_back @ total) (v : {v : water list | all_waters v}) (more : t list) : {u : unit | 0Z <= waters_count v && waters_read (waters_count v) (waters_asked v more) === Got (v, more)} =
  waters_asked_def v more; waters_count_def v; waters_read_def (waters_count v) (waters_asked v more); all_waters_def v;
  match v with [] -> () | e :: later -> waters_read_back later more; let w = waters_asked later more in outline_read_back e.land_ w; fields_read_back e.own (outline_written e.land_ w)

let[@def] rec points_read (n : t) (l : t list) : {r : point list got | match r with Not -> true | Got (v, rest) -> l === points_asked v rest && points_count v = n && all_points v} =
  if n <= 0Z then (if n = 0Z then begin ghost_ (points_asked_def [] l; points_count_def []; all_points_def []); Got ([], l) end else Not)
  else
    (match l with [] -> Not | px :: rpx ->
    (match rpx with [] -> Not | py :: rpy ->
    (match rpy with [] -> Not | pkx :: rpkx ->
    (match rpkx with [] -> Not | pky :: rpky ->
    (match maybe_read rpky with Not -> Not | Got (psize, rpsize) ->
    (match fields_read rpsize with Not -> Not | Got (fields, rfields) ->
    (match points_read (n - 1Z) rfields with Not -> Not | Got (later, rest) -> let v = { px = px; py = py; pkx = pkx; pky = pky; psize = psize; fields = fields } :: later in ghost_ (points_asked_def v rest; points_count_def v; all_points_def v); Got (v, rest))))))))
[@@decreases if n < 0Z then 0Z else n]
let rec (points_read_back @ total) (v : {v : point list | all_points v}) (more : t list) : {u : unit | 0Z <= points_count v && points_read (points_count v) (points_asked v more) === Got (v, more)} =
  points_asked_def v more; points_count_def v; points_read_def (points_count v) (points_asked v more); all_points_def v;
  match v with [] -> () | e :: later -> points_read_back later more; let w = points_asked later more in fields_read_back e.fields w; maybe_read_back e.psize (fields_asked e.fields w)

(* {1 A whole line} *)

let[@def] read_repair (l : t list) : {r : question option | match r with None -> true | Some q -> 2Z :: l === asked q && in_unicode q} =
  match l with
  | f :: kx :: ky :: later ->
    if f < 0Z || 2Z < f then None
    else
      let fill = if f = 0Z then Odd else if f = 1Z then Round else Side in
      (match outline_read later with
       | Not -> None
       | Got (o, rest) ->
         (match one_ring rest with
          | Not -> None
          | Got (p, rest) -> (match rest with [] -> let q = Repair (fill, kx, ky, o, p) in ghost_ (fill_code_def fill; asked_def q; in_unicode_def q); Some q | _ -> None)))
  | _ -> None
let[@def] read_remain (l : t list) : {r : question option | match r with None -> true | Some q -> 3Z :: l === asked q && in_unicode q} =
  match l with
  | f :: least :: n :: later ->
    if f < 0Z || 2Z < f then None
    else
      let source = if f = 0Z then Column else if f = 1Z then Each else Drawn in
      (match shapes_read n later with
       | Not -> None
       | Got (s, rest) -> (match rest with [] -> let q = Remain (source, least, s) in ghost_ (source_code_def source; asked_def q; in_unicode_def q); Some q | _ -> None))
  | _ -> None
let[@def] read_pixels (l : t list) : {r : question option | match r with None -> true | Some q -> 4Z :: l === asked q && in_unicode q} =
  match l with
  | f :: kx :: ky :: size :: grow :: small :: later ->
    if f < 0Z || 1Z < f then None
    else
      let take = if f = 0Z then Centre else Touched in
      (match outline_read later with
       | Not -> None
       | Got (o, rest) ->
         (match map_read rest with
          | Not -> None
          | Got (m, rest) ->
            (match map_read rest with
             | Not -> None
             | Got (n, rest) -> (match rest with [] -> let b = { kx = kx; ky = ky; size = size; grow = grow; small = small; take = take } in let q = Pixels (b, m, n, o) in ghost_ (take_code_def take; asked_def q; in_unicode_def q); Some q | _ -> None))))
  | _ -> None
let[@def] villages_read (l : t list) : {r : place list option got | match r with Not -> true | Got (v, rest) -> l === villages_asked v rest && all_names (or_none v)} =
  match l with
  | [] -> Not
  | n :: later ->
    if n = -1Z then begin ghost_ (villages_asked_def None later; or_none_def None; all_names_def []); Got (None, later) end
    else (match places_read n later with Not -> Not | Got (v, rest) -> ghost_ (villages_asked_def (Some v) rest; or_none_def (Some v)); Got (Some v, rest))
let (villages_read_back @ total) (v : {v : place list option | all_names (or_none v)}) (more : t list) : {u : unit | villages_read (villages_asked v more) === Got (v, more)} =
  villages_asked_def v more; villages_read_def (villages_asked v more); or_none_def v; match v with None -> () | Some k -> places_read_back k more
let[@def] read_places (l : t list) : {r : question option | match r with None -> true | Some q -> 5Z :: l === asked q && in_unicode q} =
  match l with
  | f :: n :: later ->
    if f < 0Z || 1Z < f then None
    else
      let how = if f = 0Z then Touch else Area in
      (match outlines_read n later with
       | Got (o, k :: rest) ->
         (match places_read k rest with
          | Not -> None
          | Got (w, rest) ->
            (match villages_read rest with
             | Not -> None
             | Got (v, rest) -> (match rest with [] -> let q = Places (how, o, w, v) in ghost_ (meet_code_def how; asked_def q; in_unicode_def q); Some q | _ -> None)))
       | _ -> None)
  | _ -> None
let[@def] read_records (l : t list) : {r : question option | match r with None -> true | Some q -> 6Z :: l === asked q && in_unicode q} =
  match l with
  | f :: g :: reach :: n :: later ->
    if f < 0Z || 1Z < f || g < 0Z || 1Z < g then None
    else
      let noarea = if f = 0Z then Zero else Only in let keep = if g = 0Z then Closest else First in
      (match texts_read n later with
       | Got (columns, k :: rest) ->
         (match texts_read k rest with
          | Got (census_columns, i :: rest) ->
            (match waters_read i rest with
             | Got (waters, j :: rest) ->
               (match points_read j rest with
                | Not -> None
                | Got (points, rest) ->
                  (match rest with
                   | [] -> let q = Records { reach = reach; noarea = noarea; keep = keep; columns = columns; census_columns = census_columns; waters = waters; points = points } in ghost_ (noarea_code_def noarea; keep_code_def keep; asked_def q; in_unicode_def q); Some q
                   | _ -> None))
             | _ -> None)
          | _ -> None)
       | _ -> None)
  | _ -> None
let[@def] read_merge (l : t list) : {r : question option | match r with None -> true | Some q -> 7Z :: l === asked q && in_unicode q} =
  match l with
  | f :: g :: n :: later ->
    if f < 0Z || 1Z < f || g < 0Z || 1Z < g then None
    else
      let how = if f = 0Z then Touch else Area in let join = if g = 0Z then Groups else Each_body in
      (match outlines_read n later with
       | Got (o, k :: rest) ->
         (match outlines_read k rest with
          | Not -> None
          | Got (p, rest) -> (match rest with [] -> let q = Merge (how, join, o, p) in ghost_ (meet_code_def how; join_code_def join; asked_def q; in_unicode_def q); Some q | _ -> None))
       | _ -> None)
  | _ -> None

let[@def] read (l : t list) : {r : question option | match r with None -> true | Some q -> l === asked q && in_unicode q} =
  match l with
  | [] -> None
  | n :: later ->
    if n = 2Z then read_repair later else if n = 3Z then read_remain later else if n = 4Z then read_pixels later
    else if n = 5Z then read_places later else if n = 6Z then read_records later else if n = 7Z then read_merge later else None
(* What was written for a question is read as this question. *)
let (read_back @ total) (q : {q : question | in_unicode q}) : {u : unit | read (asked q) === Some q} =
  let l = asked q in asked_def q; in_unicode_def q; read_def l;
  match l with
  | [] -> ()
  | _ :: l ->
    match q with
    | Repair (fill, _, _, o, p) -> read_repair_def l; fill_code_def fill; outline_read_back o (corners_count p :: ring_written p []); one_ring_back p []
    | Remain (source, _, s) -> read_remain_def l; source_code_def source; shapes_read_back s []
    | Pixels (b, m, n, o) -> read_pixels_def l; take_code_def b.take; outline_read_back o (map_asked m (map_asked n [])); map_read_back m (map_asked n []); map_read_back n []
    | Places (how, o, w, v) -> read_places_def l; meet_code_def how; let k = villages_asked v [] in outlines_read_back o (places_count w :: places_asked w k); places_read_back w k; villages_read_back v []
    | Records c ->
      read_records_def l; noarea_code_def c.noarea; keep_code_def c.keep; let k = points_count c.points :: points_asked c.points [] in let j = waters_count c.waters :: waters_asked c.waters k in
      texts_read_back c.columns (how_many c.census_columns :: names_written c.census_columns j); texts_read_back c.census_columns j; waters_read_back c.waters k; points_read_back c.points []
    | Merge (how, join, o, p) -> read_merge_def l; meet_code_def how; join_code_def join; outlines_read_back o (number_of_outlines p :: outlines_asked p []); outlines_read_back p []

(* {1 The reply to a line}  1: some word is no whole number. 2: the numbers are no question. Another number alone: the reason why it is refused.
   Otherwise 0 and then the answer. *)
let[@def] reply (l : t list option) : t list =
  match l with
  | None -> [ 1Z ]
  | Some l -> (match read l with None -> [ 2Z ] | Some q -> let why = refusal q in if why = 0Z then 0Z :: answer q else [ why ])
