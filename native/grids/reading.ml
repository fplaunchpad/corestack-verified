(* From the numbers of a line to the question: the way back from asked_spec.ml. Each reader returns what it read and what is left, or nothing. That what
   it read is what was written is part of its type, and [.._back] proves that nothing that was written is missed. *)
open Bigint
open Basic_spec
open Outline_spec
open Join_spec
open Years_spec
open Series_spec
open Small_spec
open Question_spec
open Asked_spec

type 'a got = Not | Got of 'a * t list

(* {1 Numbers and texts} *)

let[@def] maybe_read (l : t list) : {r : t option got | match r with Not -> true | Got (v, rest) -> l === maybe_written v rest} =
  match l with
  | [] -> Not
  | n :: later -> if n = 0Z then begin ghost_ (maybe_written_def None later); Got (None, later) end
    else if n = 1Z then (match later with [] -> Not | v :: rest -> ghost_ (maybe_written_def (Some v) rest); Got (Some v, rest)) else Not
let (maybe_read_back @ total) (v : t option) (more : t list) : {u : unit | maybe_read (maybe_written v more) === Got (v, more)} = maybe_written_def v more; maybe_read_def (maybe_written v more); ()

let[@def] rec numbers_read (n : t) (l : t list) : {r : t list got | match r with Not -> true | Got (v, rest) -> l === join v rest && long_ v = n} =
  if n <= 0Z then (if n = 0Z then begin ghost_ (join_def [] l; long__def ([] : t list)); Got ([], l) end else Not)
  else
    (match l with [] -> Not | a :: r0 ->
    (match numbers_read (n - 1Z) r0 with Not -> Not | Got (later, rest) -> let v = a :: later in ghost_ (join_def v rest; long__def v); Got (v, rest)))
[@@decreases if n < 0Z then 0Z else n]
let rec (numbers_read_back @ total) (v : t list) (more : t list) : {u : unit | 0Z <= long_ v && numbers_read (long_ v) (join v more) === Got (v, more)} =
  join_def v more; long__def v; numbers_read_def (long_ v) (join v more);
  match v with [] -> () | e :: later -> numbers_read_back later more

let[@def] list_read (l : t list) : {r : t list got | match r with Not -> true | Got (v, rest) -> l === list_written v rest} =
  match l with [] -> Not | n :: later -> (match numbers_read n later with Not -> Not | Got (v, rest) -> ghost_ (list_written_def v rest); Got (v, rest))
let (list_read_back @ total) (v : t list) (more : t list) : {u : unit | list_read (list_written v more) === Got (v, more)} = list_written_def v more; list_read_def (list_written v more); numbers_read_back v more

let[@def] text_read (l : t list) : {r : letters got | match r with Not -> true | Got (v, rest) -> l === list_written v rest && all_letters v} =
  match list_read l with Not -> Not | Got (v, rest) -> if all_letters v then Got (v, rest) else Not
let (text_read_back @ total) (v : {v : letters | all_letters v}) (more : t list) : {u : unit | text_read (list_written v more) === Got (v, more)} = text_read_def (list_written v more); list_read_back v more
let[@def] name_read (l : t list) : {r : letters option got | match r with Not -> true | Got (v, rest) -> l === name_written v rest && letters_or_none v} =
  match l with
  | [] -> Not
  | n :: later ->
    if n = -1Z then begin ghost_ (name_written_def None later; letters_or_none_def None); Got (None, later) end
    else (match text_read l with Not -> Not | Got (v, rest) -> ghost_ (name_written_def (Some v) rest; letters_or_none_def (Some v)); Got (Some v, rest))
let (length_up @ total) (l : t list) : {u : unit | 0Z <= long_ l} = numbers_read_back l []
let (name_read_back @ total) (v : {v : letters option | letters_or_none v}) (more : t list) : {u : unit | name_read (name_written v more) === Got (v, more)} =
  name_written_def v more; name_read_def (name_written v more); letters_or_none_def v; match v with None -> () | Some n -> text_read_back n more; list_written_def n more; length_up n

let[@def] rec texts_read (n : t) (l : t list) : {r : letters list got | match r with Not -> true | Got (v, rest) -> l === texts_written v rest && long_ v = n && all_texts v} =
  if n <= 0Z then (if n = 0Z then begin ghost_ (texts_written_def [] l; long__def ([] : letters list); all_texts_def []); Got ([], l) end else Not)
  else
    (match text_read l with Not -> Not | Got (a, r0) ->
    (match texts_read (n - 1Z) r0 with Not -> Not | Got (later, rest) -> let v = a :: later in ghost_ (texts_written_def v rest; long__def v; all_texts_def v); Got (v, rest)))
[@@decreases if n < 0Z then 0Z else n]
let rec (texts_read_back @ total) (v : {v : letters list | all_texts v}) (more : t list) : {u : unit | 0Z <= long_ v && texts_read (long_ v) (texts_written v more) === Got (v, more)} =
  texts_written_def v more; long__def v; texts_read_def (long_ v) (texts_written v more); all_texts_def v;
  match v with [] -> () | e :: later -> texts_read_back later more; let w = texts_written later more in text_read_back e w

let[@def] rec names_read (n : t) (l : t list) : {r : letters option list got | match r with Not -> true | Got (v, rest) -> l === names_written v rest && long_ v = n && all_values v} =
  if n <= 0Z then (if n = 0Z then begin ghost_ (names_written_def [] l; long__def ([] : letters option list); all_values_def []); Got ([], l) end else Not)
  else
    (match name_read l with Not -> Not | Got (a, r0) ->
    (match names_read (n - 1Z) r0 with Not -> Not | Got (later, rest) -> let v = a :: later in ghost_ (names_written_def v rest; long__def v; all_values_def v); Got (v, rest)))
[@@decreases if n < 0Z then 0Z else n]
let rec (names_read_back @ total) (v : {v : letters option list | all_values v}) (more : t list) : {u : unit | 0Z <= long_ v && names_read (long_ v) (names_written v more) === Got (v, more)} =
  names_written_def v more; long__def v; names_read_def (long_ v) (names_written v more); all_values_def v;
  match v with [] -> () | e :: later -> names_read_back later more; let w = names_written later more in name_read_back e w

let[@def] rec maybes_read (n : t) (l : t list) : {r : t option list got | match r with Not -> true | Got (v, rest) -> l === maybes_written v rest && long_ v = n} =
  if n <= 0Z then (if n = 0Z then begin ghost_ (maybes_written_def [] l; long__def ([] : t option list)); Got ([], l) end else Not)
  else
    (match maybe_read l with Not -> Not | Got (a, r0) ->
    (match maybes_read (n - 1Z) r0 with Not -> Not | Got (later, rest) -> let v = a :: later in ghost_ (maybes_written_def v rest; long__def v); Got (v, rest)))
[@@decreases if n < 0Z then 0Z else n]
let rec (maybes_read_back @ total) (v : t option list) (more : t list) : {u : unit | 0Z <= long_ v && maybes_read (long_ v) (maybes_written v more) === Got (v, more)} =
  maybes_written_def v more; long__def v; maybes_read_def (long_ v) (maybes_written v more);
  match v with [] -> () | e :: later -> maybes_read_back later more; let w = maybes_written later more in maybe_read_back e w

(* {1 Outlines} *)

let[@def] rec corners_read (n : t) (l : t list) : {r : corner list got | match r with Not -> true | Got (v, rest) -> l === corners_asked v rest && long_ v = n} =
  if n <= 0Z then (if n = 0Z then begin ghost_ (corners_asked_def [] l; long__def ([] : corner list)); Got ([], l) end else Not)
  else
    (match l with [] -> Not | x :: r0 ->
    (match r0 with [] -> Not | y :: r1 ->
    (match corners_read (n - 1Z) r1 with Not -> Not | Got (later, rest) -> let v = { x; y } :: later in ghost_ (corners_asked_def v rest; long__def v); Got (v, rest))))
[@@decreases if n < 0Z then 0Z else n]
let rec (corners_read_back @ total) (v : corner list) (more : t list) : {u : unit | 0Z <= long_ v && corners_read (long_ v) (corners_asked v more) === Got (v, more)} =
  corners_asked_def v more; long__def v; corners_read_def (long_ v) (corners_asked v more);
  match v with [] -> () | e :: later -> corners_read_back later more

let[@def] ring_read (l : t list) : {r : ring got | match r with Not -> true | Got (v, rest) -> l === long_ v :: corners_asked v rest} =
  match l with [] -> Not | n :: later -> (match corners_read n later with Not -> Not | Got (v, rest) -> Got (v, rest))
let (ring_read_back @ total) (v : ring) (more : t list) : {u : unit | ring_read (long_ v :: corners_asked v more) === Got (v, more)} = ring_read_def (long_ v :: corners_asked v more); corners_read_back v more

let[@def] rec rings_read (n : t) (l : t list) : {r : ring list got | match r with Not -> true | Got (v, rest) -> l === rings_asked v rest && long_ v = n} =
  if n <= 0Z then (if n = 0Z then begin ghost_ (rings_asked_def [] l; long__def ([] : ring list)); Got ([], l) end else Not)
  else
    (match ring_read l with Not -> Not | Got (a, r0) ->
    (match rings_read (n - 1Z) r0 with Not -> Not | Got (later, rest) -> let v = a :: later in ghost_ (rings_asked_def v rest; long__def v); Got (v, rest)))
[@@decreases if n < 0Z then 0Z else n]
let rec (rings_read_back @ total) (v : ring list) (more : t list) : {u : unit | 0Z <= long_ v && rings_read (long_ v) (rings_asked v more) === Got (v, more)} =
  rings_asked_def v more; long__def v; rings_read_def (long_ v) (rings_asked v more);
  match v with [] -> () | e :: later -> rings_read_back later more; let w = rings_asked later more in ring_read_back e w

let[@def] part_read (l : t list) : {r : part got | match r with Not -> true | Got (v, rest) -> l === long_ v :: rings_asked v rest} =
  match l with [] -> Not | n :: later -> (match rings_read n later with Not -> Not | Got (v, rest) -> Got (v, rest))
let (part_read_back @ total) (v : part) (more : t list) : {u : unit | part_read (long_ v :: rings_asked v more) === Got (v, more)} = part_read_def (long_ v :: rings_asked v more); rings_read_back v more

let[@def] rec parts_read (n : t) (l : t list) : {r : part list got | match r with Not -> true | Got (v, rest) -> l === parts_asked v rest && long_ v = n} =
  if n <= 0Z then (if n = 0Z then begin ghost_ (parts_asked_def [] l; long__def ([] : part list)); Got ([], l) end else Not)
  else
    (match part_read l with Not -> Not | Got (a, r0) ->
    (match parts_read (n - 1Z) r0 with Not -> Not | Got (later, rest) -> let v = a :: later in ghost_ (parts_asked_def v rest; long__def v); Got (v, rest)))
[@@decreases if n < 0Z then 0Z else n]
let rec (parts_read_back @ total) (v : part list) (more : t list) : {u : unit | 0Z <= long_ v && parts_read (long_ v) (parts_asked v more) === Got (v, more)} =
  parts_asked_def v more; long__def v; parts_read_def (long_ v) (parts_asked v more);
  match v with [] -> () | e :: later -> parts_read_back later more; let w = parts_asked later more in part_read_back e w

let[@def] outline_read (l : t list) : {r : outline got | match r with Not -> true | Got (v, rest) -> l === long_ v :: parts_asked v rest} =
  match l with [] -> Not | n :: later -> (match parts_read n later with Not -> Not | Got (v, rest) -> Got (v, rest))
let (outline_read_back @ total) (v : outline) (more : t list) : {u : unit | outline_read (long_ v :: parts_asked v more) === Got (v, more)} = outline_read_def (long_ v :: parts_asked v more); parts_read_back v more

(* {1 Lists of classes and rows} *)

let[@def] cell_read (l : t list) : {r : t option list got | match r with Not -> true | Got (v, rest) -> l === long_ v :: maybes_written v rest} =
  match l with [] -> Not | n :: later -> (match maybes_read n later with Not -> Not | Got (v, rest) -> Got (v, rest))
let (cell_read_back @ total) (v : t option list) (more : t list) : {u : unit | cell_read (long_ v :: maybes_written v more) === Got (v, more)} = cell_read_def (long_ v :: maybes_written v more); maybes_read_back v more

let[@def] rec lists_read (n : t) (l : t list) : {r : t option list list got | match r with Not -> true | Got (v, rest) -> l === lists_asked v rest && long_ v = n} =
  if n <= 0Z then (if n = 0Z then begin ghost_ (lists_asked_def [] l; long__def ([] : t option list list)); Got ([], l) end else Not)
  else
    (match cell_read l with Not -> Not | Got (a, r0) ->
    (match lists_read (n - 1Z) r0 with Not -> Not | Got (later, rest) -> let v = a :: later in ghost_ (lists_asked_def v rest; long__def v); Got (v, rest)))
[@@decreases if n < 0Z then 0Z else n]
let rec (lists_read_back @ total) (v : t option list list) (more : t list) : {u : unit | 0Z <= long_ v && lists_read (long_ v) (lists_asked v more) === Got (v, more)} =
  lists_asked_def v more; long__def v; lists_read_def (long_ v) (lists_asked v more);
  match v with [] -> () | e :: later -> lists_read_back later more; let w = lists_asked later more in cell_read_back e w

let[@def] cells_read (l : t list) : {r : t option list list got | match r with Not -> true | Got (v, rest) -> l === long_ v :: lists_asked v rest} =
  match l with [] -> Not | n :: later -> (match lists_read n later with Not -> Not | Got (v, rest) -> Got (v, rest))
let (cells_read_back @ total) (v : t option list list) (more : t list) : {u : unit | cells_read (long_ v :: lists_asked v more) === Got (v, more)} = cells_read_def (long_ v :: lists_asked v more); lists_read_back v more

(* {1 Tables} *)

let[@def] values_read (l : t list) : {r : letters option list got | match r with Not -> true | Got (v, rest) -> l === long_ v :: names_written v rest && all_values v} =
  match l with [] -> Not | n :: later -> (match names_read n later with Not -> Not | Got (v, rest) -> Got (v, rest))
let (values_read_back @ total) (v : {v : letters option list | all_values v}) (more : t list) : {u : unit | values_read (long_ v :: names_written v more) === Got (v, more)} = values_read_def (long_ v :: names_written v more); names_read_back v more

let[@def] rec lines_read (n : t) (l : t list) : {r : table_line list got | match r with Not -> true | Got (v, rest) -> l === lines_asked v rest && long_ v = n && all_lines v} =
  if n <= 0Z then (if n = 0Z then begin ghost_ (lines_asked_def [] l; long__def ([] : table_line list); all_lines_def []); Got ([], l) end else Not)
  else
    (match name_read l with Not -> Not | Got (key, r0) ->
    (match values_read r0 with Not -> Not | Got (values, r1) ->
    (match lines_read (n - 1Z) r1 with Not -> Not | Got (later, rest) -> let v = { key; values } :: later in ghost_ (lines_asked_def v rest; long__def v; all_lines_def v); Got (v, rest))))
[@@decreases if n < 0Z then 0Z else n]
let rec (lines_read_back @ total) (v : {v : table_line list | all_lines v}) (more : t list) : {u : unit | 0Z <= long_ v && lines_read (long_ v) (lines_asked v more) === Got (v, more)} =
  lines_asked_def v more; long__def v; lines_read_def (long_ v) (lines_asked v more); all_lines_def v;
  match v with [] -> () | e :: later -> lines_read_back later more; let w = lines_asked later more in values_read_back e.values w; name_read_back e.key (long_ e.values :: names_written e.values w)

let[@def] columns_read (l : t list) : {r : letters list got | match r with Not -> true | Got (v, rest) -> l === long_ v :: texts_written v rest && all_texts v} =
  match l with [] -> Not | n :: later -> (match texts_read n later with Not -> Not | Got (v, rest) -> Got (v, rest))
let (columns_read_back @ total) (v : {v : letters list | all_texts v}) (more : t list) : {u : unit | columns_read (long_ v :: texts_written v more) === Got (v, more)} = columns_read_def (long_ v :: texts_written v more); texts_read_back v more

let[@def] all_lines_read (l : t list) : {r : table_line list got | match r with Not -> true | Got (v, rest) -> l === long_ v :: lines_asked v rest && all_lines v} =
  match l with [] -> Not | n :: later -> (match lines_read n later with Not -> Not | Got (v, rest) -> Got (v, rest))
let (all_lines_read_back @ total) (v : {v : table_line list | all_lines v}) (more : t list) : {u : unit | all_lines_read (long_ v :: lines_asked v more) === Got (v, more)} = all_lines_read_def (long_ v :: lines_asked v more); lines_read_back v more

let[@def] table_read (l : t list) : {r : table got | match r with Not -> true | Got (v, rest) -> l === table_asked v rest && table_said v} =
  match columns_read l with Not -> Not | Got (columns, r) ->
    (match all_lines_read r with Not -> Not | Got (lines, rest) -> let v = { columns; lines } in ghost_ (table_asked_def v rest; table_said_def v); Got (v, rest))
let (table_read_back @ total) (v : {v : table | table_said v}) (more : t list) : {u : unit | table_read (table_asked v more) === Got (v, more)} =
  table_asked_def v more; table_said_def v; table_read_def (table_asked v more); columns_read_back v.columns (long_ v.lines :: lines_asked v.lines more); all_lines_read_back v.lines more
let[@def transparent] maybe_table_asked (v : table option) (more : t list) : t list = match v with None -> 0Z :: more | Some x -> 1Z :: table_asked x more
let[@def] maybe_table_read (l : t list) : {r : table option got | match r with Not -> true | Got (v, rest) -> l === maybe_table_asked v rest && (match v with None -> true | Some x -> table_said x)} =
  match l with
  | [] -> Not
  | n :: later -> if n = 0Z then Got (None, later) else if n = 1Z then (match table_read later with Not -> Not | Got (x, rest) -> Got (Some x, rest)) else Not
let (maybe_table_read_back @ total) (v : {v : table option | match v with None -> true | Some x -> table_said x}) (more : t list) : {u : unit | maybe_table_read (maybe_table_asked v more) === Got (v, more)} =
  maybe_table_read_def (maybe_table_asked v more); match v with None -> () | Some x -> table_read_back x more

let[@def] rec tables_read (n : t) (l : t list) : {r : table option list got | match r with Not -> true | Got (v, rest) -> l === tables_asked v rest && long_ v = n && tables_said v} =
  if n <= 0Z then (if n = 0Z then begin ghost_ (tables_asked_def [] l; long__def ([] : table option list); tables_said_def []); Got ([], l) end else Not)
  else
    (match maybe_table_read l with Not -> Not | Got (a, r0) ->
    (match tables_read (n - 1Z) r0 with Not -> Not | Got (later, rest) -> let v = a :: later in ghost_ (tables_asked_def v rest; long__def v; tables_said_def v); Got (v, rest)))
[@@decreases if n < 0Z then 0Z else n]
let rec (tables_read_back @ total) (v : {v : table option list | tables_said v}) (more : t list) : {u : unit | 0Z <= long_ v && tables_read (long_ v) (tables_asked v more) === Got (v, more)} =
  tables_asked_def v more; long__def v; tables_read_def (long_ v) (tables_asked v more); tables_said_def v;
  match v with [] -> () | e :: later -> tables_read_back later more; let w = tables_asked later more in maybe_table_read_back e w

(* {1 Dates and fires} *)

let[@def] rec dates_read (n : t) (l : t list) : {r : date list got | match r with Not -> true | Got (v, rest) -> l === dates_asked v rest && long_ v = n} =
  if n <= 0Z then (if n = 0Z then begin ghost_ (dates_asked_def [] l; long__def ([] : date list)); Got ([], l) end else Not)
  else
    (match l with [] -> Not | day :: r0 ->
    (match maybe_read r0 with Not -> Not | Got (ndvi, r1) ->
    (match maybe_read r1 with Not -> Not | Got (weight, r2) ->
    (match dates_read (n - 1Z) r2 with Not -> Not | Got (later, rest) -> let v = { day; ndvi; weight } :: later in ghost_ (dates_asked_def v rest; long__def v); Got (v, rest)))))
[@@decreases if n < 0Z then 0Z else n]
let rec (dates_read_back @ total) (v : date list) (more : t list) : {u : unit | 0Z <= long_ v && dates_read (long_ v) (dates_asked v more) === Got (v, more)} =
  dates_asked_def v more; long__def v; dates_read_def (long_ v) (dates_asked v more);
  match v with [] -> () | e :: later -> dates_read_back later more; let w = dates_asked later more in maybe_read_back e.weight w; maybe_read_back e.ndvi (maybe_written e.weight w)

let[@def] rec fires_read (n : t) (l : t list) : {r : fire list got | match r with Not -> true | Got (v, rest) -> l === fires_asked v rest && long_ v = n} =
  if n <= 0Z then (if n = 0Z then begin ghost_ (fires_asked_def [] l; long__def ([] : fire list)); Got ([], l) end else Not)
  else
    (match l with [] -> Not | inside :: r0 ->
    (match maybe_read r0 with Not -> Not | Got (power, r1) ->
    (match maybe_read r1 with Not -> Not | Got (peak, r2) ->
    (match maybe_read r2 with Not -> Not | Got (days, r3) ->
    (match fires_read (n - 1Z) r3 with Not -> Not | Got (later, rest) -> let v = { inside; power; peak; days } :: later in ghost_ (fires_asked_def v rest; long__def v); Got (v, rest))))))
[@@decreases if n < 0Z then 0Z else n]
let rec (fires_read_back @ total) (v : fire list) (more : t list) : {u : unit | 0Z <= long_ v && fires_read (long_ v) (fires_asked v more) === Got (v, more)} =
  fires_asked_def v more; long__def v; fires_read_def (long_ v) (fires_asked v more);
  match v with [] -> () | e :: later -> fires_read_back later more; let w = fires_asked later more in maybe_read_back e.days w; maybe_read_back e.peak (maybe_written e.days w); maybe_read_back e.power (maybe_written e.peak (maybe_written e.days w))

(* {1 Questions}  A line has nothing behind the question. *)

(* Vox takes a question that can be missing in a statement only after a statement about a question itself. *)
let (question_itself @ total) (q : question) : {u : unit | q === q} = ()
let[@def transparent] is_mark (v : t) : bool = v = 0Z || v = 1Z
let[@def] read_cells (l : t list) : {r : question option | match r with None -> true | Some q -> 2Z :: l === asked q && is_question q} =
  match l with
  | a :: b :: side :: least_part :: later ->
    if not (is_mark a && is_mark b) then None
    else
      (match outline_read later with
       | Got (land_, []) -> let q = Cells { by_parts = (a = 1Z); fill = (b = 1Z); side; least_part; land_ } in ghost_ (one_if_def (a = 1Z); one_if_def (b = 1Z); asked_def q; is_question_def q); Some q
       | _ -> None)
  | _ -> None
let[@def] read_crops (l : t list) : {r : question option | match r with None -> true | Some q -> 3Z :: l === asked q && is_question q} =
  match l with
  | [] -> None
  | over :: later ->
    (match list_read later with Not -> None | Got (crops, r) ->
      (match cells_read r with Got (cells, []) -> let q = Crops (over, crops, cells) in ghost_ (asked_def q; is_question_def q); Some q | _ -> None))
let[@def] read_tables (l : t list) : {r : question option | match r with None -> true | Some q -> 4Z :: l === asked q && is_question q} =
  match l with
  | a :: b :: c :: later ->
    if not (is_mark a && is_mark b && is_mark c) then None
    else
      (match table_read later with
       | Got (first_table, n :: r) ->
         (match tables_read n r with
          | Got (others, []) ->
            let q = Tables { outer = (a = 1Z); refuse = (b = 1Z); latest = (c = 1Z); first_table; others } in ghost_ (one_if_def (a = 1Z); one_if_def (b = 1Z); one_if_def (c = 1Z); asked_def q; is_question_def q); Some q
          | _ -> None)
       | _ -> None)
  | _ -> None
let[@def] read_pixel (l : t list) : {r : question option | match r with None -> true | Some q -> 5Z :: l === asked q && is_question q} =
  match l with [ a; b; d; e ] -> let q = Pixel (a, b, d, e) in ghost_ (asked_def q; is_question_def q); Some q | _ -> None
let[@def] tie_read (v : t) : {r : tie option | match r with None -> true | Some k -> v = tie_code k} =
  ghost_ (tie_code_def Low; tie_code_def Middle; tie_code_def Late; tie_code_def Leave); if v = 0Z then Some Low else if v = 1Z then Some Middle else if v = 2Z then Some Late else if v = 3Z then Some Leave else None
let[@def] read_years (l : t list) : {r : question option | match r with None -> true | Some q -> 6Z :: l === asked q && is_question q} =
  match l with
  | a :: b :: years :: later ->
    if not (is_mark a) then None
    else
      (match tie_read b with None -> None | Some tie ->
        (match cells_read later with
         | Got (pixels, []) ->
           if rows_even (if years < 0Z then 0Z else years) pixels then begin let q = Years (a = 1Z, tie, years, pixels) in ghost_ (one_if_def (a = 1Z); asked_def q; is_question_def q); Some q end else None
         | _ -> None))
  | _ -> None
let[@def] read_soil (l : t list) : {r : question option | match r with None -> true | Some q -> 7Z :: l === asked q && is_question q} =
  match list_read l with Not -> None | Got (wanted, r) ->
    (match cell_read r with Not -> None | Got (values, r) ->
      (match cell_read r with Got (codes, []) -> let q = Soil (wanted, values, codes) in ghost_ (asked_def q; is_question_def q); Some q | _ -> None))
let[@def] read_green (l : t list) : {r : question option | match r with None -> true | Some q -> 8Z :: l === asked q && is_question q} =
  match l with
  | a :: first_day :: last_day :: later ->
    if not (is_mark a) then None
    else
      (match list_read later with
       | Got (drop, n :: r) ->
         (match dates_read n r with
          | Got (dates, []) -> let q = Greenness { closed = (a = 1Z); first_day; last_day; drop; dates } in ghost_ (one_if_def (a = 1Z); asked_def q; is_question_def q); Some q
          | _ -> None)
       | _ -> None)
  | _ -> None
let[@def] read_fires (l : t list) : {r : question option | match r with None -> true | Some q -> 9Z :: l === asked q && is_question q} =
  match l with
  | years :: least_days :: n :: later -> (match fires_read n later with Got (pixels, []) -> let q = Fires (years, least_days, pixels) in ghost_ (asked_def q; is_question_def q); Some q | _ -> None)
  | _ -> None
let[@def] read_profile (l : t list) : {r : question option | match r with None -> true | Some q -> 10Z :: l === asked q && is_question q} =
  match text_read l with Got (text, []) -> let q = Profile text in ghost_ (asked_def q; is_question_def q); Some q | _ -> None
let[@def] read_dry (l : t list) : {r : question option | match r with None -> true | Some q -> 11Z :: l === asked q && is_question q} =
  match maybe_read l with Got (c, []) -> let q = Dry c in ghost_ (asked_def q; is_question_def q); Some q | _ -> None
let[@def] read_slope (l : t list) : {r : question option | match r with None -> true | Some q -> 12Z :: l === asked q && is_question q} =
  match l with
  | [ n ] -> if n = 0Z then begin let q = Slope None in ghost_ (asked_def q; is_question_def q); Some q end else None
  | [ n; over_; under ] -> if n = 1Z && 0Z < under then begin let q = Slope (Some { over_; under }) in ghost_ (asked_def q; is_question_def q); Some q end else None
  | _ -> None

let[@def] read (l : t list) : {r : question option | match r with None -> true | Some q -> l === asked q && is_question q} =
  match l with
  | [] -> None
  | n :: later ->
    if n = 2Z then read_cells later else if n = 3Z then read_crops later else if n = 4Z then read_tables later else if n = 5Z then read_pixel later
    else if n = 6Z then read_years later else if n = 7Z then read_soil later else if n = 8Z then read_green later else if n = 9Z then read_fires later
    else if n = 10Z then read_profile later else if n = 11Z then read_dry later else if n = 12Z then read_slope later else None
(* What was written for a question is read as this question. *)
let (read_back @ total) (q : {q : question | is_question q}) : {u : unit | read (asked q) === Some q} =
  let l = asked q in asked_def q; is_question_def q; read_def l; one_if_def true; one_if_def false;
  match l with
  | [] -> ()
  | _ :: l ->
    match q with
    | Cells g -> read_cells_def l; outline_read_back g.land_ []
    | Crops (_, crops, cells) -> read_crops_def l; list_read_back crops (long_ cells :: lists_asked cells []); cells_read_back cells []
    | Tables j -> read_tables_def l; table_read_back j.first_table (long_ j.others :: tables_asked j.others []); tables_read_back j.others []
    | Pixel _ -> read_pixel_def l
    | Years (_, tie, years, pixels) -> read_years_def l; tie_read_def (tie_code tie); tie_code_def tie; cells_read_back pixels []
    | Soil (wanted, values, codes) -> read_soil_def l; let k = long_ codes :: maybes_written codes [] in list_read_back wanted (long_ values :: maybes_written values k); cell_read_back values k; cell_read_back codes []
    | Greenness g -> read_green_def l; list_read_back g.drop (long_ g.dates :: dates_asked g.dates []); dates_read_back g.dates []
    | Fires (_, _, pixels) -> read_fires_def l; fires_read_back pixels []
    | Profile text -> read_profile_def l; text_read_back text []
    | Dry c -> read_dry_def l; maybe_read_back c []
    | Slope _ -> read_slope_def l

(* {1 The reply to a line}  1: some word is no whole number. 2: the numbers are no question. Otherwise 0 and then the answer, or the reason why it is
   refused, which is never 0, 1 or 2. *)
let[@def] reply (l : t list option) : t list =
  match l with
  | None -> [ 1Z ]
  | Some l -> (match read l with None -> [ 2Z ] | Some q -> (match refusal q with [] -> 0Z :: answer q | why -> why))
