(* From the words of a line to its question: the way back from asked_form.ml. The regions and positions are read by reading.ml of native/shape_chains, and the readers here are made
   as there: what was read is what was written, by the type of each, and [.._back] proves that nothing that was written is missed. *)
open Bigint
open Word_spec
open Land_spec
open Works_spec
open Body_spec
open Asked_form
open In_chains

let[@def] rec signs_read (n : t) (l : word list) : {r : t list Reading.got | match r with Reading.Not -> true | Reading.Got (v, rest) -> l === put_signs v rest && many v = n && In_texts.Words_spec.all_characters v} =
  if n <= 0Z then (if n = 0Z then begin ghost_ (put_signs_def [] l; many_def ([] : t list); In_texts.Words_spec.all_characters_def []); Reading.Got ([], l) end else Reading.Not)
  else match l with
    | Word (Some c) :: m ->
      if not (In_texts.Words_spec.is_character c) then Reading.Not
      else (match signs_read (n - 1Z) m with Reading.Not -> Reading.Not | Reading.Got (later, rest) -> let v = c :: later in ghost_ (put_signs_def v rest; many_def v; In_texts.Words_spec.all_characters_def v); Reading.Got (v, rest))
    | _ -> Reading.Not
[@@decreases if n < 0Z then 0Z else n]
let rec (signs_read_back @ total) (v : {v : t list | In_texts.Words_spec.all_characters v}) (more : word list) : {u : unit | 0Z <= many v && signs_read (many v) (put_signs v more) === Reading.Got (v, more)} =
  put_signs_def v more; many_def v; In_texts.Words_spec.all_characters_def v; signs_read_def (many v) (put_signs v more); match v with [] -> () | _ :: later -> signs_read_back later more

let[@def] text_read (l : word list) : {r : In_texts.Cell_spec.bag Reading.got | match r with Reading.Not -> true | Reading.Got (v, rest) -> l === put_text v rest && is_text v} =
  match l with
  | Word None :: r -> let v = In_texts.Cell_spec.Blank in ghost_ (put_text_def v r; is_text_def v); Reading.Got (v, r)
  | Word (Some n) :: r -> (match signs_read n r with Reading.Not -> Reading.Not | Reading.Got (s, rest) -> let v = In_texts.Cell_spec.Full s in ghost_ (put_text_def v rest; is_text_def v); Reading.Got (v, rest))
  | _ -> Reading.Not
let (text_read_back @ total) (v : {v : In_texts.Cell_spec.bag | is_text v}) (more : word list) : {u : unit | text_read (put_text v more) === Reading.Got (v, more)} =
  put_text_def v more; is_text_def v; text_read_def (put_text v more); match v with In_texts.Cell_spec.Blank -> () | In_texts.Cell_spec.Full s -> signs_read_back s more

let[@def] work_read (l : word list) : {r : work Reading.got | match r with Reading.Not -> true | Reading.Got (v, rest) -> l === put_place v.where (put_text v.stamp (put_text v.sort rest)) && is_text v.stamp && is_text v.sort} =
  match Reading.place_read l with Reading.Not -> Reading.Not | Reading.Got (where, m) ->
  (match text_read m with Reading.Not -> Reading.Not | Reading.Got (stamp, m) ->
  (match text_read m with Reading.Not -> Reading.Not | Reading.Got (sort, rest) -> Reading.Got ({ where; stamp; sort }, rest)))
let (work_read_back @ total) (v : {v : work | is_text v.stamp && is_text v.sort}) (more : word list) : {u : unit | work_read (put_place v.where (put_text v.stamp (put_text v.sort more))) === Reading.Got (v, more)} =
  let b = put_text v.sort more in let a = put_text v.stamp b in work_read_def (put_place v.where a); Reading.place_read_back v.where a; text_read_back v.stamp b; text_read_back v.sort more

let[@def] rec works_read (n : t) (l : word list) : {r : work list Reading.got | match r with Reading.Not -> true | Reading.Got (v, rest) -> l === put_works v rest && many v = n && are_texts v} =
  if n <= 0Z then (if n = 0Z then begin ghost_ (put_works_def [] l; many_def ([] : work list); are_texts_def []); Reading.Got ([], l) end else Reading.Not)
  else (match work_read l with Reading.Not -> Reading.Not | Reading.Got (e, m) ->
    (match works_read (n - 1Z) m with Reading.Not -> Reading.Not | Reading.Got (later, rest) -> let v = e :: later in ghost_ (put_works_def v rest; many_def v; are_texts_def v); Reading.Got (v, rest)))
[@@decreases if n < 0Z then 0Z else n]
let rec (works_read_back @ total) (v : {v : work list | are_texts v}) (more : word list) : {u : unit | 0Z <= many v && works_read (many v) (put_works v more) === Reading.Got (v, more)} =
  put_works_def v more; many_def v; are_texts_def v; works_read_def (many v) (put_works v more); match v with [] -> () | e :: later -> works_read_back later more; work_read_back e (put_works later more)

let[@def] rec rows_read (n : t) (l : word list) : {r : t option list list Reading.got | match r with Reading.Not -> true | Reading.Got (v, rest) -> l === put_rows v rest && many v = n} =
  if n <= 0Z then (if n = 0Z then begin ghost_ (put_rows_def [] l; many_def ([] : t option list list)); Reading.Got ([], l) end else Reading.Not)
  else (match Reading.values_list l with Reading.Not -> Reading.Not | Reading.Got (e, m) ->
    (match rows_read (n - 1Z) m with Reading.Not -> Reading.Not | Reading.Got (later, rest) -> let v = e :: later in ghost_ (put_rows_def v rest; many_def v); Reading.Got (v, rest)))
[@@decreases if n < 0Z then 0Z else n]
let rec (rows_read_back @ total) (v : t option list list) (more : word list) : {u : unit | 0Z <= many v && rows_read (many v) (put_rows v more) === Reading.Got (v, more)} =
  put_rows_def v more; many_def v; rows_read_def (many v) (put_rows v more); match v with [] -> () | e :: later -> rows_read_back later more; Reading.values_list_back e (put_rows later more)
let[@def] map_read (l : word list) : {r : In_shapes.Map_spec.map Reading.got | match r with Reading.Not -> true | Reading.Got (v, rest) -> l === put_map v rest} =
  match l with
  | Word (Some x0) :: Word (Some y0) :: Word (Some dx) :: Word (Some dy) :: Word (Some n) :: m ->
    (match rows_read n m with Reading.Not -> Reading.Not | Reading.Got (rows, rest) -> let v = { In_shapes.Map_spec.x0; y0; dx; dy; rows } in ghost_ (put_map_def v rest); Reading.Got (v, rest))
  | _ -> Reading.Not
let (map_read_back @ total) (v : In_shapes.Map_spec.map) (more : word list) : {u : unit | map_read (put_map v more) === Reading.Got (v, more)} =
  put_map_def v more; map_read_def (put_map v more); rows_read_back v.In_shapes.Map_spec.rows more

(* A question of section 5, whatever the first word is, which [question_read] looks at. *)
let[@def] pond_read (l : word list) : {r : said | match r with Nothing -> true | Question q -> (match l with [] -> false | _ :: m -> Word (Some 5Z) :: m === asked q) && is_said q} =
  match l with
  | _ :: Word (Some grow) :: Word (Some small) :: Word (Some touched) :: r ->
    (match Reading.outline_read r with Reading.Not -> Nothing | Reading.Got (land_, r) ->
    (match map_read r with Reading.Not -> Nothing | Reading.Got (order, r) ->
    (match map_read r with
     | Reading.Got (catchment, []) -> let q = Body { grow; small_ = small; touched; land_; order; catchment } in ghost_ (asked_def q; is_said_def q); Question q
     | _ -> Nothing)))
  | _ -> Nothing

(* And one of section 4. *)
let[@def] jobs_read (l : word list) : {r : said | match r with Nothing -> true | Question q -> (match l with [] -> false | _ :: m -> Word (Some 4Z) :: m === asked q) && is_said q} =
  match l with
  | _ :: Word (Some from) :: Word (Some upto) :: Word (Some unknown) :: Word (Some shared) :: Word (Some enough) :: r ->
    (match Reading.sheds_list r with Reading.Not -> Nothing | Reading.Got (areas, r) ->
      (match r with
       | Word (Some n) :: r ->
         (match works_read n r with
          | Reading.Got (works, []) -> let q = Works { from; upto; unknown; shared; enough; areas; works } in ghost_ (asked_def q; is_said_def q); Question q
          | _ -> Nothing)
       | _ -> Nothing))
  | _ -> Nothing

(* The question of a line, or none. *)
let[@def] question_in (l : word list) : {r : said | match r with Nothing -> true | Question q -> l === asked q && is_said q} =
  match l with Word (Some s) :: _ -> if s = 4Z then jobs_read l else if s = 5Z then pond_read l else Nothing | _ -> Nothing
let (line_is_asked @ total) (l : word list) : {u : unit | match question_in l with Nothing -> true | Question q -> l === asked q && is_said q} = let _ = question_in l in ()
let (question_back @ total) (q : {q : question | is_said q}) : {u : unit | question_in (asked q) === Question q} =
  asked_def q; is_said_def q; question_in_def (asked q);
  match q with
  | Works s -> jobs_read_def (asked q); Reading.sheds_list_back s.areas (Word (Some (many s.works)) :: put_works s.works []); works_read_back s.works []
  | Body p -> pond_read_def (asked q); let c = put_map p.catchment [] in Reading.outline_read_back p.land_ (put_map p.order c); map_read_back p.order c; map_read_back p.catchment []
