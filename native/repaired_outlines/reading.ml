(* From the words of a line to its question: the way back from asked_form.ml. Each reader gives what it read and the words behind it, or nothing. That what it
   read is what was written is a part of its type, and [.._back] proves that nothing that was written is missed. The readers of an outline have the text of
   native/shape_chains. *)
open Bigint
open Word_spec
open Land_spec
open Asked_form

type 'a got = Not | Got of 'a * word list

let[@def] corner_read (l : word list) : {r : Area_spec.corner got | match r with Not -> true | Got (v, rest) -> l === Word (Some v.Area_spec.x) :: Word (Some v.Area_spec.y) :: rest} =
  match l with Word (Some x) :: Word (Some y) :: r -> Got ({ Area_spec.x = x; y = y }, r) | _ -> Not
let (corner_read_back @ total) (v : Area_spec.corner) (more : word list) : {u : unit | corner_read (Word (Some v.Area_spec.x) :: Word (Some v.Area_spec.y) :: more) === Got (v, more)} = corner_read_def (Word (Some v.Area_spec.x) :: Word (Some v.Area_spec.y) :: more)

let[@def] rec corners_read (n : t) (l : word list) : {r : Area_spec.corner list got | match r with Not -> true | Got (v, rest) -> l === put_corners v rest && many v = n} =
  if n <= 0Z then (if n = 0Z then begin ghost_ (put_corners_def [] l; many_def ([] : Area_spec.corner list)); Got ([], l) end else Not)
  else (match corner_read l with Not -> Not | Got (e, m) -> (match corners_read (n - 1Z) m with Not -> Not | Got (later, rest) -> let v = e :: later in ghost_ (put_corners_def v rest; many_def v); Got (v, rest)))
[@@decreases if n < 0Z then 0Z else n]
let rec (corners_read_back @ total) (v : Area_spec.corner list) (more : word list) : {u : unit | 0Z <= many v && corners_read (many v) (put_corners v more) === Got (v, more)} =
  put_corners_def v more; many_def v; corners_read_def (many v) (put_corners v more); match v with [] -> () | e :: later -> corners_read_back later more; corner_read_back e (put_corners later more)

let[@def] ring_read (l : word list) : {r : Area_spec.corner list got | match r with Not -> true | Got (v, rest) -> l === Word (Some (many v)) :: put_corners v rest} =
  match l with Word (Some n) :: r -> corners_read n r | _ -> Not
let (ring_read_back @ total) (v : Area_spec.corner list) (more : word list) : {u : unit | ring_read (Word (Some (many v)) :: put_corners v more) === Got (v, more)} = ring_read_def (Word (Some (many v)) :: put_corners v more); corners_read_back v more

let[@def] rec rings_read (n : t) (l : word list) : {r : ring list got | match r with Not -> true | Got (v, rest) -> l === put_rings v rest && many v = n} =
  if n <= 0Z then (if n = 0Z then begin ghost_ (put_rings_def [] l; many_def ([] : ring list)); Got ([], l) end else Not)
  else (match ring_read l with Not -> Not | Got (e, m) -> (match rings_read (n - 1Z) m with Not -> Not | Got (later, rest) -> let v = e :: later in ghost_ (put_rings_def v rest; many_def v); Got (v, rest)))
[@@decreases if n < 0Z then 0Z else n]
let rec (rings_read_back @ total) (v : ring list) (more : word list) : {u : unit | 0Z <= many v && rings_read (many v) (put_rings v more) === Got (v, more)} =
  put_rings_def v more; many_def v; rings_read_def (many v) (put_rings v more); match v with [] -> () | e :: later -> rings_read_back later more; ring_read_back e (put_rings later more)

let[@def] part_read (l : word list) : {r : ring list got | match r with Not -> true | Got (v, rest) -> l === Word (Some (many v)) :: put_rings v rest} =
  match l with Word (Some n) :: r -> rings_read n r | _ -> Not
let (part_read_back @ total) (v : ring list) (more : word list) : {u : unit | part_read (Word (Some (many v)) :: put_rings v more) === Got (v, more)} = part_read_def (Word (Some (many v)) :: put_rings v more); rings_read_back v more

let[@def] rec parts_read (n : t) (l : word list) : {r : part list got | match r with Not -> true | Got (v, rest) -> l === put_parts v rest && many v = n} =
  if n <= 0Z then (if n = 0Z then begin ghost_ (put_parts_def [] l; many_def ([] : part list)); Got ([], l) end else Not)
  else (match part_read l with Not -> Not | Got (e, m) -> (match parts_read (n - 1Z) m with Not -> Not | Got (later, rest) -> let v = e :: later in ghost_ (put_parts_def v rest; many_def v); Got (v, rest)))
[@@decreases if n < 0Z then 0Z else n]
let rec (parts_read_back @ total) (v : part list) (more : word list) : {u : unit | 0Z <= many v && parts_read (many v) (put_parts v more) === Got (v, more)} =
  put_parts_def v more; many_def v; parts_read_def (many v) (put_parts v more); match v with [] -> () | e :: later -> parts_read_back later more; part_read_back e (put_parts later more)

let[@def] outline_read (l : word list) : {r : outline got | match r with Not -> true | Got (v, rest) -> l === put_outline v rest} =
  match l with Word (Some n) :: r -> (match parts_read n r with Not -> Not | Got (v, rest) -> ghost_ (put_outline_def v rest); Got (v, rest)) | _ -> Not
let (outline_read_back @ total) (v : outline) (more : word list) : {u : unit | outline_read (put_outline v more) === Got (v, more)} = put_outline_def v more; outline_read_def (put_outline v more); parts_read_back v more

let[@def] land_read (l : word list) : {r : outline option got | match r with Not -> true | Got (v, rest) -> l === put_land v rest} =
  match l with Word None :: r -> ghost_ (put_land_def None r); Got (None, r) | _ -> (match outline_read l with Not -> Not | Got (v, rest) -> ghost_ (put_land_def (Some v) rest); Got (Some v, rest))
let (land_read_back @ total) (v : outline option) (more : word list) : {u : unit | land_read (put_land v more) === Got (v, more)} = put_land_def v more; land_read_def (put_land v more); (match v with None -> () | Some o -> put_outline_def o more; outline_read_back o more)

let[@def] rec lands_read (n : t) (l : word list) : {r : outline option list got | match r with Not -> true | Got (v, rest) -> l === put_lands v rest && many v = n} =
  if n <= 0Z then (if n = 0Z then begin ghost_ (put_lands_def [] l; many_def ([] : outline option list)); Got ([], l) end else Not)
  else (match land_read l with Not -> Not | Got (e, m) -> (match lands_read (n - 1Z) m with Not -> Not | Got (later, rest) -> let v = e :: later in ghost_ (put_lands_def v rest; many_def v); Got (v, rest)))
[@@decreases if n < 0Z then 0Z else n]
let rec (lands_read_back @ total) (v : outline option list) (more : word list) : {u : unit | 0Z <= many v && lands_read (many v) (put_lands v more) === Got (v, more)} =
  put_lands_def v more; many_def v; lands_read_def (many v) (put_lands v more); match v with [] -> () | e :: later -> lands_read_back later more; land_read_back e (put_lands later more)

let[@def] question_read (l : word list) : {r : said | match r with Nothing -> true | Question q -> l === asked q} =
  match l with
  | Word (Some s) :: Word (Some fill) :: Word (Some n) :: r ->
    if s = 6Z then (match lands_read n r with Got (v, []) -> let q = { fill; lands = v } in ghost_ (asked_def q); Question q | _ -> Nothing) else Nothing
  | _ -> Nothing
let[@def] question_in (l : word list) : said = question_read l
let (line_is_asked @ total) (l : word list) : {u : unit | match question_in l with Nothing -> true | Question q -> l === asked q} = question_in_def l; let _ = question_read l in ()
let (question_back @ total) (q : question) : {u : unit | question_in (asked q) === Question q} = asked_def q; question_in_def (asked q); question_read_def (asked q); lands_read_back q.lands []
