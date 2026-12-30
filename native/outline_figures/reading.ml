(* From the words of a line to its question: the way back from asked_form.ml. Outlines, places and values are read by reading.ml of native/shape_chains, and the readers here are made
   as there: what was read is what was written, by the type of each, and [.._back] proves that nothing that was written is missed. *)
open Bigint
open Word_spec
open Land_spec
open Towns_spec
open Round_spec
open Named_spec
open Asked_form
open In_chains

let[@def] rec outlines_read (n : t) (l : word list) : {r : outline list Reading.got | match r with Reading.Not -> true | Reading.Got (v, rest) -> l === put_outlines v rest && many v = n} =
  if n <= 0Z then (if n = 0Z then begin ghost_ (put_outlines_def [] l; many_def ([] : outline list)); Reading.Got ([], l) end else Reading.Not)
  else (match Reading.outline_read l with Reading.Not -> Reading.Not | Reading.Got (o, m) ->
    (match outlines_read (n - 1Z) m with Reading.Not -> Reading.Not | Reading.Got (later, rest) -> let v = o :: later in ghost_ (put_outlines_def v rest; many_def v); Reading.Got (v, rest)))
[@@decreases if n < 0Z then 0Z else n]
let rec (outlines_read_back @ total) (v : outline list) (more : word list) : {u : unit | 0Z <= many v && outlines_read (many v) (put_outlines v more) === Reading.Got (v, more)} =
  put_outlines_def v more; many_def v; outlines_read_def (many v) (put_outlines v more); match v with [] -> () | o :: later -> outlines_read_back later more; Reading.outline_read_back o (put_outlines later more)

(* A question of section 2, whatever the first word is, which [question_in] looks at, one of section 3 and one of section 4. *)
let[@def] towns_read (l : word list) : {r : said | match r with Nothing -> true | Question q -> (match l with [] -> false | _ :: m -> Word (Some 2Z) :: m === asked q)} =
  match l with
  | _ :: Word (Some axis) :: Word (Some n) :: r ->
    (match outlines_read n r with Reading.Not -> Nothing | Reading.Got (region, r) ->
      (match Reading.places_list r with Reading.Got (places, []) -> let q = Towns { axis; region; places } in ghost_ (asked_def q); Question q | _ -> Nothing))
  | _ -> Nothing
let[@def] basin_read (l : word list) : {r : said | match r with Nothing -> true | Question q -> (match l with [] -> false | _ :: m -> Word (Some 3Z) :: m === asked q)} =
  match l with
  | _ :: Word (Some area) :: r ->
    (match Reading.outline_read r with Reading.Got (rim, [ Word stored ]) -> let q = Round { area; rim; stored } in ghost_ (asked_def q); Question q | _ -> Nothing)
  | _ -> Nothing

let[@def] outlines_list (l : word list) : {r : outline list Reading.got | match r with Reading.Not -> true | Reading.Got (v, rest) -> l === Word (Some (many v)) :: put_outlines v rest} =
  match l with Word (Some n) :: r -> outlines_read n r | _ -> Reading.Not
let (outlines_list_back @ total) (v : outline list) (more : word list) : {u : unit | outlines_list (Word (Some (many v)) :: put_outlines v more) === Reading.Got (v, more)} =
  outlines_list_def (Word (Some (many v)) :: put_outlines v more); outlines_read_back v more
let[@def] named_read (l : word list) : {r : said | match r with Nothing -> true | Question q -> (match l with [] -> false | _ :: m -> Word (Some 4Z) :: m === asked q)} =
  match l with
  | _ :: Word (Some margin) :: Word (Some round) :: Word (Some order) :: Word (Some least) :: Word (Some top) :: Word (Some unit_) :: r ->
    (match Reading.outline_read r with Reading.Not -> Nothing | Reading.Got (region, r) ->
      (match outlines_list r with Reading.Not -> Nothing | Reading.Got (polygons, r) ->
        (match Reading.outline_read r with Reading.Not -> Nothing | Reading.Got (ridges, r) ->
          (match Reading.places_list r with
           | Reading.Got (places, []) -> let q = Named { margin; round; order; least; top; unit_; region; polygons; ridges; places } in ghost_ (asked_def q); Question q
           | _ -> Nothing))))
  | _ -> Nothing

(* The question of a line, or none. *)
let[@def] question_in (l : word list) : {r : said | match r with Nothing -> true | Question q -> l === asked q} =
  match l with Word (Some s) :: _ -> if s = 2Z then towns_read l else if s = 3Z then basin_read l else if s = 4Z then named_read l else Nothing | _ -> Nothing
let (line_is_asked @ total) (l : word list) : {u : unit | match question_in l with Nothing -> true | Question q -> l === asked q} = let _ = question_in l in ()
let (question_back @ total) (q : question) : {u : unit | question_in (asked q) === Question q} =
  asked_def q; question_in_def (asked q);
  match q with
  | Towns s -> towns_read_def (asked q); outlines_read_back s.region (Word (Some (many s.places)) :: In_chains.Asked_form.put_places s.places []); Reading.places_list_back s.places []
  | Round b -> basin_read_def (asked q); Reading.outline_read_back b.rim [ Word b.stored ]
  | Named n ->
    named_read_def (asked q); let p = Word (Some (many n.places)) :: In_chains.Asked_form.put_places n.places [] in let w = put_outline n.ridges p in
    Reading.outline_read_back n.region (Word (Some (many n.polygons)) :: put_outlines n.polygons w); outlines_list_back n.polygons w; Reading.outline_read_back n.ridges p; Reading.places_list_back n.places []
