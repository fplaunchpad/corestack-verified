(* A line is read as a question exactly when it is the line that this question is written with. *)
open Bigint
open Letters_spec
open Region_spec
open Read_spec
open Question_spec
open Put_spec

(* {1 Lists}  Of each: what is read is what was written, and then the rest; and what is written is read again. *)

let rec (letters_put @ total) (n : t) (l : t list) : {u : unit | match take_letters n l with Bad_letters -> true | Letters (w, rest) -> put w rest === l && length w = many n} =
  take_letters_def n l; put_def [] l; length_def [];
  if n <= 0Z then () else match l with [] -> () | c :: more -> letters_put (n - 1Z) more; (match take_letters (n - 1Z) more with Letters (w, rest) -> put_def (c :: w) rest; length_def (c :: w) | _ -> ())
[@@decreases many n]
let rec (letters_read @ total) (w : letters) (rest : t list) : {u : unit | take_letters (length w) (put w rest) === Letters (w, rest) && 0Z <= length w} =
  length_def w; put_def w rest; take_letters_def (length w) (put w rest); match w with [] -> () | _ :: more -> letters_read more rest
let (words_put @ total) (l : t list) : {u : unit | match take_words l with Bad_words -> true | Words (w, rest) -> put_words w rest === l} =
  take_words_def l; match l with [] -> () | n :: more -> letters_put n more; (match take_words l with Words (w, rest) -> put_words_def w rest | _ -> ())
let (words_read @ total) (w : words) (rest : t list) : {u : unit | take_words (put_words w rest) === Words (w, rest)} =
  put_words_def w rest; take_words_def (put_words w rest); match w with Gone -> () | Text l -> letters_read l rest
let rec (texts_put @ total) (n : t) (l : t list) : {u : unit | match take_texts n l with Bad_texts -> true | Texts (w, rest) -> put_texts w rest === l && Yield_spec.how_many w = many n} =
  take_texts_def n l; put_texts_def [] l; Yield_spec.how_many_def [];
  if n <= 0Z then () else begin
    words_put l;
    match take_words l with
    | Bad_words -> ()
    | Words (w, more) -> texts_put (n - 1Z) more; (match take_texts (n - 1Z) more with Texts (ws, rest) -> put_texts_def (w :: ws) rest; Yield_spec.how_many_def (w :: ws) | _ -> ()) end
[@@decreases many n]
let rec (texts_read @ total) (w : words list) (rest : t list) : {u : unit | take_texts (Yield_spec.how_many w) (put_texts w rest) === Texts (w, rest) && 0Z <= Yield_spec.how_many w} =
  Yield_spec.how_many_def w; put_texts_def w rest; take_texts_def (Yield_spec.how_many w) (put_texts w rest);
  match w with [] -> () | w :: more -> texts_read more rest; words_read w (put_texts more rest)

let rec (aquifers_put @ total) (n : t) (l : t list) : {u : unit | match take_aquifers n l with Bad_aquifers -> true | Aquifers (w, rest) -> put_aquifers w rest === l && Rock_spec.aquifers w = many n} =
  take_aquifers_def n l; put_aquifers_def [] l; Rock_spec.aquifers_def [];
  if n <= 0Z then () else begin
    words_put l;
    match take_words l with
    | Bad_words -> ()
    | Words (_, l) -> words_put l;
      match take_words l with
      | Bad_words -> ()
      | Words (_, l) -> words_put l;
        match take_words l with
        | Bad_words -> ()
        | Words (_, l) ->
          match l with [] -> () | _ :: more -> aquifers_put (n - 1Z) more; (match take_aquifers n l with _ -> ()) end;
  match take_aquifers n l with Aquifers (w, rest) -> put_aquifers_def w rest; Rock_spec.aquifers_def w | Bad_aquifers -> ()
[@@decreases many n]
let rec (aquifers_read @ total) (w : Rock_spec.aquifer list) (rest : t list) : {u : unit | take_aquifers (Rock_spec.aquifers w) (put_aquifers w rest) === Aquifers (w, rest) && 0Z <= Rock_spec.aquifers w} =
  Rock_spec.aquifers_def w; put_aquifers_def w rest; take_aquifers_def (Rock_spec.aquifers w) (put_aquifers w rest);
  match w with
  | [] -> ()
  | a :: more ->
    aquifers_read more rest; let l = a.Rock_spec.factor :: put_aquifers more rest in
    words_read a.Rock_spec.age l; let l = put_words a.Rock_spec.age l in
    words_read a.Rock_spec.major l; words_read a.Rock_spec.principal (put_words a.Rock_spec.major l)

let rec (corners_put @ total) (n : t) (l : t list) : {u : unit | match take_corners n l with Bad_path -> true | Path (w, rest) -> put_corners w rest === l && corners w = many n} =
  take_corners_def n l; put_corners_def [] l; corners_def [];
  if n <= 0Z then () else match l with x :: y :: more -> corners_put (n - 1Z) more; (match take_corners (n - 1Z) more with Path (w, rest) -> put_corners_def ({ x; y } :: w) rest; corners_def ({ x; y } :: w) | _ -> ()) | _ -> ()
[@@decreases many n]
let rec (corners_read @ total) (w : path) (rest : t list) : {u : unit | take_corners (corners w) (put_corners w rest) === Path (w, rest) && 0Z <= corners w} =
  corners_def w; put_corners_def w rest; take_corners_def (corners w) (put_corners w rest); match w with [] -> () | _ :: more -> corners_read more rest
let rec (paths_put @ total) (n : t) (l : t list) : {u : unit | match take_paths n l with Bad_part -> true | Part (w, rest) -> put_paths w rest === l && paths w = many n} =
  take_paths_def n l; put_paths_def [] l; paths_def [];
  if n <= 0Z then () else match l with
    | [] -> ()
    | k :: more -> corners_put k more;
      match take_corners k more with
      | Bad_path -> ()
      | Path (p, more) -> paths_put (n - 1Z) more; (match take_paths (n - 1Z) more with Part (ps, rest) -> put_paths_def (p :: ps) rest; paths_def (p :: ps) | _ -> ())
[@@decreases many n]
let rec (paths_read @ total) (w : part) (rest : t list) : {u : unit | take_paths (paths w) (put_paths w rest) === Part (w, rest) && 0Z <= paths w} =
  paths_def w; put_paths_def w rest; take_paths_def (paths w) (put_paths w rest); match w with [] -> () | p :: more -> paths_read more rest; corners_read p (put_paths more rest)
let rec (parts_put @ total) (n : t) (l : t list) : {u : unit | match take_parts n l with Bad_region -> true | Region (w, rest) -> put_parts w rest === l && parts w = many n} =
  take_parts_def n l; put_parts_def [] l; parts_def [];
  if n <= 0Z then () else match l with
    | [] -> ()
    | k :: more -> paths_put k more;
      match take_paths k more with
      | Bad_part -> ()
      | Part (p, more) -> parts_put (n - 1Z) more; (match take_parts (n - 1Z) more with Region (ps, rest) -> put_parts_def (p :: ps) rest; parts_def (p :: ps) | _ -> ())
[@@decreases many n]
let rec (parts_read @ total) (w : region) (rest : t list) : {u : unit | take_parts (parts w) (put_parts w rest) === Region (w, rest) && 0Z <= parts w} =
  parts_def w; put_parts_def w rest; take_parts_def (parts w) (put_parts w rest); match w with [] -> () | p :: more -> parts_read more rest; paths_read p (put_parts more rest)
let rec (outlines_put @ total) (n : t) (l : t list) : {u : unit | match take_outlines n l with Bad_outlines -> true | Outlines (w, rest) -> put_outlines w rest === l && outlines w = many n} =
  take_outlines_def n l; put_outlines_def [] l; outlines_def [];
  if n <= 0Z then () else match l with
    | value :: k :: more -> parts_put k more;
      (match take_parts k more with
      | Bad_region -> ()
      | Region (parts, more) -> outlines_put (n - 1Z) more; let o = { Raster_spec.value; parts } in
        (match take_outlines (n - 1Z) more with Outlines (os, rest) -> put_outlines_def (o :: os) rest; outlines_def (o :: os) | _ -> ()))
    | _ -> ()
[@@decreases many n]
let rec (outlines_read @ total) (w : Raster_spec.outline list) (rest : t list) : {u : unit | take_outlines (outlines w) (put_outlines w rest) === Outlines (w, rest) && 0Z <= outlines w} =
  outlines_def w; put_outlines_def w rest; take_outlines_def (outlines w) (put_outlines w rest);
  match w with [] -> () | o :: more -> outlines_read more rest; parts_read o.Raster_spec.parts (put_outlines more rest)
let rec (streams_put @ total) (n : t) (l : t list) : {u : unit | match take_streams n l with Bad_streams -> true | Streams (w, rest) -> put_streams w rest === l && streams w = many n} =
  take_streams_def n l; put_streams_def [] l; streams_def [];
  if n <= 0Z then () else match l with
    | order :: k :: more -> paths_put k more;
      (match take_paths k more with
      | Bad_part -> ()
      | Part (paths, more) -> streams_put (n - 1Z) more; let s = { Stream_spec.order; paths } in
        (match take_streams (n - 1Z) more with Streams (ss, rest) -> put_streams_def (s :: ss) rest; streams_def (s :: ss) | _ -> ()))
    | _ -> ()
[@@decreases many n]
let rec (streams_read @ total) (w : Stream_spec.stream list) (rest : t list) : {u : unit | take_streams (streams w) (put_streams w rest) === Streams (w, rest) && 0Z <= streams w} =
  streams_def w; put_streams_def w rest; take_streams_def (streams w) (put_streams w rest);
  match w with [] -> () | s :: more -> streams_read more rest; paths_read s.Stream_spec.paths (put_streams more rest)
let rec (put_nothing @ total) (l : t list) : {u : unit | put l [] === l && 0Z <= length l} = put_def l []; length_def l; match l with [] -> () | _ :: rest -> put_nothing rest

(* {1 Questions} *)

let (lengths_put @ total) (l : t list) : {u : unit | match read_lengths l with None -> true | Some q -> line_of q === 2Z :: l && is_whole q} =
  read_lengths_def l; most_things_def ();
  match l with
  | _ :: _ :: _ :: _ :: _ :: rest ->
    (match rest with
     | [] -> ()
     | k :: rest -> parts_put k rest; (match take_parts k rest with Region (_, n :: rest) -> streams_put n rest; (match take_streams n rest with Streams (s, _) -> put_streams_def s [] | _ -> ()) | _ -> ()));
    (match read_lengths l with Some q -> line_of_def q; is_whole_def q | None -> ())
  | _ -> ()
let (map_put @ total) (l : t list) : {u : unit | match read_map l with None -> true | Some q -> line_of q === 3Z :: l && is_whole q} =
  read_map_def l; most_things_def (); mark_def true; mark_def false;
  match l with
  | _ :: ends :: take :: _ :: rest ->
    choice_def ends; choice_def take;
    (match rest with [] -> () | n :: rest -> outlines_put n rest);
    (match read_map l with Some q -> line_of_def q; is_whole_def q | None -> ())
  | _ -> ()
let (class_put @ total) (l : t list) : {u : unit | match read_class l with None -> true | Some q -> line_of q === 4Z :: l && is_whole q} =
  read_class_def l; mark_def true; mark_def false;
  match l with
  | how :: skip :: once :: rest ->
    choice_def how; choice_def skip; choice_def once; texts_put 3Z rest;
    (match take_texts 3Z rest with
     | Texts ([ g; n; a ], more) ->
       put_texts_def [ g; n; a ] more; put_texts_def [ n; a ] more; put_texts_def [ a ] more; put_texts_def [] more;
       (match more with [] -> () | k :: more -> aquifers_put k more; (match take_aquifers k more with Aquifers (_, _ :: may) -> put_nothing may | _ -> ()))
     | _ -> ());
    (match read_class l with Some q -> line_of_def q; is_whole_def q | None -> ())
  | _ -> ()
let (yields_put @ total) (l : t list) : {u : unit | match read_yields l with None -> true | Some q -> line_of q === 7Z :: l && is_whole q} =
  read_yields_def l; mark_def true; mark_def false;
  match l with
  | take :: n :: rest -> choice_def take; texts_put n rest; (match read_yields l with Some q -> line_of_def q; is_whole_def q | None -> ())
  | _ -> ()

(* What is read is a question that is written with this line. *)
let (read_right @ total) (l : t list) : {u : unit | match read l with None -> true | Some q -> line_of q === l && is_whole q} =
  read_def l; match l with [] -> () | _ :: rest -> lengths_put rest; map_put rest; class_put rest; yields_put rest

(* And a question is read from the line that it is written with. So a line for which nothing is read is that of no question. *)
let (put_read @ total) (q : {q : question | is_whole q}) : {u : unit | read (line_of q) === Some q} =
  let l = line_of q in is_whole_def q; line_of_def q; read_def l; most_things_def (); mark_def true; mark_def false; choice_def 0Z; choice_def 1Z;
  match q with
  | Too_many (_, l) -> (match l with _ :: rest -> read_lengths_def rest; read_map_def rest; (match rest with _ :: a :: b :: _ -> choice_def a; choice_def b | _ -> ()) | [] -> ())
  | Lengths (_, r, s) -> (match l with _ :: rest -> read_lengths_def rest | [] -> ()); streams_read s []; parts_read r (streams s :: put_streams s [])
  | Map m -> (match l with _ :: rest -> read_map_def rest | [] -> ()); outlines_read m.Raster_spec.outlines []
  | Class c ->
    (match l with _ :: rest -> read_class_def rest | [] -> ()); put_nothing c.may;
    let tail = length c.may :: c.may in aquifers_read c.list tail;
    let more = Rock_spec.aquifers c.list :: put_aquifers c.list tail in let w = [ c.group; c.name; c.age_ ] in
    texts_read w more; put_texts_def w more; put_texts_def [ c.name; c.age_ ] more; put_texts_def [ c.age_ ] more; put_texts_def [] more;
    Yield_spec.how_many_def w; Yield_spec.how_many_def [ c.name; c.age_ ]; Yield_spec.how_many_def [ c.age_ ]; Yield_spec.how_many_def []
  | Yields (_, w) -> (match l with _ :: rest -> read_yields_def rest | [] -> ()); texts_read w []
