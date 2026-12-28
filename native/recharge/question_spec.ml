(* A question from the numbers of its line, why it is refused, and its answer. Definition. README.md has the same as tables. *)
open Bigint
open Letters_spec
open Yield_spec
open Rock_spec
open Region_spec
open Raster_spec
open Stream_spec
open Read_spec

type asked_rock = { how_ : how; skip_ : bool; once_ : bool; group : words; name : words; age_ : words; list : aquifer list; may : t list }
type question =
  | Too_many of t * t list                         (* sections 2 and 3, too many lines, outlines, parts, rings and corners; the reason and the line *)
  | Lengths of ground * region * stream list
  | Map of map
  | Class of asked_rock
  | Yields of Yield_spec.take * words list

(* {1 Reading}  The first number is that of the section. Nothing when the numbers are no question. *)

let[@def] choice (v : t) : bool = v = 0Z || v = 1Z
(* Sections 2 and 3 say at the beginning how many lines, outlines, parts, rings and corners there are. *)
let[@def] most_things (u : unit) : t = 100_000_000Z

let[@def] read_lengths (l : t list) : question option =
  match l with
  | kx :: ky :: area :: times :: total :: rest ->
    if most_things () < total then Some (Too_many (21Z, 2Z :: l))
    else (match rest with
      | [] -> None
      | parts :: rest ->
        if parts < 0Z then None
        else (match take_parts parts rest with
          | Region (r, n :: rest) ->
            if n < 0Z then None
            else (match take_streams n rest with
              | Streams (s, []) -> if total = size_of_region r + size_of_streams s then Some (Lengths ({ kx; ky; area; times }, r, s)) else None
              | _ -> None)
          | _ -> None))
  | _ -> None
let[@def] read_map (l : t list) : question option =
  match l with
  | side :: ends :: take :: total :: rest ->
    if not (choice ends && choice take) then None
    else if most_things () < total then Some (Too_many (31Z, 3Z :: l))
    else (match rest with
      | [] -> None
      | n :: rest ->
        if n < 0Z then None
        else (match take_outlines n rest with
          | Outlines (o, []) ->
            if total = size_of_outlines o then Some (Map { pixel_side = side; ends = (if ends = 0Z then Cut else Whole); take = (if take = 0Z then Centre else Touched); outlines = o }) else None
          | _ -> None))
  | _ -> None
let[@def] read_class (l : t list) : question option =
  match l with
  | how :: skip :: once :: rest ->
    if not (choice how && choice skip && choice once) then None
    else (match take_texts 3Z rest with
      | Texts ([ group; name; age ], n :: rest) ->
        if n < 0Z then None
        else (match take_aquifers n rest with
          | Aquifers (a, m :: may) ->
            if m = length may then Some (Class { how_ = (if how = 0Z then Word else Part); skip_ = (skip = 1Z); once_ = (once = 1Z); group; name; age_ = age; list = a; may }) else None
          | _ -> None)
      | _ -> None)
  | _ -> None
let[@def] read_yields (l : t list) : question option =
  match l with
  | take :: n :: rest -> if not (choice take) || n < 0Z then None else (match take_texts n rest with Texts (w, []) -> Some (Yields ((if take = 0Z then Yield_spec.Top else Yield_spec.Middle), w)) | _ -> None)
  | _ -> None
let[@def] read (l : t list) : question option =
  match l with
  | [] -> None
  | section :: rest ->
    if section = 2Z then read_lengths rest else if section = 3Z then read_map rest else if section = 4Z then read_class rest else if section = 7Z then read_yields rest else None

(* {1 Refusals}  The first reason that holds, in the order of the rule, and 0 when there is none. *)

let[@def] refusal (q : question) : t =
  match q with
  | Too_many (why, _) -> why
  | Lengths (g, r, s) -> stream_refusal g r s
  | Map m -> map_refusal m
  | Class c ->
    if 1_000_000Z < aquifers c.list || 1_000_000Z < length c.may || not (is_short c.group && is_short c.name && is_short c.age_ && texts_short c.list) then 41Z
    else if not (all_between (-1_000_000Z) 1_000_000Z c.may) then 42Z
    else if not (factors_right c.list) then 43Z
    else 0Z
  | Yields (_, l) -> if 1_000_000Z < how_many l || not (all_short l) then 71Z else if first_unknown l 1Z <> 0Z then 72Z else 0Z

(* {1 The answer} *)

let[@def] answer (q : question) : t list =
  match q with
  | Too_many _ -> []
  | Lengths (g, r, s) -> stream_figures g r s
  | Map m -> map_figures m
  | Class c ->
    let k = { how = c.how_; skip = c.skip_; once = c.once_ } in
    rock_figures { of_how = c.how_; groups = words_of k c.group; names = words_of k c.name; ages = words_of k c.age_ } c.may c.list
  | Yields (take, l) -> figures take l
(* What stands behind the reason: for a text that is not in the table its place. *)
let[@def] detail (q : question) (why : t) : t list = match q with Yields (_, l) when why = 72Z -> [ first_unknown l 1Z ] | _ -> []

(* 1 when the line has a word that is no whole number, 2 when its numbers are no question, then the reasons of the question, and 0 before
   an answer. *)
let[@def] reply (l : t list option) : t list =
  match l with
  | None -> [ 1Z ]
  | Some l -> (match read l with None -> [ 2Z ] | Some q -> let why = refusal q in if why <> 0Z then why :: detail q why else 0Z :: answer q)
