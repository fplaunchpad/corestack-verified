(* The parts of a question that are lists, from the numbers of its line. Definition. Each begins with how many there are. *)
open Bigint
open Letters_spec
open Region_spec

let[@def transparent] many (n : t) : t = if n < 0Z then 0Z else n

(* {1 Texts}  -1, or the number of characters and then each of them. *)

type letters_got = Bad_letters | Letters of letters * t list
let[@def] rec take_letters (n : t) (l : t list) : letters_got =
  if n <= 0Z then Letters ([], l) else match l with [] -> Bad_letters | c :: rest -> (match take_letters (n - 1Z) rest with Letters (w, more) -> Letters (c :: w, more) | Bad_letters -> Bad_letters)
[@@decreases many n]
type words_got = Bad_words | Words of words * t list
let[@def] take_words (l : t list) : words_got =
  match l with
  | [] -> Bad_words
  | n :: rest -> if n = -1Z then Words (Gone, rest) else if n < 0Z then Bad_words else (match take_letters n rest with Letters (w, more) -> Words (Text w, more) | Bad_letters -> Bad_words)
type texts_got = Bad_texts | Texts of words list * t list
let[@def] rec take_texts (n : t) (l : t list) : texts_got =
  if n <= 0Z then Texts ([], l)
  else match take_words l with
    | Bad_words -> Bad_texts
    | Words (w, rest) -> (match take_texts (n - 1Z) rest with Texts (ws, more) -> Texts (w :: ws, more) | Bad_texts -> Bad_texts)
[@@decreases many n]

(* {1 Aquifers}  Three texts and the factor. *)

type aquifers_got = Bad_aquifers | Aquifers of Rock_spec.aquifer list * t list
let[@def] rec take_aquifers (n : t) (l : t list) : aquifers_got =
  if n <= 0Z then Aquifers ([], l)
  else match take_words l with
    | Bad_words -> Bad_aquifers
    | Words (principal, l) ->
      match take_words l with
      | Bad_words -> Bad_aquifers
      | Words (major, l) ->
        match take_words l with
        | Bad_words -> Bad_aquifers
        | Words (age, l) ->
          match l with
          | [] -> Bad_aquifers
          | factor :: rest ->
            match take_aquifers (n - 1Z) rest with
            | Bad_aquifers -> Bad_aquifers
            | Aquifers (more, left) -> Aquifers ({ Rock_spec.principal; major; age; factor } :: more, left)
[@@decreases many n]

(* {1 Corners, rings and parts} *)

type path_got = Bad_path | Path of path * t list
let[@def] rec take_corners (n : t) (l : t list) : path_got =
  if n <= 0Z then Path ([], l)
  else match l with
    | x :: y :: rest -> (match take_corners (n - 1Z) rest with Path (p, more) -> Path ({ x; y } :: p, more) | Bad_path -> Bad_path)
    | _ -> Bad_path
[@@decreases many n]
type part_got = Bad_part | Part of part * t list
let[@def] rec take_paths (n : t) (l : t list) : part_got =
  if n <= 0Z then Part ([], l)
  else match l with
    | [] -> Bad_part
    | k :: rest ->
      if k < 0Z then Bad_part
      else match take_corners k rest with
        | Bad_path -> Bad_part
        | Path (p, rest) -> (match take_paths (n - 1Z) rest with Part (ps, more) -> Part (p :: ps, more) | Bad_part -> Bad_part)
[@@decreases many n]
type region_got = Bad_region | Region of region * t list
let[@def] rec take_parts (n : t) (l : t list) : region_got =
  if n <= 0Z then Region ([], l)
  else match l with
    | [] -> Bad_region
    | k :: rest ->
      if k < 0Z then Bad_region
      else match take_paths k rest with
        | Bad_part -> Bad_region
        | Part (p, rest) -> (match take_parts (n - 1Z) rest with Region (ps, more) -> Region (p :: ps, more) | Bad_region -> Bad_region)
[@@decreases many n]
(* A value and the parts of the outline. *)
type outlines_got = Bad_outlines | Outlines of Raster_spec.outline list * t list
let[@def] rec take_outlines (n : t) (l : t list) : outlines_got =
  if n <= 0Z then Outlines ([], l)
  else match l with
    | value :: k :: rest ->
      if k < 0Z then Bad_outlines
      else (match take_parts k rest with
        | Bad_region -> Bad_outlines
        | Region (parts, rest) -> (match take_outlines (n - 1Z) rest with Outlines (os, more) -> Outlines ({ Raster_spec.value; parts } :: os, more) | Bad_outlines -> Bad_outlines))
    | _ -> Bad_outlines
[@@decreases many n]
(* An order and the parts of the line. *)
type streams_got = Bad_streams | Streams of Stream_spec.stream list * t list
let[@def] rec take_streams (n : t) (l : t list) : streams_got =
  if n <= 0Z then Streams ([], l)
  else match l with
    | order :: k :: rest ->
      if k < 0Z then Bad_streams
      else (match take_paths k rest with
        | Bad_part -> Bad_streams
        | Part (paths, rest) -> (match take_streams (n - 1Z) rest with Streams (ss, more) -> Streams ({ Stream_spec.order; paths } :: ss, more) | Bad_streams -> Bad_streams))
    | _ -> Bad_streams
[@@decreases many n]
