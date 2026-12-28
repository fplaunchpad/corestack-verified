(* The numbers that describe a table and a grid. [put] functions say how a thing is written, in front of the
   numbers after it, and [read] functions take it off again. *)
open Area_spec
open Tables

type words = int list

(* What was read, and the numbers after it. *)
type ('a : immutable_data) got = Nope | Got of 'a * words

(* {1 Lists}  A list is its length and then its things. A length that is no [int] is -1, which is not read. *)

let[@def] rec len : ('a : immutable_data). 'a list @ immutable total -> int = fun l ->
  match l with [] -> 0 | _ :: later -> let n = len later in if 0 <= n && n < 4_611_686_018_427_387_903 then n + 1 else -1

let[@def] rec put_things : ('a : immutable_data). ('a -> words -> words) @ total -> 'a list @ immutable total -> words -> words = fun put l rest ->
  match l with [] -> rest | v :: later -> put v (put_things put later rest)

let[@def] put_list : ('a : immutable_data). ('a -> words -> words) @ total -> 'a list @ immutable total -> words -> words = fun put l rest -> len l :: put_things put l rest

let[@def] rec read_things : ('a : immutable_data). (words -> 'a got) @ total -> int -> words -> 'a list got = fun read n w ->
  if n < 0 then Nope else if n = 0 then Got ([], w)
  else match read w with
    | Nope -> Nope
    | Got (v, w) -> (match read_things read (n - 1) w with Nope -> Nope | Got (l, w) -> Got (v :: l, w))
[@@decreases let n : int = n in if 0 < n then n else 0]

let[@def] read_list : ('a : immutable_data). (words -> 'a got) @ total -> words -> 'a list got = fun read w -> match w with [] -> Nope | n :: w -> read_things read n w

(* {1 A table} *)

let[@def] put_int (v : int) (rest : words) = v :: rest
let[@def] read_int (w : words) : int got = match w with [] -> Nope | v :: w -> Got (v, w)

let[@def] put_range (a : range) (rest : words) = a.lo :: a.hi :: rest
let[@def] read_range (w : words) : range got = match w with lo :: hi :: w -> Got ({ lo; hi }, w) | _ -> Nope

let[@def] put_test (t : test) (rest : words) = t.map :: put_list put_range t.ranges rest
let[@def] read_test (w : words) : test got =
  match w with [] -> Nope | map :: w -> (match read_list read_range w with Nope -> Nope | Got (ranges, w) -> Got ({ map; ranges }, w))

let[@def] put_selection (s : selection) (rest : words) = s.word :: put_list put_test s.tests rest
let[@def] read_selection (w : words) : selection got =
  match w with [] -> Nope | word :: w -> (match read_list read_test w with Nope -> Nope | Got (tests, w) -> Got ({ word; tests }, w))

let[@def] put_term (t : term) (rest : words) = t.weight :: put_selection t.what rest
let[@def] read_term (w : words) : term got =
  match w with [] -> Nope | weight :: w -> (match read_selection w with Nope -> Nope | Got (what, w) -> Got ({ weight; what }, w))

(* After the terms comes 0, or 1 and the selection [below]. *)
let[@def] put_below (b : selection option) (rest : words) = match b with None -> 0 :: rest | Some b -> 1 :: put_selection b rest
let[@def] read_below (w : words) : selection option got =
  match w with
  | [] -> Nope
  | flag :: w -> if flag = 0 then Got (None, w) else if flag = 1 then (match read_selection w with Nope -> Nope | Got (b, w) -> Got (Some b, w)) else Nope

let[@def] put_figure (f : figure) (rest : words) = put_list put_term f.terms (put_below f.below rest)
let[@def] read_figure (w : words) : figure got =
  match read_list read_term w with Nope -> Nope | Got (terms, w) -> (match read_below w with Nope -> Nope | Got (below, w) -> Got ({ terms; below }, w))

(* {1 The whole text}  A table of any kind has the number 0, and an entry its number in the catalogue. *)

type form = Any_table of int list * figure list | Entry of choice

let[@def] put_form (f : form) (rest : words) : words =
  match f with
  | Any_table (fill, figures) -> 0 :: put_list put_int fill (put_list put_figure figures rest)
  | Entry c -> match c with
    | Streams -> 31 :: rest
    | Ever_cropped last -> 117 :: last :: rest
    | Intensity (last, wanted) -> 118 :: last :: put_list put_int wanted rest
    | Forest_gain -> 201 :: rest
    | Forest_edge -> 208 :: rest
    | Trees_in_shrubs -> 211 :: rest
    | Density -> 214 :: 1 :: rest
    | Height -> 214 :: 2 :: rest
    | Tree_change -> 214 :: 3 :: rest
    | Soil -> 241 :: rest
    | Classes ranges -> 337 :: put_list put_range ranges rest
    | Ever_classes (n, ranges) -> 338 :: n :: put_list put_range ranges rest

let[@def] read_form (w : words) : form got =
  match w with
  | [] -> Nope
  | number :: w ->
    if number = 0 then
      (match read_list read_int w with Nope -> Nope | Got (fill, w) -> (match read_list read_figure w with Nope -> Nope | Got (figures, w) -> Got (Any_table (fill, figures), w)))
    else if number = 31 then Got (Entry Streams, w)
    else if number = 117 then (match w with [] -> Nope | last :: w -> Got (Entry (Ever_cropped last), w))
    else if number = 118 then (match w with [] -> Nope | last :: w -> (match read_list read_int w with Nope -> Nope | Got (wanted, w) -> Got (Entry (Intensity (last, wanted)), w)))
    else if number = 201 then Got (Entry Forest_gain, w)
    else if number = 208 then Got (Entry Forest_edge, w)
    else if number = 211 then Got (Entry Trees_in_shrubs, w)
    else if number = 214 then
      (match w with [] -> Nope | part :: w -> if part = 1 then Got (Entry Density, w) else if part = 2 then Got (Entry Height, w) else if part = 3 then Got (Entry Tree_change, w) else Nope)
    else if number = 241 then Got (Entry Soil, w)
    else if number = 337 then (match read_list read_range w with Nope -> Nope | Got (ranges, w) -> Got (Entry (Classes ranges), w))
    else if number = 338 then (match w with [] -> Nope | n :: w -> (match read_list read_range w with Nope -> Nope | Got (ranges, w) -> Got (Entry (Ever_classes (n, ranges)), w)))
    else Nope

(* The grid: watersheds, rows, columns, maps, and the area of a pixel of each row. *)
type job = { form : form; w : int; h : int; d : int; k : int; areas : int list }

type reading = Unread | Read of job

let[@def] put_job (j : job) : words = put_form j.form (j.w :: j.h :: j.d :: j.k :: put_things put_int j.areas [])

(* The areas are all the numbers that are left. *)
let[@def] read_job (l : words) : reading =
  match read_form l with
  | Nope -> Unread
  | Got (form, l) -> (match l with w :: h :: d :: k :: areas -> Read { form; w; h; d; k; areas } | _ -> Unread)
