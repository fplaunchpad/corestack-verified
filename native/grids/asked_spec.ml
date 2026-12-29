(* Which numbers of a line are which: [asked] writes a question down as the numbers of its line, one after the other. A line is a question when it is what
   [asked] writes for one. The reader in reading.ml is proved to be the way back, and has no part in what is said here. *)
open Bigint
open Basic_spec
open Outline_spec
open Join_spec
open Years_spec
open Series_spec
open Small_spec
open Question_spec

let[@def] tie_code (k : tie) : t = match k with Low -> 0Z | Middle -> 1Z | Late -> 2Z | Leave -> 3Z

let[@def] rec corners_asked (r : ring) (more : t list) : t list = match r with [] -> more | c :: rest -> c.x :: c.y :: corners_asked rest more
let[@def] rec rings_asked (p : part) (more : t list) : t list = match p with [] -> more | r :: rest -> long_ r :: corners_asked r (rings_asked rest more)
let[@def] rec parts_asked (o : outline) (more : t list) : t list = match o with [] -> more | p :: rest -> long_ p :: rings_asked p (parts_asked rest more)
(* Lists of maybes, each with its own length in front. *)
let[@def] rec lists_asked (l : t option list list) (more : t list) : t list = match l with [] -> more | r :: rest -> long_ r :: maybes_written r (lists_asked rest more)
let[@def] rec lines_asked (l : table_line list) (more : t list) : t list =
  match l with [] -> more | x :: rest -> name_written x.key (long_ x.values :: names_written x.values (lines_asked rest more))
let[@def] table_asked (x : table) (more : t list) : t list = long_ x.columns :: texts_written x.columns (long_ x.lines :: lines_asked x.lines more)
let[@def] rec tables_asked (l : table option list) (more : t list) : t list =
  match l with [] -> more | x :: rest -> (match x with None -> 0Z :: tables_asked rest more | Some x -> 1Z :: table_asked x (tables_asked rest more))
let[@def] rec dates_asked (l : date list) (more : t list) : t list = match l with [] -> more | x :: rest -> x.day :: maybe_written x.ndvi (maybe_written x.weight (dates_asked rest more))
let[@def] rec fires_asked (l : fire list) (more : t list) : t list =
  match l with [] -> more | x :: rest -> x.inside :: maybe_written x.power (maybe_written x.peak (maybe_written x.days (fires_asked rest more)))

(* The number of the section comes first. *)
let[@def] asked (q : question) : t list =
  match q with
  | Cells g -> 2Z :: one_if g.by_parts :: one_if g.fill :: g.side :: g.least_part :: long_ g.land_ :: parts_asked g.land_ []
  | Crops (over, crops, cells) -> 3Z :: over :: list_written crops (long_ cells :: lists_asked cells [])
  | Tables j -> 4Z :: one_if j.outer :: one_if j.refuse :: one_if j.latest :: table_asked j.first_table (long_ j.others :: tables_asked j.others [])
  | Pixel (a, b, d, e) -> [ 5Z; a; b; d; e ]
  | Years (skip, tie, years, pixels) -> 6Z :: one_if skip :: tie_code tie :: years :: long_ pixels :: lists_asked pixels []
  | Soil (wanted, l, m) -> 7Z :: list_written wanted (long_ l :: maybes_written l (long_ m :: maybes_written m []))
  | Greenness g -> 8Z :: one_if g.closed :: g.first_day :: g.last_day :: list_written g.drop (long_ g.dates :: dates_asked g.dates [])
  | Fires (years, least_days, l) -> 9Z :: years :: least_days :: long_ l :: fires_asked l []
  | Profile text -> 10Z :: list_written text []
  | Dry c -> 11Z :: maybe_written c []
  | Slope x -> (match x with None -> [ 12Z; 0Z ] | Some x -> [ 12Z; 1Z; x.over_; x.under ])

(* {1 What is a question}  A character is one of Unicode: from 0 to 1,114,111, without 55,296 to 57,343, which stand for no character. A pixel has a class or
   a mark for each year. A fraction has a denominator above 0. *)

let[@def] is_letter (c : t) : bool = 0Z <= c && c <= 1_114_111Z && not (55_296Z <= c && c <= 57_343Z)
let[@def] rec all_letters (n : letters) : bool = match n with [] -> true | c :: rest -> is_letter c && all_letters rest
let[@def] letters_or_none (n : letters option) : bool = match n with None -> true | Some n -> all_letters n
let[@def] rec all_texts (l : letters list) : bool = match l with [] -> true | n :: rest -> all_letters n && all_texts rest
let[@def] rec all_values (l : letters option list) : bool = match l with [] -> true | n :: rest -> letters_or_none n && all_values rest
let[@def] rec all_lines (l : table_line list) : bool = match l with [] -> true | x :: rest -> letters_or_none x.key && all_values x.values && all_lines rest
let[@def] table_said (x : table) : bool = all_texts x.columns && all_lines x.lines
let[@def] rec tables_said (l : table option list) : bool = match l with [] -> true | x :: rest -> (match x with None -> true | Some x -> table_said x) && tables_said rest
let[@def] rec rows_even (years : t) (l : t option list list) : bool = match l with [] -> true | r :: rest -> long_ r = years && rows_even years rest
let[@def] is_question (q : question) : bool =
  match q with
  | Tables j -> table_said j.first_table && tables_said j.others
  | Years (_, _, years, pixels) -> rows_even (if years < 0Z then 0Z else years) pixels
  | Profile text -> all_letters text
  | Slope (Some x) -> 0Z < x.under
  | _ -> true
