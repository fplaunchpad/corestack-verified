(* A question from the numbers of its line, why it is refused, and its answer. Definition. README.md has the same as tables. *)
open Bigint
open Rule_spec

type question =
  | Weeks of t * t * empty * t * t list                    (* onset, crop, empty, how many labels, the labels *)
  | Index of index * limits * empty * t * t list           (* how many windows, their values *)
  | Marks of t * t list                                    (* how many windows, their marks *)
  | Area of percent
  | Season of season * t                                   (* how many windows are given *)
  | Named of cause

(* {1 Reading} *)

let[@def] choice (v : t) : bool = v = 0Z || v = 1Z
let[@def] empty_of (v : t) : empty = if v = 1Z then Filled else Missing
let[@def] limits_of (v : t) : limits = if v = 1Z then Manual else Script
let[@def] index_of (v : t) : index = if v = 1Z then Vci else if v = 2Z then Mai else Spi

(* Five numbers for each window. *)
type windows_read = Windows of window list | Unfit
let[@def] rec windows_of (n : t) (l : t list) : windows_read =
  if n <= 0Z then (match l with [] -> Windows [] | _ -> Unfit)
  else match l with
    | dry :: scanty :: spi :: vci :: mai :: rest -> (match windows_of (n - 1Z) rest with Windows w -> Windows ({ dry; scanty; spi; vci; mai } :: w) | Unfit -> Unfit)
    | _ -> Unfit
[@@decreases if n < 0Z then 0Z else n]

(* The first number says which question it is. Nothing when the numbers are no question. *)
let[@def] read (l : t list) : question option =
  match l with
  | [] -> None
  | kind :: l ->
    if kind = 1Z then
      (match l with onset :: crop :: empty :: n :: labels -> if choice empty && n = length labels then Some (Weeks (onset, crop, empty_of empty, n, labels)) else None | _ -> None)
    else if kind = 2Z then
      (match l with
       | index :: limits :: empty :: n :: values ->
         if 1Z <= index && index <= 3Z && choice limits && choice empty && n = length values then Some (Index (index_of index, limits_of limits, empty_of empty, n, values)) else None
       | _ -> None)
    else if kind = 3Z then (match l with n :: marks -> if n = length marks then Some (Marks (n, marks)) else None | _ -> None)
    else if kind = 4Z then
      (match l with
       | [ is_there ] -> if is_there = 0Z then Some (Area No_percent) else None
       | [ is_there; p; q ] -> if is_there = 1Z then Some (Area (Percent (p, q))) else None
       | _ -> None)
    else if kind = 5Z then
      (match l with
       | onset :: crop :: sown :: usual :: least :: top :: n :: rest ->
         if n < 0Z then None else (match windows_of n rest with Windows windows -> Some (Season ({ onset; crop; sown; usual; least; top; windows }, n)) | Unfit -> None)
       | _ -> None)
    else if kind = 6Z then
      (match l with
       | [ cls; is_dry; is_scanty; is_low; of_vci; of_mai; of_sown ] -> Some (Named { cls; is_dry; is_scanty; is_low; of_vci; of_mai; of_sown })
       | _ -> None)
    else None

(* {1 Refusals}  The first reason that holds, in the order of the rule, and 0 when there is none. *)

let[@def] rec all_from_to (low : t) (high : t) (l : t list) : bool = match l with [] -> true | v :: rest -> low <= v && v <= high && all_from_to low high rest
let[@def] is_onset (v : t) : bool = v = -1Z || (19Z <= v && v <= 43Z)
let[@def] rec flags_right (l : window list) : bool = match l with [] -> true | w :: rest -> choice w.dry && choice w.scanty && flags_right rest
let[@def] window_right (w : window) : bool =
  ((-100_000Z <= w.spi && w.spi <= 100_000Z) || w.spi = -1_000_000Z) && -1Z <= w.vci && w.vci <= 10_000Z && -1Z <= w.mai && w.mai <= 100_000Z
let[@def] rec values_right (l : window list) : bool = match l with [] -> true | w :: rest -> window_right w && values_right rest
let[@def] is_area (v : t) : bool = -1Z <= v && v <= 100_000_000_000_000_000Z
let[@def] is_level (v : t) : bool = 0Z <= v && v <= 2Z

let[@def] refusal (q : question) : t =
  match q with
  | Weeks (onset, crop, _, n, labels) ->
    if n <> 25Z || not (all_from_to 0Z 3Z labels) then 10Z else if not (is_onset onset) then 11Z else if not (choice crop) then 12Z else 0Z
  | Index (_, _, _, n, _) -> if n < 1Z || 60Z < n then 20Z else 0Z
  | Marks (n, marks) -> if n < 1Z || 60Z < n then 30Z else if not (all_from_to 0Z 1Z marks) then 31Z else 0Z
  | Area p -> (match p with No_percent -> 0Z | Percent (_, q) -> if q < 1Z then 40Z else 0Z)
  | Season (s, n) ->
    if n <> 22Z then 50Z
    else if not (is_onset s.onset) then 51Z
    else if not (choice s.crop && flags_right s.windows) then 52Z
    else if not (values_right s.windows && is_area s.sown && is_area s.usual) then 53Z
    else if s.least < 0Z || 25Z < s.least then 54Z
    else if s.top < 1Z || 22Z < s.top then 55Z
    else 0Z
  | Named c ->
    if c.cls < 1Z || 3Z < c.cls then 60Z
    else if not (choice c.is_dry && choice c.is_scanty && choice c.is_low) || (c.is_dry = 0Z && c.is_scanty = 0Z && c.is_low = 0Z) then 61Z
    else if not (is_level c.of_vci && is_level c.of_mai && is_level c.of_sown) then 62Z
    else 0Z

(* {1 A cause as text}  A text is a list of characters, each as its number. *)

type text = int list
let[@def] rec append (a : text) (b : text) : text = match a with [] -> b | c :: later -> c :: append later b

let[@def] class_word (cls : t) : text =
  if cls = 3Z then [ 115; 101; 118; 101; 114; 101 ] (* severe *)
  else if cls = 2Z then [ 109; 111; 100; 101; 114; 97; 116; 101 ] (* moderate *)
  else [ 109; 105; 108; 100 ] (* mild *)
let[@def] level_word (v : t) : text =
  if v = 0Z then [ 110; 111; 114; 109; 97; 108 ] (* normal *)
  else if v = 1Z then [ 109; 111; 100; 101; 114; 97; 116; 101 ] (* moderate *)
  else [ 115; 101; 118; 101; 114; 101 ] (* severe *)
let[@def] plus (u : unit) : text = [ 32; 43; 32 ]
let[@def] dry_words (u : unit) : text = [ 100; 114; 121; 32; 115; 112; 101; 108; 108 ] (* dry spell *)
let[@def] scanty_words (u : unit) : text = [ 115; 99; 97; 110; 116; 121; 32; 114; 97; 105; 110 ] (* scanty rain *)
let[@def] spi_word (u : unit) : text = [ 83; 80; 73 ] (* SPI *)
let[@def] trigger_words (dry : bool) (scanty : bool) (low : bool) : text =
  let first = if dry then dry_words () else [] in
  let two = if not scanty then first else if dry then append first (append (plus ()) (scanty_words ())) else scanty_words () in
  if not low then two else if dry || scanty then append two (append (plus ()) (spi_word ())) else spi_word ()
let[@def] cause_text (c : cause) : text =
  append (class_word c.cls) (append [ 58; 32 ] (append (trigger_words (c.is_dry = 1Z) (c.is_scanty = 1Z) (c.is_low = 1Z))
    (append [ 59; 32; 86; 67; 73; 32 ] (* ; VCI *)  (append (level_word c.of_vci)
    (append [ 44; 32; 77; 65; 73; 32 ] (* , MAI *)  (append (level_word c.of_mai)
    (append [ 44; 32; 97; 114; 101; 97; 32; 115; 111; 119; 110; 32 ] (* , area sown *)  (level_word c.of_sown))))))))

(* {1 The answer} *)

(* A line of numbers, or 0, a blank and a text. *)
type said = Numbers of t list | Words of text

let[@def] answer (q : question) : said =
  match q with
  | Weeks (onset, crop, empty, _, labels) -> Numbers (0Z :: week_figures onset crop empty labels)
  | Index (index, limits, empty, _, values) -> Numbers (0Z :: season_class index limits empty values)
  | Marks (_, marks) -> Numbers [ 0Z; marked marks ]
  | Area p -> Numbers [ 0Z; sown_class p ]
  | Season (s, _) -> Numbers (0Z :: explained s)
  | Named c -> Words (cause_text c)

(* 1 when the line has a word that is no whole number, 2 when its numbers are no question, then the reasons of the question, and 0 before
   an answer. *)
let[@def] reply (l : t list option) : said =
  match l with
  | None -> Numbers [ 1Z ]
  | Some l -> (match read l with None -> Numbers [ 2Z ] | Some q -> let why = refusal q in if why <> 0Z then Numbers [ why ] else answer q)
