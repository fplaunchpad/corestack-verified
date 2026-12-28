(* A question from the words of its line, why it is refused, and its answer. Definition. README.md has the same as tables. A word is a whole number, or
   None when it is none. *)
open Bigint
open Cell_spec

type word = t option
(* A word that is no whole number is M, which no argument may be. Where it is a value, [is_odd] says so. *)
let[@def] number (w : word) : t = match w with Some v -> v | None -> m ()
let[@def] is_odd (w : word) : bool = match w with Some _ -> false | None -> true
let[@def] rec numbers (l : word list) : t list = match l with [] -> [] | w :: rest -> number w :: numbers rest
let[@def] rec some_odd (l : word list) : bool = match l with [] -> false | w :: rest -> is_odd w || some_odd rest

let[@def] rec words (l : word list) : t = match l with [] -> 0Z | _ :: rest -> 1Z + words rest
let[@def] is_zero (w : word) : bool = match w with Some v -> v = 0Z | None -> false

(* {1 The parts of a section} *)

let[@def] is_section (kind : t) : bool = 2Z <= kind && kind <= 12Z && kind <> 5Z
(* How many arguments it has. *)
let[@def] arguments (kind : t) : t =
  if kind = 3Z || kind = 8Z || kind = 11Z then 2Z else if kind = 4Z || kind = 6Z || kind = 7Z || kind = 9Z then 1Z else 0Z
let[@def] two_layers (kind : t) : bool = kind = 3Z || kind = 4Z || kind = 6Z || kind = 7Z || kind = 8Z || kind = 9Z
(* How many fields a line has in the first layer, with [n] years, and in the second. -1 is one field with a list. *)
let[@def] fields_of_first (kind : t) (n : t) : t =
  if kind = 3Z then 2Z else if kind = 6Z || kind = 11Z then n + 1Z else if kind = 7Z || kind = 10Z || kind = 12Z then -1Z else if kind = 8Z then 11Z else if kind = 9Z then 3Z else 1Z
let[@def] fields_of_second (kind : t) : t = if kind = 3Z then 4Z else if kind = 4Z || kind = 9Z then 2Z else 1Z

(* A list is one cell. *)
let[@def] cells_of_first (kind : t) (n : t) : t = let f = fields_of_first kind n in if f < 0Z then 1Z else f
let[@def] cells_of_second (kind : t) : t = if two_layers kind then fields_of_second kind else 0Z

(* {1 Reading} *)

(* [a] and [b] are the arguments, [w] is W, [asked] are the watersheds that are asked for, [n] is the number of years. *)
type section = { kind : t; a : t; b : t; w : t; asked : t list; n : t; ys : word list; one : layer; two : layer }
(* The last part of the others: some value is no whole number. *)
type question =
  | Section of section
  | Name of t * t list * bool                  (* the table, and the text *)
  | Landform of t * bool                       (* the code *)
  | Reads of t list * t list * bool            (* the marks, and the values *)
  | Writes of bool * t * t list * bool         (* whether there is a mark, the mark, and the values *)

(* The first [n] words, and the words behind them. *)
type split = Split of word list * word list | Short
let[@def] rec split (n : t) (l : word list) : split =
  if n <= 0Z then Split ([], l) else match l with [] -> Short | w :: rest -> (match split (n - 1Z) rest with Split (a, b) -> Split (w :: a, b) | Short -> Short)
[@@decreases if n < 0Z then 0Z else n]

let[@def] value_of (w : word) : value = let v = number w in if v = m () then Blank else Num v
let[@def] rec values_of (l : word list) : value list = match l with [] -> [] | w :: rest -> value_of w :: values_of rest

(* One line: its key and [f] numbers, or its key, a count and as many numbers. The count M stands for a list that is missing. *)
type line_read = Line of line * word list | No_line
let[@def] line_of (f : t) (l : word list) : line_read =
  match l with
  | [] -> No_line
  | key :: l ->
    if 0Z <= f then (match split f l with Split (a, b) -> Line ({ key = number key; fields = values_of a; odd = is_odd key || some_odd a }, b) | Short -> No_line)
    else match l with
      | Some n :: l ->
        if n = m () then Line ({ key = number key; fields = [ Blank ]; odd = is_odd key }, l)
        else if n < 0Z then No_line
        else (match split n l with Split (a, b) -> Line ({ key = number key; fields = [ Entries (numbers a) ]; odd = is_odd key || some_odd a }, b) | Short -> No_line)
      | _ -> No_line

type lines_read = Lines_of of line list * word list | No_lines
let[@def] rec lines_of (f : t) (n : t) (l : word list) : lines_read =
  if n <= 0Z then Lines_of ([], l)
  else match line_of f l with No_line -> No_lines | Line (x, l) -> (match lines_of f (n - 1Z) l with Lines_of (xs, l) -> Lines_of (x :: xs, l) | No_lines -> No_lines)
[@@decreases if n < 0Z then 0Z else n]
(* 0 for an absent layer, or 1, how many lines, and the lines. *)
type layer_read = Layer of layer * word list | No_layer
let[@def] layer_of (f : t) (l : word list) : layer_read =
  match l with
  | Some there :: l ->
    if there = 0Z then Layer (Absent, l)
    else if there = 1Z then
      (match l with Some n :: l -> if n < 0Z then No_layer else (match lines_of f n l with Lines_of (xs, l) -> Layer (Lines xs, l) | No_lines -> No_layer) | _ -> No_layer)
    else No_layer
  | _ -> No_layer

let[@def] is_empty (l : word list) : bool = match l with [] -> true | _ -> false
(* [kind a b W q n], the q watersheds that are asked for, in section 11 the n years, and the layers. An argument that the section does not have is 0. *)
let[@def] section_of (kind : t) (l : word list) : question option =
  match l with
  | a :: b :: w :: Some q :: Some n :: l ->
    let has_years = kind = 6Z || kind = 11Z in
    if (arguments kind < 1Z && not (is_zero a)) || (arguments kind < 2Z && not (is_zero b)) || q < 1Z || n < 0Z || (not has_years && n <> 0Z) then None
    else
      (match split q l with
       | Short -> None
       | Split (asked, l) ->
         (match split (if kind = 11Z then n else 0Z) l with
          | Short -> None
          | Split (ys, l) ->
            (match layer_of (fields_of_first kind n) l with
             | No_layer -> None
             | Layer (one, l) ->
               let section (two : layer) = Section { kind; a = number a; b = number b; w = number w; asked = numbers asked; n; ys; one; two } in
               if two_layers kind then (match layer_of (fields_of_second kind) l with Layer (two, l) -> if is_empty l then Some (section two) else None | No_layer -> None)
               else if is_empty l then Some (section Absent) else None)))
  | _ -> None

(* A column of values as two words each: 1 and the value, or 0 and any word for a blank. *)
type column = Column of t list | No_column
let[@def] rec column (l : word list) : column =
  match l with
  | [] -> Column []
  | Some there :: x :: rest ->
    if there = 0Z || there = 1Z then (match column rest with Column xs -> Column ((if there = 1Z then number x else m ()) :: xs) | No_column -> No_column) else No_column
  | _ -> No_column

let[@def] read (l : word list) : question option =
  match l with
  | Some kind :: l ->
    if is_section kind then section_of kind l
    else if kind = 5Z then
      (match l with table :: Some n :: text -> if n = words text then Some (Name (number table, numbers text, some_odd text)) else None | _ -> None)
    else if kind = 51Z then (match l with [ code ] -> Some (Landform (number code, is_odd code)) | _ -> None)
    else if kind = 21Z then
      (match l with
       | Some n :: l ->
         if n < 0Z then None
         else
           (match split n l with
            | Split (marks, Some n :: l) -> if words l = 2Z * n then (match column l with Column xs -> Some (Reads (numbers marks, xs, some_odd l)) | No_column -> None) else None
            | _ -> None)
       | _ -> None)
    else if kind = 22Z then
      (match l with
       | Some marked :: mark :: Some n :: xs ->
         if n = words xs && (marked = 1Z || (marked = 0Z && is_zero mark)) then Some (Writes (marked = 1Z, number mark, numbers xs, some_odd xs)) else None
       | _ -> None)
    else None
  | _ -> None

(* {1 Refusals}  Reason 11 is Argument, 12 Size, 13 Range and 14 Clash. The first one that holds is given, and 0 stands for none. *)

let[@def] from_to (low : t) (v : t) (high : t) : bool = low <= v && v <= high
let[@def] first_right (kind : t) (a : t) : bool = if kind = 4Z then from_to 0Z a 100Z else if arguments kind = 0Z then true else a = 0Z || a = 1Z
let[@def] second_right (kind : t) (b : t) : bool =
  if kind = 3Z then from_to 0Z b 100_000_000_000_000Z else if kind = 8Z then from_to 0Z b 1_000_000_000Z else if kind = 11Z then from_to 2000Z b 2100Z else true
let[@def] rec all_from_to (low : t) (high : t) (l : t list) : bool = match l with [] -> true | v :: rest -> from_to low v high && all_from_to low high rest

(* The most entries that a list has in section [kind]. *)
let[@def] longest (kind : t) : t = if kind = 12Z then 60Z else 1_000Z
let[@def] value_short (kind : t) (v : value) : bool = match v with Entries l -> length l <= longest kind | Blank | Num _ -> true
let[@def] rec values_short (kind : t) (l : value list) : bool = match l with [] -> true | v :: rest -> value_short kind v && values_short kind rest
let[@def] rec lines_short (kind : t) (l : line list) : bool = match l with [] -> true | x :: rest -> values_short kind x.fields && lines_short kind rest
let[@def] rec how_many (l : line list) : t = match l with [] -> 0Z | _ :: rest -> 1Z + how_many rest
let[@def] layer_small (kind : t) (l : layer) : bool = match l with Absent -> true | Lines l -> how_many l <= 10_000_000Z && lines_short kind l
(* Some year stands twice. A word that is no whole number is not the same as another. *)
let[@def] rec has (y : t) (l : word list) : bool = match l with [] -> false | w :: rest -> (match w with Some v -> v = y | None -> false) || has y rest
let[@def] rec twice (l : word list) : bool = match l with [] -> false | w :: rest -> (match w with Some v -> has v rest | None -> false) || twice rest

(* The largest value in field [j] of layer [which] of section [kind], and -1 when every whole number may stand there. The lowest is 0. *)
let[@def] largest (kind : t) (which : t) (j : t) : t =
  if kind = 2Z || kind = 12Z || (kind = 7Z && which = 1Z) then -1Z
  else if kind = 7Z then 1_000_000_000Z                                            (* fires *)
  else if kind = 8Z && which = 1Z then 1_000_000_000Z                              (* soil *)
  else if kind = 10Z || (kind = 11Z && j = 0Z) then 10_000_000_000Z                (* lengths, and s *)
  else 100_000_000_000_000Z                                                        (* areas *)
let[@def] number_right (high : t) (v : t) : bool = high < 0Z || from_to 0Z v high
let[@def] rec entries_right (high : t) (l : t list) : bool = match l with [] -> true | v :: rest -> (v = m () || number_right high v) && entries_right high rest
let[@def] value_right (high : t) (v : value) : bool = match v with Blank -> true | Num v -> number_right high v | Entries l -> entries_right high l
let[@def] rec values_right (kind : t) (which : t) (j : t) (l : value list) : bool =
  match l with [] -> true | v :: rest -> value_right (largest kind which j) v && values_right kind which (j + 1Z) rest
let[@def] rec lines_right (kind : t) (which : t) (l : line list) : bool =
  match l with [] -> true | x :: rest -> not x.odd && 1Z <= x.key && values_right kind which 0Z x.fields && lines_right kind which rest
let[@def] layer_right (kind : t) (which : t) (l : layer) : bool = match l with Absent -> true | Lines l -> lines_right kind which l

let[@def] refusal (q : question) : t =
  match q with
  | Section s ->
    if not (first_right s.kind s.a && second_right s.kind s.b && all_from_to 1Z s.w s.asked) then 11Z
    else if 100_000Z < s.w || 100Z < s.n || not (layer_small s.kind s.one && layer_small s.kind s.two) || twice s.ys then 12Z
    else if not (all_from_to 2000Z 2100Z (numbers s.ys) && layer_right s.kind 1Z s.one && layer_right s.kind 2Z s.two) then 13Z
    else 0Z
  | Name (table, _, odd) -> if not (from_to 1Z table 4Z) then 11Z else if odd then 13Z else 0Z
  | Landform (_, odd) -> if odd then 13Z else 0Z
  | Reads (marks, _, odd) -> if is_in (m ()) marks then 11Z else if odd then 13Z else 0Z
  | Writes (marked, mark, xs, odd) -> if marked && mark = m () then 11Z else if odd then 13Z else if marked && is_in mark xs then 14Z else 0Z

(* {1 The answer} *)

let[@def] rec join (a : t list) (b : t list) : t list = match a with [] -> b | v :: rest -> v :: join rest b
(* The figures of each watershed that is asked for, one after the other. *)
let[@def] figures_of (s : section) (w : t) : t list =
  Rule_spec.figures s.kind s.a s.b (numbers s.ys) w (row s.one w 0Z (cells_of_first s.kind s.n)) (row s.two w 0Z (cells_of_second s.kind))
let[@def] rec all_figures (s : section) (asked : t list) : t list = match asked with [] -> [] | w :: rest -> join (figures_of s w) (all_figures s rest)

let[@def] answer (q : question) : t list =
  match q with
  | Section s -> all_figures s s.asked
  | Name (table, text, _) -> Rule_spec.put (Names_spec.code_of_name table text) []
  | Landform (code, _) -> Names_spec.landform_name code
  | Reads (marks, xs, _) -> read_marks marks xs
  | Writes (marked, mark, xs, _) -> write_marks marked mark xs

(* 2 when the words are no question, then the reasons of the rule, and 0 before an answer. *)
let[@def] reply (l : word list) : t list =
  match read l with None -> [ 2Z ] | Some q -> let why = refusal q in if why <> 0Z then [ why ] else 0Z :: answer q
