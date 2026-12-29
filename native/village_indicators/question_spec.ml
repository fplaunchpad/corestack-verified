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

(* {1 Questions} *)

type section_3 = { of_ : t; over : t; gaps : t; w : t; asked : t list; lists : layer; distances : layer; animals : layer; people : layer }
(* [odd_w]: the word for W is no whole number. *)
type section_4 = { s : t; w : t; odd_w : bool; layer : layer }
type section_5 = { gaps : t; weigh : t; w : t; odd_w : bool; heights : layer; areas : layer }
(* [odd]: one of ours is no whole number. *)
type section_6 = { ours : t list; odd : bool; source : line list }
type question = Villages of section_3 | Features of section_4 | Heights of section_5 | Panchayats of section_6

(* {1 Reading} *)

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

(* A layer that is the last one. *)
let[@def] last_layer (f : t) (l : word list) : layer option = match layer_of f l with Layer (x, []) -> Some x | _ -> None

(* [3 of over gaps W q], the q watersheds that are asked for, and four layers. A line of the first has a list. *)
let[@def] read_villages (l : word list) : question option =
  match l with
  | of_ :: over :: gaps :: w :: Some q :: l ->
    if q < 1Z then None
    else
      (match split q l with
       | Short -> None
       | Split (asked, l) ->
         (match layer_of (-1Z) l with
          | No_layer -> None
          | Layer (lists, l) ->
            (match layer_of 4Z l with
             | No_layer -> None
             | Layer (distances, l) ->
               (match layer_of 2Z l with
                | No_layer -> None
                | Layer (animals, l) ->
                  (match last_layer 1Z l with
                   | None -> None
                   | Some people -> Some (Villages { of_ = number of_; over = number over; gaps = number gaps; w = number w; asked = numbers asked; lists; distances; animals; people }))))))
  | _ -> None
(* [4 S W] and a layer. *)
let[@def] read_features (l : word list) : question option =
  match l with
  | s :: w :: l -> (match last_layer 2Z l with None -> None | Some layer -> Some (Features { s = number s; w = number w; odd_w = is_odd w; layer }))
  | _ -> None
(* [5 gaps weigh W] and two layers. *)
let[@def] read_heights (l : word list) : question option =
  match l with
  | gaps :: weigh :: w :: l ->
    (match layer_of 3Z l with
     | No_layer -> None
     | Layer (heights, l) ->
       (match last_layer 1Z l with None -> None | Some areas -> Some (Heights { gaps = number gaps; weigh = number weigh; w = number w; odd_w = is_odd w; heights; areas })))
  | _ -> None
(* [6 n], our n villages, [m], and m lines of a village and a gram panchayat. *)
let[@def] read_panchayats (l : word list) : question option =
  match l with
  | Some n :: l ->
    if n < 0Z then None
    else
      (match split n l with
       | Split (ours, Some m :: l) ->
         if m < 0Z then None else (match lines_of 1Z m l with Lines_of (source, []) -> Some (Panchayats { ours = numbers ours; odd = some_odd ours; source }) | _ -> None)
       | _ -> None)
  | _ -> None
let[@def] read (l : word list) : question option =
  match l with
  | Some kind :: l -> if kind = 3Z then read_villages l else if kind = 4Z then read_features l else if kind = 5Z then read_heights l else if kind = 6Z then read_panchayats l else None
  | _ -> None

(* {1 Refusals}  Reason 11 is Argument, 12 Size and 13 Range. The first one that holds is given, and 0 stands for none. *)

let[@def] from_to (low : t) (v : t) (high : t) : bool = low <= v && v <= high
let[@def] zero_or_one (a : t) : bool = a = 0Z || a = 1Z
let[@def] rec all_from_to (low : t) (high : t) (l : t list) : bool = match l with [] -> true | v :: rest -> from_to low v high && all_from_to low high rest

let[@def] value_short (v : value) : bool = match v with Entries l -> length l <= 1_000Z | Blank | Num _ -> true
let[@def] rec values_short (l : value list) : bool = match l with [] -> true | v :: rest -> value_short v && values_short rest
let[@def] rec lines_short (l : line list) : bool = match l with [] -> true | x :: rest -> values_short x.fields && lines_short rest
let[@def] rec how_many (l : line list) : t = match l with [] -> 0Z | _ :: rest -> 1Z + how_many rest
let[@def] layer_small (l : layer) : bool = match l with Absent -> true | Lines l -> how_many l <= 10_000_000Z && lines_short l

(* What a layer is about, with the range of its field [j]. The villages of a list have none. *)
type topic = Lists | Distances | Animals | People | Kinds of t | Height | Areas
let[@def] value_right (sort : topic) (j : t) (v : value) : bool =
  match v with
  | Blank -> (match sort with Kinds _ -> j <> 0Z | _ -> true)                      (* full is never blank *)
  | Entries _ -> true
  | Num v ->
    (match sort with
     | Lists -> true
     | Distances -> from_to 0Z v 100_000_000Z                                     (* m *)
     | Animals -> from_to 0Z v 10_000_000Z                                        (* heads *)
     | People -> from_to 0Z v 10_000Z                                             (* ten-thousandths *)
     | Kinds s -> if j = 0Z then from_to 0Z v 1Z else from_to 1Z v s              (* full, and the sector *)
     | Height -> from_to (-1_000_000Z) v 10_000_000Z                              (* mm *)
     | Areas -> from_to 0Z v 10_000_000_000_000Z)                                 (* cm2 *)
let[@def] rec values_right (sort : topic) (j : t) (l : value list) : bool = match l with [] -> true | v :: rest -> value_right sort j v && values_right sort (j + 1Z) rest
let[@def] rec lines_right (sort : topic) (l : line list) : bool = match l with [] -> true | x :: rest -> not x.odd && 1Z <= x.key && values_right sort 0Z x.fields && lines_right sort rest
let[@def] layer_right (sort : topic) (l : layer) : bool = match l with Absent -> true | Lines l -> lines_right sort l
let[@def] rec none_odd (l : line list) : bool = match l with [] -> true | x :: rest -> not x.odd && none_odd rest

let[@def] refusal (q : question) : t =
  match q with
  | Villages v ->
    if not (zero_or_one v.of_ && zero_or_one v.over && zero_or_one v.gaps && all_from_to 1Z v.w v.asked) then 11Z
    else if 100_000Z < v.w || not (layer_small v.lists && layer_small v.distances && layer_small v.animals && layer_small v.people) then 12Z
    else if not (layer_right Lists v.lists && layer_right Distances v.distances && layer_right Animals v.animals && layer_right People v.people) then 13Z
    else 0Z
  | Features f ->
    if not (from_to 0Z f.s 1_000Z && not f.odd_w) then 11Z
    else if not (from_to 1Z f.w 100_000Z && layer_small f.layer) then 12Z
    else if not (layer_right (Kinds f.s) f.layer) then 13Z
    else 0Z
  | Heights h ->
    (* With [weigh] = equal nothing is asked of the areas. *)
    if not (zero_or_one h.gaps && zero_or_one h.weigh && not h.odd_w) then 11Z
    else if not (from_to 1Z h.w 100_000Z && layer_small h.heights && (h.weigh = 0Z || layer_small h.areas)) then 12Z
    else if not (layer_right Height h.heights && (h.weigh = 0Z || layer_right Areas h.areas)) then 13Z
    else 0Z
  | Panchayats p -> if 10_000_000Z < length p.ours || 10_000_000Z < how_many p.source then 12Z else if p.odd || not (none_odd p.source) then 13Z else 0Z

(* {1 The answer} *)

open Rule_spec
let[@def] rec of_villages (what : t) (of_ : t) (layer : layer) (l : t list) : figure list = match l with [] -> [] | v :: rest -> of_village what of_ layer v :: of_villages what of_ layer rest
(* The four figures of a watershed: bank, cooperative, animals and groups. [list] is the cell of its villages. *)
let[@def] watershed (of_ : t) (over : t) (gaps : t) (list : cell) (distances : layer) (animals : layer) (people : layer) (rest : t list) : t list =
  let l = villages (entries list) in let figure (what : t) (layer : layer) (rest : t list) = over_villages over gaps list (of_villages what of_ layer l) rest in
  figure 1Z distances (figure 2Z distances (figure 3Z animals (figure 4Z people rest)))
let[@def] rec watersheds (of_ : t) (over : t) (gaps : t) (lists : layer) (distances : layer) (animals : layer) (people : layer) (asked : t list) : t list =
  match asked with [] -> [] | w :: rest -> watershed of_ over gaps (cell lists w 0Z) distances animals people (watersheds of_ over gaps lists distances animals people rest)

let[@def] answer (q : question) : t list =
  match q with
  | Villages v -> watersheds v.of_ v.over v.gaps v.lists v.distances v.animals v.people v.asked
  | Features f -> features f.w f.s f.layer
  | Heights h -> relief_and_height h.gaps h.weigh (spots h.heights h.areas 1Z h.w)
  | Panchayats p -> panchayats p.ours p.source

(* 2 when the words are no question, then the reasons of the rule, and 0 before an answer. *)
let[@def] reply (l : word list) : t list =
  match read l with None -> [ 2Z ] | Some q -> let why = refusal q in if why <> 0Z then [ why ] else 0Z :: answer q
