(* The numbers of a line, what they ask, and the numbers of the answer. Definition only. *)
open Spec
open Small_spec

let[@def] rec append (a : int list) (b : int list) : int list = match a with [] -> b | v :: later -> v :: append later b

let rec (append_none @ total) (a : int list) : {u : unit | append a [] === a} = append_def a []; match a with [] -> () | _ :: later -> append_none later

(* The numbers of a text, when it has nothing else. *)
let[@def] rec all_numbers (l : Digits.numbers) : int list option =
  match l with
  | Digits.End -> Some []
  | Digits.Wrong -> None
  | Digits.Number (v, later) -> match all_numbers later with None -> None | Some w -> Some (v :: w)

let[@def] rec has_length (l : int list) (n : int) = match l with [] -> n = 0 | _ :: later -> 0 < n && has_length later (n - 1)

(* {1 What is read} *)

(* The first [n] numbers and those after them. *)
let[@def] rec take (w : int list) (n : int) : (int list * int list) option =
  if n = 0 then Some ([], w)
  else match w with
    | [] -> None
    | v :: later -> if n < 0 then None else match take later (n - 1) with None -> None | Some (l, rest) -> Some (v :: l, rest)

(* A list is its length and then its numbers. *)
type listed = No_list | Listed of int * int list * int list   (* the length, the numbers, and what follows *)
let[@def] list_in (w : int list) : listed =
  match w with [] -> No_list | n :: later -> match take later n with None -> No_list | Some (l, rest) -> Listed (n, l, rest)

type question = Pixel of pixel | Water of water | Fires of fires

(* Eleven arguments and three lists. *)
let[@def] read_pixel (w : int list) : pixel option =
  match w with
  | way :: edge :: spread :: start :: stop :: last :: reach :: fill :: latest :: always :: least :: rest ->
    (match list_in rest with
     | No_list -> None
     | Listed (years, index, rest) ->
       match list_in rest with
       | No_list -> None
       | Listed (n_tree, tree, rest) ->
         match list_in rest with
         | Listed (n_green, green, []) -> Some { way; edge; spread; start; stop; last; reach; fill; latest; always; least; years; index; n_tree; tree; n_green; green }
         | _ -> None)
  | _ -> None

let[@def] two_lists (w : int list) : (int * int list * int * int list) option =
  match list_in w with
  | No_list -> None
  | Listed (m, a, rest) -> match list_in rest with Listed (n, b, []) -> Some (m, a, n, b) | _ -> None

(* The first number says what is asked. *)
let[@def] read (w : int list) : question option =
  match w with
  | 1 :: rest -> (match read_pixel rest with None -> None | Some p -> Some (Pixel p))
  | 2 :: n_years :: rest -> (match two_lists rest with None -> None | Some (n_rain, rain, n_pet, pet) -> Some (Water { n_years; n_rain; rain; n_pet; pet }))
  | 3 :: blank :: rest -> (match two_lists rest with None -> None | Some (n_power, power, n_days, days) -> Some (Fires { blank; n_power; power; n_days; days }))
  | _ -> None

(* {1 What is written} *)

(* A refusal has its reason: 1 for a word that is no number, 2 for numbers that are no question, and the others from [fault]. *)
type said = Refused of int | Numbers of int list

(* The state, resistance, resilience and both classes of each year. *)
let[@def] rec score_numbers (l : score list) (rest : int list) : int list =
  match l with [] -> rest | s :: later -> s.state :: s.resistance :: s.resilience :: s.hold :: s.again :: score_numbers later rest

let[@def] answer_numbers (a : answer) : int list =
  append a.z (append a.woods (a.forest_years :: a.from_year :: a.to_year :: a.baseline :: a.normal_years :: score_numbers a.scores [a.hold_mean; a.again_mean]))

let[@def] reply (q : question) : said =
  match q with
  | Pixel p -> if fault p = 0 then Numbers (answer_numbers (answer p)) else Refused (fault p)
  | Water w -> if water_fault w = 0 then Numbers (balance w.rain w.pet) else Refused (water_fault w)
  | Fires f -> if fires_fault f = 0 then Numbers (fire_figures f) else Refused (fires_fault f)

let[@def] said (w : int list option) : said = match w with None -> Refused 1 | Some w -> match read w with None -> Refused 2 | Some q -> reply q

(* One blank between two numbers, and a line end. *)
let[@def] rec joined (l : int list) : Digits.text =
  match l with [] -> [10] | v :: later -> Digits.written (Bigint.of_int v) (match later with [] -> [10] | _ -> 32 :: joined later)

(* "refused", a blank, the numbers, and a line end. *)
let[@def] refusal (l : int list) : Digits.text = 114 :: 101 :: 102 :: 117 :: 115 :: 101 :: 100 :: 32 :: joined l

let[@def] as_text (s : said) : Digits.text = match s with Refused why -> refusal [why] | Numbers l -> joined l

(* {1 A line} *)

let[@def] line (text : Digits.text) : Digits.text = as_text (said (all_numbers (Digits.numbers Digits.Between text)))
