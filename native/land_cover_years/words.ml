(* One line of text: which case its numbers are, and what is written for it. Definition only. *)
open Years_spec

(* {1 Arrays from lists} *)

let zeros_49 : int iarray = [: 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0 :]
let zeros_3 : int iarray = [: 0; 0; 0 :]
let (zeros @ total) () : {u : unit | Iarray.length zeros_49 = 49 && Iarray.length zeros_3 = 3} = ()

(* [a] with the numbers of [l] from place [i] on. *)
let[@def] rec filled (a : int iarray) (i : int) (l : int list) : int iarray =
  match l with [] -> a | v :: later -> filled (Vox_iarray.updated a i v) (i + 1) later

(* {1 What is read} *)

type case =
  | Merge of Merge_spec.maps * int                           (* the maps and the crop class *)
  | Extended of int * Merge_spec.maps * Merge_spec.maps * int  (* the year, the maps of 2017, those of the year, the crop class *)
  | Old of int iarray * int                                  (* the classes of 2017, 2018, 2019, and the crop class *)
  | Version_3 of Three_spec.args * history
  | Version_4 of rule * history

(* The first [n] numbers and those after them. *)
let[@def] rec take (w : int list) (n : int) : (int list * int list) option =
  if n = 0 then Some ([], w)
  else match w with
    | [] -> None
    | v :: later -> if n < 0 then None else match take later (n - 1) with None -> None | Some (l, rest) -> Some (v :: l, rest)

(* A list is its length and then its numbers. *)
let[@def] list_in (w : int list) = match w with [] -> None | n :: later -> take later n

(* Two lists, and nothing after them. *)
let[@def] history_in (w : int list) : history option =
  match list_in w with
  | None -> None
  | Some (y, rest) -> match list_in rest with Some (crop, []) -> Some { y; crop } | _ -> None

let[@def] read (w : int list) : case option =
  match w with
  | [1; built; water; bare; plant; crop; usual] -> Some (Merge ({ Merge_spec.built; water; bare; plant; usual }, crop))
  | [2; year; b; w; r; p; u; built; water; bare; plant; usual; crop] ->
    Some (Extended (year, { Merge_spec.built = b; water = w; bare = r; plant = p; usual = u }, { Merge_spec.built; water; bare; plant; usual }, crop))
  | [3; a; b; c; crop] -> Some (Old (filled zeros_3 0 [a; b; c], crop))
  | 4 :: third :: wet :: town :: later ->
    (match history_in later with None -> None | Some h -> Some (Version_3 ({ Three_spec.third; wet; town }, h)))
  | 5 :: later_ :: same :: again :: more ->
    (match take more 49 with
     | None -> None
     | Some (table, rest) ->
       match history_in rest with None -> None | Some h -> Some (Version_4 ({ table = filled zeros_49 0 table; later = later_; same; again }, h)))
  | _ -> None

(* {1 What is written} *)

type said = Unread | Refused | Numbers of int list

let[@def] rec append (a : int list) (b : int list) : int list = match a with [] -> b | v :: later -> v :: append later b

let[@def] one_number (o : int option) = match o with None -> Refused | Some c -> Numbers [c]

let[@def] answer_to (c : case) =
  match c with
  | Merge (m, crop) -> one_number (Merge_spec.merge m crop)
  | Extended (year, of_2017, own, crop) -> one_number (Merge_spec.extended year of_2017 own crop)
  | Old (last, crop) -> one_number (Merge_spec.old_variant last crop)
  | Version_3 (g, h) -> (match Three_spec.answer_3 g h with None -> Refused | Some l -> Numbers l)
  | Version_4 (r, h) -> (match Corrected.answer r h with None -> Refused | Some o -> Numbers (append o.classes o.status))

(* The numbers of a text, when it has nothing else. *)
let[@def] rec all_numbers (l : Digits.numbers) : int list option =
  match l with
  | Digits.End -> Some []
  | Digits.Wrong -> None
  | Digits.Number (v, later) -> match all_numbers later with None -> None | Some w -> Some (v :: w)

let[@def] said (w : int list option) =
  match w with None -> Unread | Some w -> match read w with None -> Unread | Some c -> answer_to c

(* One blank between two numbers. *)
let[@def] rec joined (l : int list) : Digits.text =
  match l with [] -> [] | [v] -> Digits.written (Bigint.of_int v) [] | v :: later -> Digits.written (Bigint.of_int v) (32 :: joined later)

let[@def] as_text (s : said) : Digits.text =
  match s with
  | Unread -> [117; 110; 114; 101; 97; 100]        (* unread *)
  | Refused -> [114; 101; 102; 117; 115; 101; 100] (* refused *)
  | Numbers l -> joined l

let[@def] line (text : Digits.text) : Digits.text = as_text (said (all_numbers (Digits.numbers Digits.Between text)))
