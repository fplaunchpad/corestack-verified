(* What [words.ml] reads and writes, from the other side. *)
open Years_spec
open Words

(* {1 Arrays from lists} *)

let (updated_item @ total) (a : int iarray) (i : {i : int | 0 <= i && i < Iarray.length a}) (v : int) (k : int) :
    {u : unit | Values.item (Vox_iarray.updated a i v) k = (if k = i then v else Values.item a k) && Iarray.length (Vox_iarray.updated a i v) = Iarray.length a} =
  let b = Vox_iarray.updated a i v in
  Vox_iarray.updated_length a i v; Vox_iarray.updated_read a i v k; Values.item_def a k; Values.item_def b k;
  if 0 <= k && k < Iarray.length a then begin Vox_iarray.at_get a k; Vox_iarray.at_get b k end else ()

let rec (filled_item @ total) (a : int iarray) (i : {i : int | 0 <= i}) (l : int list) (m : {m : int | 0 <= m && Plain.has_length l m && i <= Iarray.length a && m <= Iarray.length a - i}) (k : int) :
    {u : unit | Values.item (filled a i l) k = (if i <= k && k < i + m then Plain.nth l (k - i) else Values.item a k) && Iarray.length (filled a i l) = Iarray.length a} =
  filled_def a i l; Plain.has_length_def l m; Plain.nth_def l (k - i);
  match l with [] -> () | v :: later -> updated_item a i v k; filled_item (Vox_iarray.updated a i v) (i + 1) later (m - 1) k

let (table_from @ total) (l : {l : int list | Plain.has_length l 49}) (k : {k : int | 0 <= k && k < 49}) :
    {u : unit | Values.item (filled zeros_49 0 l) k = Plain.nth l k && Iarray.length (filled zeros_49 0 l) = 49} =
  zeros (); filled_item zeros_49 0 l 49 k

(* {1 A case as words}  The other direction of [read]: the words that stand for a case. *)

let[@def] rec number (l : int list) = match l with [] -> 0 | _ :: later -> 1 + number later

let[@def] counted (l : int list) (rest : int list) : int list = number l :: append l rest

(* The numbers of an array from place [i] on. *)
let[@def] rec items (a : int iarray) (i : int) : int list =
  if 0 <= i && i < Iarray.length a then Values.item a i :: items a (i + 1) else []
[@@decreases let i : int = i in if 0 <= i && i < Iarray.length a then Iarray.length a - i else 0]

let[@def] words_of (c : case) : int list =
  match c with
  | Merge (m, crop) -> [1; m.built; m.water; m.bare; m.plant; crop; m.usual]
  | Extended (year, a, b, crop) -> [2; year; a.built; a.water; a.bare; a.plant; a.usual; b.built; b.water; b.bare; b.plant; b.usual; crop]
  | Old (last, crop) -> [3; Values.item last 0; Values.item last 1; Values.item last 2; crop]
  | Version_3 (g, h) -> 4 :: g.third :: g.wet :: g.town :: counted h.y (counted h.crop [])
  | Version_4 (r, h) -> 5 :: r.later :: r.same :: r.again :: append (items r.table 0) (counted h.y (counted h.crop []))

(* The arrays have the length that the format gives them, and no list is longer than an [int] can say. *)
let[@def] in_format (c : case) =
  match c with
  | Merge _ | Extended _ -> true
  | Old (last, _) -> Iarray.length last = 3
  | Version_3 (_, h) -> Plain.has_length h.y (number h.y) && Plain.has_length h.crop (number h.crop)
  | Version_4 (r, h) -> Iarray.length r.table = 49 && Plain.has_length h.y (number h.y) && Plain.has_length h.crop (number h.crop)

let rec (taken @ total) (w : int list) (n : int) :
    {u : unit | match take w n with Some (l, rest) -> append l rest === w && Plain.has_length l n && number l = n && 0 <= n | None -> true} =
  take_def w n; append_def [] w; Plain.has_length_def [] 0; number_def [];
  match w with
  | [] -> ()
  | v :: later ->
    if n <= 0 then () else begin
      taken later (n - 1);
      match take later (n - 1) with None -> () | Some (l, rest) -> append_def (v :: l) rest; Plain.has_length_def (v :: l) n; number_def (v :: l)
    end

let rec (take_back @ total) (l : int list) (rest : int list) (n : {n : int | Plain.has_length l n}) : {u : unit | take (append l rest) n === Some (l, rest)} =
  append_def l rest; take_def (append l rest) n; Plain.has_length_def l n; match l with [] -> () | _ :: later -> take_back later rest (n - 1)

let rec (from_items @ total) (l : int list) (a : int iarray) (i : {i : int | 0 <= i && i <= Iarray.length a && Plain.has_length l (Iarray.length a - i)})
    (same : ((k : {k : int | i <= k && k < Iarray.length a}) -> {u : unit | Values.item a k = Plain.nth l (k - i)}) @ total) : {u : unit | items a i === l} =
  items_def a i; Plain.has_length_def l (Iarray.length a - i);
  match l with
  | [] -> ()
  | v :: later ->
    Plain.nth_def l 0; same i;
    from_items later a (i + 1) (fun k -> same k; Plain.nth_def l (k - i))

let rec (item_nth @ total) (a : int iarray) (i : {i : int | 0 <= i && i <= Iarray.length a}) (k : {k : int | i <= k && k < Iarray.length a}) :
    {u : unit | Plain.nth (items a i) (k - i) = Values.item a k} =
  items_def a i; Plain.nth_def (items a i) (k - i); if k = i then () else item_nth a (i + 1) k
[@@decreases let i : int = i in Iarray.length a - i]

let rec (items_length @ total) (a : int iarray) (i : {i : int | 0 <= i && i <= Iarray.length a}) : {u : unit | Plain.has_length (items a i) (Iarray.length a - i)} =
  items_def a i; Plain.has_length_def (items a i) (Iarray.length a - i); if i < Iarray.length a then items_length a (i + 1) else ()
[@@decreases let i : int = i in Iarray.length a - i]

let (history_words @ total) (w : int list) : {u : unit | match history_in w with Some h -> w === counted h.y (counted h.crop []) && Plain.has_length h.y (number h.y) && Plain.has_length h.crop (number h.crop) | None -> true} =
  history_in_def w; list_in_def w;
  match w with
  | [] -> ()
  | n :: later ->
    taken later n;
    match take later n with
    | None -> ()
    | Some (y, rest) ->
      list_in_def rest;
      match rest with
      | [] -> ()
      | m :: more ->
        taken more m;
        match take more m with
        | Some (crop, []) -> counted_def crop []; counted_def y rest
        | _ -> ()

(* What is read is exactly what stands there. *)
let (read_is @ total) (w : int list) : {u : unit | match read w with Some c -> words_of c === w && in_format c | None -> true} =
  read_def w;
  match read w with
  | None -> ()
  | Some c ->
    words_of_def c; in_format_def c; zeros ();
    match w with
    | [3; a; b; c; _] ->
      let l = [a; b; c] in let l1 = [b; c] in let l2 = [c] in
      Plain.has_length_def l 3; Plain.has_length_def l1 2; Plain.has_length_def l2 1; Plain.has_length_def [] 0;
      filled_item zeros_3 0 l 3 0; filled_item zeros_3 0 l 3 1; filled_item zeros_3 0 l 3 2;
      Plain.nth_def l 0; Plain.nth_def l 1; Plain.nth_def l 2; Plain.nth_def l1 0; Plain.nth_def l1 1; Plain.nth_def l2 0
    | 4 :: _ :: _ :: _ :: later -> history_words later
    | 5 :: _ :: _ :: _ :: more ->
      taken more 49;
      (match take more 49 with
       | None -> ()
       | Some (table, rest) ->
         history_words rest; let a = filled zeros_49 0 table in table_from table 0;
         from_items table a 0 (fun k -> table_from table k))
    | _ -> ()

let (history_back @ total) (h : {h : history | Plain.has_length h.y (number h.y) && Plain.has_length h.crop (number h.crop)}) :
    {u : unit | history_in (counted h.y (counted h.crop [])) === Some h} =
  let rest = counted h.crop [] in let w = counted h.y rest in
  history_in_def w; list_in_def w; list_in_def rest; counted_def h.y rest; counted_def h.crop [];
  take_back h.y rest (number h.y); take_back h.crop [] (number h.crop)

let (same_array @ total) (a : int iarray) (b : {b : int iarray | Iarray.length b = Iarray.length a})
    (same : ((k : {k : int | 0 <= k && k < Iarray.length a}) -> {u : unit | Values.item a k = Values.item b k}) @ total) : {u : unit | a === b} =
  Vox_iarray.extensional a b (fun i ->
    Vox_iarray.at_outside a i; Vox_iarray.at_outside b i;
    if 0 <= i && i < Iarray.length a then begin same i; Values.item_def a i; Values.item_def b i; Vox_iarray.at_get a i; Vox_iarray.at_get b i end else ())

(* Every case can be written, and is read as itself. *)
let (read_back @ total) (c : {c : case | in_format c}) : {u : unit | read (words_of c) === Some c} =
  in_format_def c; words_of_def c; read_def (words_of c); zeros ();
  match c with
  | Merge _ | Extended _ -> ()
  | Old (last, _) ->
    let x = Values.item last 0 in let y = Values.item last 1 in let z = Values.item last 2 in
    let l = [x; y; z] in let l1 = [y; z] in let l2 = [z] in
    Plain.has_length_def l 3; Plain.has_length_def l1 2; Plain.has_length_def l2 1; Plain.has_length_def [] 0;
    filled_item zeros_3 0 l 3 0;
    same_array (filled zeros_3 0 l) last (fun k -> filled_item zeros_3 0 l 3 k;
      Plain.nth_def l k; Plain.nth_def l1 (k - 1); Plain.nth_def l2 (k - 2))
  | Version_3 (_, h) -> history_back h
  | Version_4 (r, h) ->
    let table = items r.table 0 in let rest = counted h.y (counted h.crop []) in
    items_length r.table 0; take_back table rest 49; history_back h; table_from table 0;
    same_array (filled zeros_49 0 table) r.table (fun k -> table_from table k; item_nth r.table 0 k)

(* {1 What is written is read back as the same numbers} *)

let rec (numbers_back @ total) (l : int list) : {u : unit | all_numbers (Digits.numbers Digits.Between (joined l)) === Some l} =
  joined_def l; Digits.blank_def 32; all_numbers_def Digits.End; Digits.numbers_def Digits.Between [];
  match l with
  | [] -> ()
  | v :: later ->
    Digits.read_back v 32 (joined later); numbers_back later;
    all_numbers_def (Digits.Number (v, Digits.End)); all_numbers_def (Digits.Number (v, Digits.numbers Digits.Between (joined later)))

(* The two words are no numbers, so the three kinds of answer cannot be taken for one another. *)
let (words_apart @ total) () : {u : unit | all_numbers (Digits.numbers Digits.Between (as_text Unread)) === None && all_numbers (Digits.numbers Digits.Between (as_text Refused)) === None
    && not (as_text Unread === as_text Refused)} =
  as_text_def Unread; as_text_def Refused; all_numbers_def Digits.Wrong;
  let odd (c : {c : int | c = 117 || c = 114}) (rest : Digits.text) : {u : unit | Digits.numbers Digits.Between (c :: rest) === Digits.Wrong} =
    Digits.numbers_def Digits.Between (c :: rest); Digits.blank_def c; Digits.is_digit_def c; Digits.is_minus_def c in
  odd 117 [110; 114; 101; 97; 100]; odd 114 [101; 102; 117; 115; 101; 100]
