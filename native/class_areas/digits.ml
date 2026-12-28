(* Whole numbers as characters, read and written.

   A text is a list of characters, each as its code. Its words stand between blanks and line ends. A
   word is a number when it is a minus or nothing, and then one or more digits. What comes from the
   first word on that is no number does not count. A number beyond the 63 bits of [int] stands for
   the largest or the smallest [int]. Nothing here belongs to one pipeline. *)
open Borrow_iarray

type text = int list

(* The numbers of a text, up to its end or to the first word that is no number. *)
type numbers = End | Wrong | Number of int * numbers
[@@inductive]

(* {1 Definition}  The text is read from left to right. *)

let[@def] blank (c : int) = c = 32 || c = 10 || c = 9 || c = 13  (* blank, line feed, tab, return *)
let[@def] is_digit (c : int) = 48 <= c && c <= 57                 (* 0 to 9 *)
let[@def] is_minus (c : int) = c = 45

(* Where a text is cut: between two words, after a minus, or after digits,
   with whether a minus stood before them and the value that they have. *)
type at = Between | Minus | Digits of bool * Bigint.t

module Size = struct
  open Bigint

  (* [size] after one more digit. *)
  let[@def] longer (size : t) (c : int) = of_int 10 * size + (of_int c - of_int 48)

  (* [v] is the number, or the end of [int] on its side. *)
  let[@def] nearest (negative : bool) (size : t) : int =
    let v = if negative then ~- size else size in
    if v < of_int (-4_611_686_018_427_387_904) then -4_611_686_018_427_387_904 else if v > of_int 4_611_686_018_427_387_903 then 4_611_686_018_427_387_903
    else match to_int_opt v with Some v -> v | None -> 0
end

let[@def] rec numbers (at : at) (text : text) : numbers =
  match text with
  | [] -> (match at with Between -> End | Minus -> Wrong | Digits (negative, size) -> Number (Size.nearest negative size, End))
  | c :: rest ->
    if blank c then
      (match at with
       | Between -> numbers Between rest
       | Minus -> Wrong
       | Digits (negative, size) -> Number (Size.nearest negative size, numbers Between rest))
    else if is_digit c then
      (match at with
       | Between -> numbers (Digits (false, Size.longer 0Z c)) rest
       | Minus -> numbers (Digits (true, Size.longer 0Z c)) rest
       | Digits (negative, size) -> numbers (Digits (negative, Size.longer size c)) rest)
    else if is_minus c then (match at with Between -> numbers Minus rest | Minus | Digits _ -> Wrong)
    else Wrong

(* The numbers are those of [a] from place [j] on, and [wrong] says how they end. *)
let[@def] rec are_in (a : int iarray) (wrong : bool) (j : int) (l : numbers) =
  match l with
  | End -> j = Iarray.length a && not wrong
  | Wrong -> j = Iarray.length a && wrong
  | Number (value, later) -> 0 <= j && j < Iarray.length a && Values.item a j = value && are_in a wrong (j + 1) later

(* {1 Reading}  In numbers of 63 bits: [small] is minus the size, or the smallest [int]. *)

type place = Gap | Sign | Figures of bool * int

let[@def] same_place (p : place) (at : at) =
  match p, at with
  | Gap, Between | Sign, Minus -> true
  | Figures (n, small), Digits (negative, size) -> n = negative && small = Size.nearest true size && Bigint.( <= ) 0Z size
  | _ -> false

let (more @ total) (small : int) (c : {c : int | is_digit c}) (size : {s : Bigint.t | small = Size.nearest true s && Bigint.( <= ) 0Z s} @ ghost) :
    {s : int | s = Size.nearest true (Size.longer size c) && Bigint.( <= ) 0Z (Size.longer size c)} =
  ghost_ (is_digit_def c; Size.nearest_def true size; Size.nearest_def true (Size.longer size c); Size.longer_def size c);
  let d = c - 48 in
  if small < -461_168_601_842_738_790 || (small = -461_168_601_842_738_790 && 4 < d) then -4_611_686_018_427_387_904 else 10 * small - d

let (at_end @ total) (negative : bool) (small : int) (size : {s : Bigint.t | small = Size.nearest true s && Bigint.( <= ) 0Z s} @ ghost) :
    {v : int | v = Size.nearest negative size} =
  ghost_ (Size.nearest_def true size; Size.nearest_def negative size);
  if negative then small else if small = -4_611_686_018_427_387_904 then 4_611_686_018_427_387_903 else -small

(* The value of the digits so far. *)
let[@def] size_at (at : at) = match at with Digits (_, size) -> size | _ -> 0Z

(* [back] are the numbers before [l], the last of them first. *)
let[@def] rec onto (back : int list) (l : numbers) : numbers = match back with [] -> l | v :: before -> onto before (Number (v, l))
let[@def] rec many (back : int list) : Bigint.t = match back with [] -> 0Z | _ :: before -> Bigint.add 1Z (many before)

let[@def] ending (wrong : bool) = if wrong then Wrong else End

(* The numbers, the last of them first, and how many they are. *)
type seen = { back : int list; count : Bigint.t; wrong : bool }

let rec (scan_from @ total) (p : place) (at : {at : at | same_place p at} @ ghost) (text : text) (back : int list) (count : {n : Bigint.t | n = many back}) :
    {s : seen | onto s.back (ending s.wrong) === onto back (numbers at text) && s.count = many s.back} =
  ghost_ (same_place_def p at; size_at_def at; numbers_def at text; ending_def true; ending_def false);
  match text with
  | [] ->
    (match p with
     | Gap -> { back; count; wrong = false }
     | Sign -> { back; count; wrong = true }
     | Figures (negative, small) ->
       let v = at_end negative small (ghost_ (size_at at)) in
       ghost_ (many_def (v :: back); onto_def (v :: back) End);
       { back = v :: back; count = Bigint.add 1Z count; wrong = false })
  | c :: rest ->
    ghost_ (blank_def c; is_digit_def c; is_minus_def c);
    if c = 32 || c = 10 || c = 9 || c = 13 then
      (match p with
       | Gap -> scan_from Gap (ghost_ Between) rest back count
       | Sign -> { back; count; wrong = true }
       | Figures (negative, small) ->
         let v = at_end negative small (ghost_ (size_at at)) in
         ghost_ (many_def (v :: back); onto_def (v :: back) (numbers Between rest); same_place_def Gap Between);
         scan_from Gap (ghost_ Between) rest (v :: back) (Bigint.add 1Z count))
    else if 48 <= c && c <= 57 then begin
      let negative = (match p with Gap -> false | Sign -> true | Figures (negative, _) -> negative) in
      let small = (match p with Figures (_, small) -> small | _ -> 0) in
      ghost_ (Size.nearest_def true 0Z);
      let small = more small c (ghost_ (size_at at)) in
      let size = ghost_ (Size.longer (size_at at) c) in
      ghost_ (same_place_def (Figures (negative, small)) (Digits (negative, size)));
      scan_from (Figures (negative, small)) (ghost_ (Digits (negative, size))) rest back count
    end
    else if c = 45 then
      (match p with
       | Gap -> ghost_ (same_place_def Sign Minus); scan_from Sign (ghost_ Minus) rest back count
       | _ -> { back; count; wrong = true })
    else { back; count; wrong = true }

(* All numbers of the text. *)
let (scan @ total) (text : text) : {s : seen | onto s.back (ending s.wrong) === numbers Between text && s.count = many s.back} =
  ghost_ (same_place_def Gap Between; onto_def [] (numbers Between text); many_def []);
  scan_from Gap (ghost_ Between) text [] 0Z

(* {2 The array} *)

let rec (positive @ total) (back : int list) : {u : unit | Bigint.( <= ) 0Z (many back)} =
  many_def back; match back with [] -> () | _ :: before -> positive before

let rec (keep @ total) (a : int iarray) (wrong : bool) (j : int) (l : {l : numbers | are_in a wrong j l}) (i : {i : int | 0 <= i && i < j}) (v : int) :
    {u : unit | are_in (Vox_iarray.updated a i v) wrong j l} =
  let b = Vox_iarray.updated a i v in
  are_in_def a wrong j l; are_in_def b wrong j l; Vox_iarray.updated_length a i v;
  match l with
  | End | Wrong -> ()
  | Number (_, later) ->
    Vox_iarray.updated_read a i v j; Vox_iarray.at_get a j; Vox_iarray.at_get b j; Values.item_def a j; Values.item_def b j;
    keep a wrong (j + 1) later i v

(* Writes the numbers before place [j], from the last to the first. *)
let rec (place @ total) (n : int) (back : int list) (wrong : bool) (l : numbers @ ghost) (j : {j : int | Bigint.equal (Bigint.of_int j) (many back)})
    (a : {a : int Owned_array.t | are_in (Owned_array.contents a) wrong j l && j <= n && Iarray.length (Owned_array.contents a) = n} @ unique) :
    {r : int Owned_array.t | are_in (Owned_array.contents r) wrong 0 (onto back l) && Iarray.length (Owned_array.contents r) = n} @ unique =
  ghost_ (onto_def back l; many_def back; positive back);
  match back with
  | [] -> a
  | v :: before ->
    ghost_ (positive before);
    let i = j - 1 in
    let c = ghost_ (Owned_array.contents (borrow_ a)) in
    ghost_ (
      let b = Vox_iarray.updated c i v in
      keep c wrong j l i v; Vox_iarray.updated_length c i v; Vox_iarray.updated_read c i v i; Vox_iarray.at_get b i; Values.item_def b i; are_in_def b wrong i (Number (v, l)));
    place n before wrong (ghost_ (Number (v, l))) i (Owned_array.set a i v)

(* [room] gives an array of the right length. *)
let (words @ total) (text : text @ ghost) (s : {s : seen | onto s.back (ending s.wrong) === numbers Between text && s.count = many s.back})
    (room : {a : int iarray | Bigint.equal (Bigint.of_int (Iarray.length a)) s.count}) : {a : int iarray | are_in a s.wrong 0 (numbers Between text) && Iarray.length a = Iarray.length room} =
  let n = Iarray.length room in
  ghost_ (ending_def s.wrong; are_in_def room s.wrong n (ending s.wrong));
  Owned_array.into_iarray (place n s.back s.wrong (ghost_ (ending s.wrong)) n (Owned_array.of_iarray room))

(* The numbers say how long the array is, how they end and what each place holds. *)
let rec (only_place @ total) (a : int iarray) (x : bool) (b : int iarray) (y : bool) (j : int) (l : {l : numbers | are_in a x j l && are_in b y j l}) (i : int) :
    {u : unit | Iarray.length a = Iarray.length b && x = y && (i < j || Values.item a i = Values.item b i)} =
  are_in_def a x j l; are_in_def b y j l; Values.item_def a i; Values.item_def b i;
  match l with End | Wrong -> () | Number (_, later) -> only_place a x b y (j + 1) later i

let (only_words @ total) (l : numbers) (a : int iarray) (x : {x : bool | are_in a x 0 l}) (b : int iarray) (y : {y : bool | are_in b y 0 l}) : {u : unit | a === b && x = y} =
  only_place a x b y 0 l 0;
  Vox_iarray.extensional a b (fun i ->
    only_place a x b y 0 l i; Vox_iarray.at_outside a i; Vox_iarray.at_outside b i; Values.item_def a i; Values.item_def b i;
    if 0 <= i && i < Iarray.length a then begin Vox_iarray.at_get a i; Vox_iarray.at_get b i end else ())

(* {1 Writing}  The usual decimal form. *)

(* The digits of [v], which is not below 0, and then [rest]. *)
let[@def] rec digits (v : Bigint.t) (rest : text) : text =
  let last = Bigint.modulo v 10Z in
  let c = 48 + (match Bigint.to_int_opt last with Some d -> d | None -> 0) in
  if Bigint.( < ) v 10Z then c :: rest else digits (Bigint.div v 10Z) (c :: rest)
[@@decreases if Bigint.( < ) v 0Z then 0Z else v]

let[@def] written (v : Bigint.t) (rest : text) = if Bigint.( < ) v 0Z then 45 :: digits (Bigint.neg v) rest else digits v rest

(* The same in numbers of 63 bits where they are enough, which is faster. *)
let rec (small_digits @ total) (v : {v : int | 0 <= v}) (rest : text) : {t : text | t === digits (Bigint.of_int v) rest} =
  ghost_ (digits_def (Bigint.of_int v) rest);
  let c = 48 + Int.Refined.rem v 10 in
  if v < 10 then c :: rest else small_digits (Int.Refined.div v 10) (c :: rest)
[@@decreases let v : int = v in v]

let (write @ total) (v : Bigint.t) (rest : text) : {t : text | t === written v rest} =
  ghost_ (written_def v rest);
  match Bigint.to_int_opt v with
  | Some n when 0 <= n -> small_digits n rest
  | Some n when -4_611_686_018_427_387_904 < n -> 45 :: small_digits (-n) rest
  | _ -> written v rest

(* {1 What is written is read} *)

(* After the digits of [v] the reader is where digits of the value [v] lead. Only 0 begins with a 0. *)

let rec (digits_read @ total) (negative : bool) (v : {v : Bigint.t | Bigint.( <= ) 0Z v}) (rest : text) :
    {u : unit | numbers (Digits (negative, 0Z)) (digits v rest) === numbers (Digits (negative, v)) rest
      && (match digits v rest with c :: _ -> is_digit c && (c <> 48 || Bigint.equal v 0Z) | [] -> false)} =
  digits_def v rest;
  let last = Bigint.modulo v 10Z in
  let c = 48 + (match Bigint.to_int_opt last with Some d -> d | None -> 0) in
  is_digit_def c; blank_def c;
  if Bigint.( < ) v 10Z then begin numbers_def (Digits (negative, 0Z)) (c :: rest); Size.longer_def 0Z c end
  else begin
    let u = Bigint.div v 10Z in
    digits_read negative u (c :: rest); numbers_def (Digits (negative, u)) (c :: rest); Size.longer_def u c
  end
[@@decreases if Bigint.( < ) v 0Z then 0Z else v]

(* A number that is written is read as itself, up to the blank after it, and what follows is read as if it stood alone. *)
let (read_back @ total) (v : int) (c : {c : int | blank c}) (rest : text) :
    {u : unit | numbers Between (written (Bigint.of_int v) (c :: rest)) === Number (v, numbers Between rest)
      && numbers Between (written (Bigint.of_int v) []) === Number (v, End)} =
  let b = Bigint.of_int v in
  let negative = v < 0 in let size = if negative then Bigint.neg b else b in
  let (from_start @ total) (rest : text) : {u : unit | numbers Between (written b rest) === numbers (Digits (negative, size)) rest} =
    let l = digits size rest in
    digits_read negative size rest; written_def b rest; numbers_def Between (45 :: l); blank_def 45; is_digit_def 45; is_minus_def 45;
    numbers_def Between l; numbers_def Minus l; numbers_def (Digits (negative, 0Z)) l;
    (match l with c :: _ -> is_digit_def c; blank_def c | [] -> ()) in
  from_start (c :: rest); from_start []; numbers_def (Digits (negative, size)) (c :: rest); numbers_def (Digits (negative, size)) [];
  Size.nearest_def negative size

(* {1 Examples}  "-120", a line end and "+"; "- 7"; "7-"; and a number of 19 digits that is above [int]. *)

let (signs @ total) () :
    {u : unit | numbers Between [32; 45; 49; 50; 48; 10; 43] === Number (-120, Wrong) && numbers Between [45; 32; 55] === Wrong && numbers Between [55; 45] === Wrong
      && Size.nearest false 9_999_999_999_999_999_999Z = 4_611_686_018_427_387_903 && Size.nearest true 9_999_999_999_999_999_999Z = -4_611_686_018_427_387_904} =
  blank_def 32; blank_def 45; blank_def 49; blank_def 50; blank_def 48; blank_def 10; blank_def 43; blank_def 55;
  is_digit_def 45; is_digit_def 49; is_digit_def 50; is_digit_def 48; is_digit_def 43; is_digit_def 55; is_minus_def 45; is_minus_def 43;
  numbers_def Between [32; 45; 49; 50; 48; 10; 43]; numbers_def Between [45; 49; 50; 48; 10; 43]; numbers_def Minus [49; 50; 48; 10; 43];
  Size.longer_def 0Z 49; Size.longer_def 1Z 50; Size.longer_def 12Z 48; Size.longer_def 0Z 55;
  numbers_def (Digits (true, 1Z)) [50; 48; 10; 43]; numbers_def (Digits (true, 12Z)) [48; 10; 43]; numbers_def (Digits (true, 120Z)) [10; 43]; Size.nearest_def true 120Z;
  numbers_def Between [43]; numbers_def Between [45; 32; 55]; numbers_def Minus [32; 55]; numbers_def Between [55; 45]; numbers_def (Digits (false, 7Z)) [45];
  Size.nearest_def false 9_999_999_999_999_999_999Z; Size.nearest_def true 9_999_999_999_999_999_999Z

let (decimal @ total) () : {u : unit | written (-120Z) [] === [45; 49; 50; 48] && written 0Z [10] === [48; 10]} =
  written_def (-120Z) []; written_def 0Z [10]; digits_def 120Z []; digits_def 12Z [48]; digits_def 1Z [50; 48]; digits_def 0Z [10]
