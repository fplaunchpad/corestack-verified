(* The second statement leaves no choice: two lists of lines that it takes for the same input are the same, character by character.
   The statement uses nothing of the definition. The proof uses how text_spec.ml writes a number. *)
open Question_spec
open Text_spec
open Text_laws
open Whole_laws

let[@def] rec size (t : text) : Bigint.t = match t with [] -> 0Z | _ :: later -> Bigint.add (size later) 1Z
let rec (size_0 @ total) (t : text) : {u : unit | Bigint.( <= ) 0Z (size t)} = size_def t; match t with [] -> () | _ :: later -> size_0 later

(* {1 A neat text is written for its numbers} *)

(* The text from the end of a number on: the line feed that ends the line, or a blank and another neat text. *)
let[@def] ends (r : text) : bool = match r with [ 10 ] -> true | 32 :: more -> neat 0 more | _ -> false
type rest = { v : Bigint.t; from : text }
let (push @ total) (u : {u : Bigint.t | Bigint.( <= ) 1Z u}) (c : {c : int | is_digit c}) (t : text) :
    {u' : unit | let n = Bigint.add (Bigint.mul 10Z u) (digit c) in Bigint.( <= ) 1Z n && digits n t === digits u (c :: t)} =
  let n = Bigint.add (Bigint.mul 10Z u) (digit c) in is_digit_def c; digit_def c; last_digit_def n; digits_def n t

(* [u] is the number up to here, and [t] is what follows. [v] is the whole number, and [from] what follows it. *)
let rec (number_ends @ total) (place : {p : int | p = 2 || p = 3}) (u : {u : Bigint.t | if place = 3 then Bigint.equal u 0Z else Bigint.( <= ) 1Z u}) (t : {t : text | neat place t}) :
    {r : rest | digits u t === digits r.v r.from && Bigint.( <= ) 0Z r.v && (Bigint.( <= ) 1Z r.v || place = 3) && ends r.from && Bigint.( <= ) (size r.from) (size t)
      && (match cut (bare t) with [] -> false | w :: more -> digits_from u w === Some r.v && cut (bare r.from) === [] :: more)} =
  neat_def place t; ends_def t; size_def t; bare_def t; cut_def (bare t); cut_def []; digits_from_def u [];
  match t with
  | [] -> { v = u; from = t }
  | c :: later ->
    blank_def c; is_digit_def c; size_0 later; cut_some (bare later); neat_def 2 []; neat_def 0 [];
    if c = 10 || c = 32 then { v = u; from = t }
    else begin
      let _ : {x : unit | Bigint.( < ) (size later) (size t)} = () in
      let n = Bigint.add (Bigint.mul 10Z u) (digit c) in
      (if place = 3 then () else push u c later); (match cut (bare later) with [] -> () | w :: _ -> digits_from_def u (c :: w));
      number_ends 2 n later
    end
[@@decreases size t]

(* The first number of a neat text, and what follows it. *)
let (begins @ total) (t : {t : text | neat 0 t}) :
    {r : rest | t === written r.v r.from && ends r.from && Bigint.( < ) (size r.from) (size t)
      && (match cut (bare t) with [] -> false | w :: more -> stands_for w === Some r.v && (match w with [] -> false | _ -> true) && cut (bare r.from) === [] :: more)} =
  neat_def 0 t; neat_def 2 []; neat_def 3 []; size_def t; bare_def t; cut_def (bare t);
  match t with
  | [] -> { v = 0Z; from = t }
  | c :: later ->
    size_0 later; size_def later; bare_def later; cut_some (bare later); blank_def c; is_digit_def c; digit_def c;
    if c = 45 then begin
      neat_def 1 later; cut_def (bare later);
      match later with
      | [] -> { v = 0Z; from = t }
      | d :: start ->
        is_digit_def d; blank_def d; digit_def d; size_0 start; cut_some (bare start); let u = digit d in let r = number_ends 2 u start in
        last_digit_def u; digits_def u start; let v = Bigint.neg r.v in written_def v r.from;
        (match cut (bare start) with [] -> () | w :: _ -> number_told (45 :: d :: w); number_def (45 :: d :: w); digits_from_def 0Z (d :: w));
        let _ : {x : unit | match cut (bare start) with [] -> false | w :: more -> cut (bare t) === (45 :: d :: w) :: more && digits_from 0Z (d :: w) === Some r.v} = () in
        { v; from = r.from }
    end else begin
      let u = digit c in let r = number_ends (if c = 48 then 3 else 2) u later in
      last_digit_def u; digits_def u later; written_def r.v r.from;
      (match cut (bare later) with [] -> () | w :: _ -> number_told (c :: w); number_def (c :: w); digits_from_def 0Z (c :: w));
      r
    end

let rec (neat_is @ total) (t : {t : text | neat 0 t}) : {u : unit | t === line_of (values (cut (bare t)))} =
  let r = begins t in
  ends_def r.from; bare_def r.from; cut_def (bare r.from); size_def r.from; neat_def 0 [];
  match cut (bare t) with
  | [] -> ()
  | w :: more ->
    values_def (w :: more); values_def []; line_of_def (r.v :: values more);
    match r.from with
    | 32 :: next -> size_0 next; let _ : {x : unit | Bigint.( < ) (size next) (size t)} = () in neat_is next; neat_def 0 next; bare_def next; line_of_def (values (cut (bare next))); cut_some (bare next)
    | _ -> cut_def []
[@@decreases size t]

(* {1 One line and all lines} *)

let rec (ended @ total) (t : {t : text | one_line t}) : {u : unit | t === append (bare t) [ 10 ]} =
  one_line_def t; bare_def t; append_def (bare t) [ 10 ]; append_def [] [ 10 ]; match t with [] -> () | _ :: later -> (match later with [] -> () | _ -> ended later)
let (one_number @ total) (a : Bigint.t list) : {u : unit | not (Bigint.equal (Plain.amount a) 1Z) || a === [ Plain.number_at a 0Z ]} =
  Plain.amount_def a; Plain.number_at_def a 0Z; match a with [] -> () | _ :: r -> Unique_laws.amount_0 r; Plain.amount_def r; (match r with [] -> () | _ :: more -> Unique_laws.amount_0 more)
let (one_line_out @ total) (t : text) (x : {x : text | line_right t x}) (y : {y : text | line_right t y}) : {u : unit | x === y} = ghost_ (
  line_right_def t x; line_right_def t y;
  let v = values (cut t) in let a = values (cut (bare x)) in let b = values (cut (bare y)) in
  if not (some_bad (cut t)) && Plain.is_question v && Plain.is_accepted v && Bigint.equal (Plain.number_at v 0Z) 6Z then begin ended x; ended y end
  else begin
    neat_is x; neat_is y;
    if some_bad (cut t) then () else if not (Plain.is_question v) then ()
    else if Plain.is_accepted v then Unique_laws.one_answer v a b
    else begin one_number a; one_number b; Unique_laws.one_reason v (Plain.number_at a 0Z) (Plain.number_at b 0Z) end
  end)
let rec (only_one @ total) (l : text list) (x : {x : text list | all_right l x}) (y : {y : text list | all_right l y}) : {u : unit | x === y} =
  all_right_def l x; all_right_def l y; match l, x, y with t :: l, a :: x, b :: y -> ghost_ (one_line_out t a b); only_one l x y | _ -> ()
