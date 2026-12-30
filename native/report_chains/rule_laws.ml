(* The answer of question_spec.ml is right for every line, and no other list of values is. *)
open Bigint
open Word_spec
open Plain
open Grid_plain
open Rule_plain
open Slopes_plain
open Spells_plain
open Fish_plain
open Place_laws

let (first_words @ total) (l : word list) :
    {u : unit | match l with Word (Some i) :: Word (Some k) :: _ -> is_number l 0Z && number_at l 0Z = i && is_number l 1Z && number_at l 1Z = k | _ -> not (is_number l 0Z && is_number l 1Z)} =
  word_is l 0Z; word_is l 1Z; word_at_def l 0Z; word_at_def l 1Z; match l with [] -> () | _ :: r -> word_at_def r 0Z
let (reply_is_right @ total) (l : word list) : {u : unit | right l (Question_spec.reply l)} =
  let a = Question_spec.reply l in Question_spec.reply_def l; right_def l a; first_words l; answer_is a;
  match l with
  | Word (Some i) :: Word (Some k) :: _ ->
    right_in_def i k l a;
    if i = 2Z && k = 299Z then Slopes_laws.slopes_told l else if i = 3Z && k = 317Z then Spells_laws.spells_told l else if i = 4Z && k = 320Z then Fish_laws.fish_told l else ()
  | _ -> ()

(* {1 One answer} *)

let (alone_one @ total) (why : t) (a : {a : t option list | alone a why}) (b : {b : t option list | alone b why}) : {u : unit | a === b} =
  alone_def a why; alone_def b why; same_before_def a b 0Z; one_more a b 0Z why; same_list a b
(* The four cases of [settled] have one answer each, and so has the fifth when its figures have. *)
let (settled_one @ total) (question : bool) (argument : bool) (length : bool) (range : bool) (a : t option list) (b : t option list) (in_a : bool)
    (in_b : {in_b : bool | settled question argument length range in_a a && settled question argument length range in_b b})
    (figures : {u : unit | question && not argument && not length && not range && gives a 0Z 0Z && in_a && gives b 0Z 0Z && in_b} -> {u : unit | a === b}) : {u : unit | a === b} =
  settled_def question argument length range in_a a; settled_def question argument length range in_b b;
  if not question then alone_one 2Z a b else if argument then alone_one 11Z a b else if length then alone_one 12Z a b else if range then alone_one 13Z a b else figures ()
let (one_answer @ total) (l : word list) (a : {a : t option list | right l a}) (b : {b : t option list | right l b}) : {u : unit | a === b} =
  right_def l a; right_def l b;
  if not (is_number l 0Z && is_number l 1Z) then alone_one 2Z a b else begin
    let i = number_at l 0Z in let k = number_at l 1Z in right_in_def i k l a; right_in_def i k l b;
    if i = 2Z && k = 299Z then settled_one (grid_question l 7Z 15Z 0Z) (slopes_argument l) (once_size l) (slopes_range l) a b (slopes_says l a) (slopes_says l b) (fun _ -> Slopes_laws.slopes_one l a b)
    else if i = 3Z && k = 317Z then settled_one (grid_question l 12Z 1Z 3Z) (spells_argument l) (yearly_size l) (spells_range l) a b (spells_says l a) (spells_says l b) (fun _ -> Spells_laws.spells_one l a b)
    else if i = 4Z && k = 320Z then settled_one (grid_question l 10Z 1Z 3Z) (fish_argument l) (yearly_size l) (fish_range l) a b (fish_says l a) (fish_says l b) (fun _ -> Fish_laws.fish_one l a b)
    else alone_one 2Z a b end

(* A right answer has a value at least. *)
let (never_empty @ total) (l : word list) (a : {a : t option list | right l a}) : {u : unit | match a with [] -> false | _ :: _ -> true} =
  let none (i : t) : {u : unit | not (gives [] i 0Z)} = gives_def [] i 0Z; out_def [] i in none 0Z;
  right_def l a; right_in_def (number_at l 0Z) (number_at l 1Z) l a; alone_def [] 2Z; size_def [];
  let empty (question : bool) (argument : bool) (length : bool) (range : bool) (says : bool) : {u : unit | not (settled question argument length range says [])} =
    settled_def question argument length range says []; alone_def [] 11Z; alone_def [] 12Z; alone_def [] 13Z in
  match a with _ :: _ -> () | [] ->
    empty (grid_question l 7Z 15Z 0Z) (slopes_argument l) (once_size l) (slopes_range l) (slopes_says l a);
    empty (grid_question l 12Z 1Z 3Z) (spells_argument l) (yearly_size l) (spells_range l) (spells_says l a);
    empty (grid_question l 10Z 1Z 3Z) (fish_argument l) (yearly_size l) (fish_range l) (fish_says l a)
