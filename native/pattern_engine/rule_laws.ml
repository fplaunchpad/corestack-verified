(* The answer of question_spec.ml is right for every line, and no other list of values is. *)
open Bigint
open Word_spec
open Plain
open Lines_plain
open Patterns_plain
open Rule_plain
open Place_laws

let (first_words @ total) (l : word list) :
    {u : unit | match l with Word (Some i) :: Word (Some k) :: _ -> is_number l 0Z && number_at l 0Z = i && is_number l 1Z && number_at l 1Z = k && 2Z <= amount l | _ -> not (is_number l 0Z && is_number l 1Z)} =
  word_is l 0Z; word_is l 1Z; word_at_def l 0Z; word_at_def l 1Z; amount_def l; match l with [] -> () | _ :: r -> word_at_def r 0Z; amount_def r; (match r with [] -> () | _ :: r -> amount_up r)
let (reply_is_right @ total) (l : word list) : {u : unit | right l (Question_spec.reply l)} =
  let a = Question_spec.reply l in Question_spec.reply_def l; right_def l a; is_engine_def l; first_words l; answer_is a;
  match l with Word (Some i) :: Word (Some k) :: _ -> if i = 5Z && k = 315Z then Engine_laws.engine_told l else () | _ -> ()

(* {1 One answer} *)

let (alone_one @ total) (why : t) (a : {a : t option list | alone a why}) (b : {b : t option list | alone b why}) : {u : unit | a === b} =
  alone_def a why; alone_def b why; same_before_def a b 0Z; one_more a b 0Z why; same_list a b
let (one_answer @ total) (l : word list) (a : {a : t option list | right l a}) (b : {b : t option list | right l b}) : {u : unit | a === b} =
  right_def l a; right_def l b; engine_right_def l a; engine_right_def l b;
  if not (is_engine l && (is_number l 2Z || is_mark l 2Z)) then alone_one 2Z a b
  else if bad_argument l 2Z 0Z 100_000Z then alone_one 11Z a b
  else begin
    settled_def (can_be_read l) (engine_argument l) (engine_size l) (engine_range l) (engine_says l a) a; settled_def (can_be_read l) (engine_argument l) (engine_size l) (engine_range l) (engine_says l b) b;
    if not (can_be_read l) then alone_one 2Z a b else if engine_argument l then alone_one 11Z a b else if engine_size l then alone_one 12Z a b else if engine_range l then alone_one 13Z a b
    else begin engine_says_def l a; engine_says_def l b; same_before_def a b 0Z; one_more a b 0Z 0Z; Grid_laws.one_shown a b 1Z (engine_items l) end end

(* A right answer has a value at least. *)
let (never_empty @ total) (l : word list) (a : {a : t option list | right l a}) : {u : unit | match a with [] -> false | _ :: _ -> true} =
  right_def l a; engine_right_def l a; alone_def [] 2Z; alone_def [] 11Z; alone_def [] 12Z; alone_def [] 13Z; size_def []; gives_def [] 0Z 0Z; out_def [] 0Z;
  settled_def (can_be_read l) (engine_argument l) (engine_size l) (engine_range l) (engine_says l []) []
