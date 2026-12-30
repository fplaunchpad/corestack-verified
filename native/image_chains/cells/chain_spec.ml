(* The question of section 6 of rule_9.md and how a line says it. Definition, and shared by both statements: [chain_words] is the format, and the laws say that
   [chain_in] finds the question of a line exactly when the line is written like this for it. Four numbers of cells and the scale are those of native/stored_forest. *)
open Bigint
open Word_spec
open Asked_spec

(* The first day of an image, how many days it covers, and its stored numbers in the four cells. *)
type shot = { day : t; span : t; stored : four }
(* [way] to [how] are the six numbers that native/images has for a list of windows. The place is in billionths. [leave] is [short] = leave, [by_days] is [by] = days,
   and [of_mean] is [what] = mean. *)
type chain =
  { way : t; w2 : t; w3 : t; w4 : t; w5 : t; how : t; to_right : t; upward : t; lo : t; hi : t; leave : bool; by_days : bool; of_mean : bool; least : t; scale : scale; shots : shot list }

(* {1 Writing}  The words of a part, and behind them [l]. *)

let[@def] rec many_shots (l : shot list) : t = match l with [] -> 0Z | _ :: r -> 1Z + many_shots r
let[@def] rec put_shots (n : shot list) (l : word list) : word list =
  match n with
  | [] -> l
  | s :: r -> Word (Some s.day) :: Word (Some s.span) :: Word s.stored.lower_left :: Word s.stored.lower_right :: Word s.stored.upper_left :: Word s.stored.upper_right :: put_shots r l
let[@def] put_list (c : chain) : word list = Word (Some (many_shots c.shots)) :: put_shots c.shots []
(* The words of a question. *)
let[@def] chain_words (c : chain) : word list =
  Word (Some c.way) :: Word (Some c.w2) :: Word (Some c.w3) :: Word (Some c.w4) :: Word (Some c.w5) :: Word (Some c.how) :: Word (Some c.to_right) :: Word (Some c.upward) :: Word (Some c.lo) :: Word (Some c.hi)
  :: flag_word c.leave :: flag_word c.by_days :: flag_word c.of_mean :: Word (Some c.least) :: Word (Some c.scale.a) :: Word (Some c.scale.b) :: put_list c

(* {1 Reading}  A part, and the words behind it. *)

let[@def] yes_or_no (w : word) : bool option = match w with Word (Some v) -> if v = 0Z then Some false else if v = 1Z then Some true else None | _ -> None
type got_shots = { shots_ : shot list; behind_shots : word list }
let[@def] rec take_shots (n : t) (l : word list) : got_shots option =
  if n = 0Z then Some { shots_ = []; behind_shots = l }
  else match l with
    | Word (Some day) :: Word (Some span) :: Word lower_left :: Word lower_right :: Word upper_left :: Word upper_right :: r ->
      (match take_shots (n - 1Z) r with Some g -> Some { shots_ = { day; span; stored = { lower_left; lower_right; upper_left; upper_right } } :: g.shots_; behind_shots = g.behind_shots } | None -> None)
    | _ -> None
(* The question with the arguments of [c] and the images of [l]. *)
let[@def] list_in (c : chain) (l : word list) : chain option =
  match l with Word (Some n) :: r -> (match take_shots n r with Some g -> (match g.behind_shots with [] -> Some { c with shots = g.shots_ } | _ :: _ -> None) | None -> None) | _ -> None
(* The question of a line, or none. *)
let[@def] chain_in (l : word list) : chain option =
  match l with
  | Word (Some way) :: Word (Some w2) :: Word (Some w3) :: Word (Some w4) :: Word (Some w5) :: Word (Some how) :: Word (Some to_right) :: Word (Some upward) :: Word (Some lo) :: Word (Some hi)
    :: e :: d :: m :: Word (Some least) :: Word (Some a) :: Word (Some b) :: r ->
    (match yes_or_no e, yes_or_no d, yes_or_no m with
      | Some leave, Some by_days, Some of_mean -> list_in { way; w2; w3; w4; w5; how; to_right; upward; lo; hi; leave; by_days; of_mean; least; scale = { a; b }; shots = [] } r
      | _ -> None)
  | _ -> None
