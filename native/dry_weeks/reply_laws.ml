(* Every question: the reason that is given for a refusal, or the numbers of the answer. *)
open Bigint
open Rule_spec
open Question_spec
open Plain
open Place_laws
open Week_laws
open Window_laws
open Order_laws

(* {1 Refusals} *)

let rec (flags_are @ total) (l : t list) (w : t) (ws : {r : window list | 19Z <= w && w <= 41Z && how_many r = 41Z - w && spelled l (place w 0Z) r}) : {u : unit | some_odd_flag l w === not (flags_right ws)} =
  some_odd_flag_def l w; flags_right_def ws; how_many_def ws; spelled_def l (place w 0Z) ws; place_def w 0Z; place_def w 1Z; place_def (w + 1Z) 0Z; of_window_def l w 0Z; of_window_def l w 1Z;
  match ws with [] -> () | x :: rest -> how_many_up rest; choice_def x.dry; choice_def x.scanty; flags_are l (w + 1Z) rest
let rec (values_are_right @ total) (l : t list) (w : t) (ws : {r : window list | 19Z <= w && w <= 41Z && how_many r = 41Z - w && spelled l (place w 0Z) r}) : {u : unit | some_odd_value l w === not (values_right ws)} =
  some_odd_value_def l w; values_right_def ws; how_many_def ws; spelled_def l (place w 0Z) ws; place_def w 0Z; place_def w 2Z; place_def w 3Z; place_def w 4Z; place_def (w + 1Z) 0Z;
  of_window_def l w 2Z; of_window_def l w 3Z; of_window_def l w 4Z;
  match ws with [] -> () | x :: rest -> how_many_up rest; window_right_def x; values_are_right l (w + 1Z) rest

let (refused_told @ total) (l : t list) (q : {q : question | stands l q}) : {u : unit | if refusal q = 0Z then is_accepted l else is_refused l (refusal q)} =
  let why = refusal q in let kind = number_at l 0Z in let r = 10Z * kind in
  stands_def l q; refusal_def q; is_accepted_def l; is_refused_def l why; last_reason_def kind;
  let holds (f : t) (last : t) : {u : unit | none_holds l f last === (last < f || (not (wrong l f) && none_holds l (f + 1Z) last))} = none_holds_def l f last in
  let last = last_reason kind in
  holds r last; holds (r + 1Z) last; holds (r + 2Z) last; holds (r + 3Z) last; holds (r + 4Z) last; holds (r + 5Z) last; holds (r + 6Z) last;
  holds r (why - 1Z); holds (r + 1Z) (why - 1Z); holds (r + 2Z) (why - 1Z); holds (r + 3Z) (why - 1Z); holds (r + 4Z) (why - 1Z); holds (r + 5Z) (why - 1Z);
  wrong_def l r; wrong_def l (r + 1Z); wrong_def l (r + 2Z); wrong_def l (r + 3Z); wrong_def l (r + 4Z); wrong_def l (r + 5Z);
  is_onset_def (number_at l 1Z); odd_onset_def (number_at l 1Z); choice_def (number_at l 2Z); choice_def (number_at l 3Z); choice_def (number_at l 4Z);
  match q with
  | Weeks (_, _, _, _, labels) -> amount_up labels; outside_is l 5Z 0Z 3Z
  | Index _ -> ()
  | Marks (_, marks) -> amount_up marks; outside_is l 2Z 0Z 1Z
  | Area _ -> ()
  | Season (s, n) ->
    is_area_def (number_at l 3Z); is_area_def (number_at l 4Z); odd_area_def (number_at l 3Z); odd_area_def (number_at l 4Z); place_def 19Z 0Z;
    if n = 22Z then begin flags_are l 19Z s.windows; values_are_right l 19Z s.windows end else ()
  | Named _ -> is_level_def (number_at l 5Z); is_level_def (number_at l 6Z); is_level_def (number_at l 7Z)

(* Refused and accepted exclude each other. *)
let rec (one_holds @ total) (l : t list) (from : t) (last : t) (why : {w : t | from <= w && w <= last && wrong l w}) : {u : unit | not (none_holds l from last)} =
  none_holds_def l from last; if why = from then () else one_holds l (from + 1Z) last why
[@@decreases if from <= last then last + 1Z - from else 0Z]
let (not_accepted @ total) (l : t list) (why : {w : t | is_refused l w}) : {u : unit | not (is_accepted l)} =
  is_refused_def l why; is_accepted_def l; let kind = number_at l 0Z in one_holds l (10Z * kind) (last_reason kind) why

(* {1 Answers} *)

let (season_told @ total) (l : t list) (n : t) (s : {s : season | stands l (Season (s, n)) && refusal (Season (s, n)) = 0Z}) : {u : unit | season_answer l (0Z :: explained s)} =
  let q = Season (s, n) in let f = explained s in let a = 0Z :: f in
  stands_def l q; refusal_def q; is_onset_def s.onset; choice_def s.crop; explained_def s; season_answer_def l a;
  start a; amount_def a; amount_def f; amount_def []; step a 0Z; step a 1Z; step a 2Z;
  if s.onset = -1Z || s.crop = 0Z then ()
  else begin
    let area = sown_level s.sown s.usual in let ws = s.windows in
    sowing_is l; is_season_def l s.onset area; place_def 19Z 0Z; from_week_def l 19Z ws; drought_weeks_are l s.onset area ws s.onset;
    let n = drought_weeks s.onset area ws s.onset in
    if n < s.least then amount_def [ 0Z ]
    else begin
      let heavy = { line = l; onset_ = s.onset; area; kind = Heavy; ws } in let mild = { line = l; onset_ = s.onset; area; kind = Mild; ws } in
      let second = list_numbers s.top (all_of mild) [] in let first = list_numbers s.top (all_of heavy) second in
      is_list_def heavy; is_list_def mild; all_of_def heavy; all_of_def mild; second_of_def Heavy; second_of_def Mild;
      labels_are l s.onset area ws a first 19Z;
      list_is heavy a 28Z s.top second;
      let p = entry 28Z (number_at a 30Z) in entry_def 28Z (number_at a 30Z);
      list_is mild a p s.top [];
      let stop = entry p (number_at a (p + 2Z)) in entry_def p (number_at a (p + 2Z)); step a stop; ends a stop
    end
  end
