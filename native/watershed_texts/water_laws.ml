(* Section 10: the answer of water_spec.ml is right by water_plain.ml, and no other is. *)
open Bigint
open Word_spec
open Cell_spec
open Water_spec
open Plain
open Water_plain
open Place_laws

let (water_told @ total) (l : word list) : {u : unit | let a = water_reply l in settled (water_question l) (water_argument l) false (water_range l) (water_says l a) a} =
  let a = water_reply l in settled_def (water_question l) (water_argument l) false (water_range l) (water_says l a) a;
  water_reply_def l; water_question_def l; water_argument_def l; water_range_def l; water_says_def l a; answer_is a; size_def [];
  amount_up l; rest_at_def l 0Z; step l 0Z; step l 1Z; step l 2Z; step l 3Z; step l 4Z; step l 5Z; step l 6Z; step l 7Z; step l 8Z; step l 9Z; step l 10Z; step l 11Z; amount_rest l (if 11Z <= amount l then 11Z else 0Z); amount_def [];
  match l with
  | [ _; _; _; b; b'; t; t'; q; q'; s; s' ] ->
    argument_is l 1Z 0Z 1Z; argument_is l 2Z 0Z 1Z; cell_is l 3Z (-100_000_000_000_000Z) 100_000_000_000_000Z; cell_is l 5Z (-1Z) 1Z; cell_is l 7Z 0Z 1Z; cell_is l 9Z 0Z 4Z;
    let balance = cell_of b b' in let trend = cell_of t t' in let aquifer = cell_of q q' in let stage = cell_of s s' in
    is_cell_def (-1Z) 1Z trend; is_cell_def 0Z 1Z aquifer; is_cell_def 0Z 4Z stage;
    if water_argument l || water_range l then () else begin
      num_is l 3Z balance; num_is l 5Z trend; num_is l 7Z aquifer; num_is l 9Z stage; num_def trend; num_def aquifer; num_def stage;
      let c = [ balance; trend ] in let v = state (number_at l 1Z) (number_at l 2Z) (num balance) (num trend) in let r = first_missing c in let f = figure c true v in let e = extraction aquifer stage in
      figure_def c true v; first_missing_def c; first_missing_def [ trend ]; first_missing_def []; or_else_def (why l 3Z) (why l 5Z);
      put_told a 1Z f (put e []); put_told a 3Z e []; tail_size a 3Z; put_def e []; size_def (tail a 3Z); size_def [ Some e.why ];
      over_def r v; missing_def r; known_def v; is_none_def a 1Z; gives_def a 2Z r; value_def a 1Z; let w = value a 1Z in is_figure_that_def a 1Z r (is_state l w); is_state_def l w; row_of_def l; column_of_def l;
      state_def (number_at l 1Z) (number_at l 2Z) (num balance) (num trend);
      extraction_def aquifer stage; missing_def aquifer.why; known_def 0Z; figure_def [ stage ] (num stage <> 4Z) (num stage + 1Z); first_missing_def [ stage ];
      let is_hard = why l 7Z = 0Z && number_at l 7Z = 0Z in no_answer_if_def (4Z <= number_at l 9Z); let last = no_answer_if (4Z <= number_at l 9Z) in or_else_def (why l 9Z) last; or_else_def (why l 7Z) (or_else (why l 9Z) last);
      let reason = if is_hard then 0Z else or_else (why l 7Z) (or_else (why l 9Z) last) in over_def reason (if is_hard then 0Z else 1Z + number_at l 9Z); missing_def reason; known_def (1Z + number_at l 9Z);
      let own = first_missing [ stage ] in let inner = if own <> 0Z then own else if num stage <> 4Z then 0Z else 5Z in over_def inner (num stage + 1Z); missing_def inner; known_def (num stage + 1Z);
      over_told a 3Z reason (if is_hard then 0Z else 1Z + number_at l 9Z)
    end
  | _ -> ()

let (water_one @ total) (l : word list) (a : {a : t option list | gives a 0Z 0Z && water_says l a}) (b : {b : t option list | gives b 0Z 0Z && water_says l b}) : {u : unit | a === b} =
  let r = or_else (why l 3Z) (why l 5Z) in let v = value a 1Z in let w = value b 1Z in let is_hard = why l 7Z = 0Z && number_at l 7Z = 0Z in
  water_says_def l a; water_says_def l b; same_before_def a b 0Z; one_more a b 0Z 0Z; is_figure_that_def a 1Z r (is_state l v); is_figure_that_def b 1Z r (is_state l w); is_state_def l v; is_state_def l w; that_more a b 1Z r;
  figure_more a b 3Z (if is_hard then 0Z else or_else (why l 7Z) (or_else (why l 9Z) (no_answer_if (4Z <= number_at l 9Z)))) (if is_hard then 0Z else 1Z + number_at l 9Z); same_list a b
