(* Section 3: the answer of group_spec.ml is right by group_plain.ml. *)
open Bigint
open Word_spec
open Cell_spec
open Group_spec
open Plain
open Group_plain
open Place_laws

let rec (hits_are @ total) (l : word list) (op : {op : t | 1Z <= op && op <= 6Z}) (limit : t) (p : t) (c : {c : cell list | stand l p c}) : {u : unit | hits op limit c = hit_count l op limit p (p + 2Z * count c)} =
  let stop = p + 2Z * count c in stand_def l p c; count_def c; count_up c; hits_def op limit c; hit_count_def l op limit p stop;
  match c with [] -> () | x :: r -> count_up r; is_at_def l p x; holds_is op (number_at l p) limit; one_if_def true; one_if_def false; hits_are l op limit (p + 2Z) r

let (members_told @ total) (l : word list) (op : {op : t | op = number_at l 1Z && 1Z <= op && op <= 6Z}) (c : {c : cell list | stand l 9Z c && count c = number_at l 8Z && amount l = 9Z + 2Z * count c && number_at l 7Z <> 0Z}) (a : t option list)
    (o : {u : unit | tail a 1Z === group_figures op (number_at l 2Z) (number_at l 3Z) (number_at l 4Z) (number_at l 5Z) (number_at l 6Z) c}) : {u : unit | group_says l a} =
  let limit = number_at l 2Z in let d = number_at l 4Z in let e = number_at l 3Z in let edge = number_at l 5Z in let gaps = number_at l 6Z in
  group_figures_def op limit e d edge gaps c; group_says_def l a; folds_are l 9Z c; gaps_are l gaps 9Z c; hits_are l op limit 9Z c;
  let k = knowns c in let h = hits op limit c in let why = gap_reason gaps c in let s = over why (nearest (1_000_000Z * h) k) in let w = over why (one_if (is_enough edge h k e d)) in
  let r5 = put w [] in let r4 = put s r5 in let r3 = put (known h) r4 in let r2 = put (known k) r3 in
  put_told a 1Z (known (count c)) r2; put_told a 3Z (known k) r3; put_told a 5Z (known h) r4; put_told a 7Z s r5; put_told a 9Z w []; tail_size a 9Z; put_def w []; size_def (tail a 9Z); size_def [ Some w.why ]; size_def [];
  over_def 0Z (count c); over_def 0Z k; over_def 0Z h; over_told a 1Z 0Z (count c); over_told a 3Z 0Z k; over_told a 5Z 0Z h; quotient_told a 7Z why (h * 1_000_000Z) k;
  is_enough_def edge h k e d; satisfies_def 5Z (h * d) (e * k); satisfies_def 3Z (h * d) (e * k); flag_is (is_enough edge h k e d); over_told a 9Z why (one_if (is_enough edge h k e d))

let (group_told @ total) (l : word list) : {u : unit | let a = group_reply l in settled (group_question l) (group_argument l) (group_size l) (group_range l) (group_says l a) a} =
  let a = group_reply l in
  settled_def (group_question l) (group_argument l) (group_size l) (group_range l) (group_says l a) a;
  group_reply_def l; group_question_def l; group_argument_def l; group_size_def l; group_range_def l;
  answer_is a; size_def [];
  amount_up l; rest_at_def l 0Z; step l 0Z; step l 1Z; step l 2Z; step l 3Z; step l 4Z; step l 5Z; step l 6Z; step l 7Z; step l 8Z;
  match l with
  | _ :: op :: limit :: c :: d :: edge :: gaps :: there :: n :: rest ->
    word_is l 7Z; word_is l 8Z; amount_rest l 9Z; amount_up rest;
    argument_is l 1Z 1Z 6Z; argument_is l 2Z (-100_000_000_000_000Z) 100_000_000_000_000Z; argument_is l 4Z 1Z 1_000Z; argument_is l 3Z 0Z (number_at l 4Z); argument_is l 5Z 0Z 1Z; argument_is l 6Z 0Z 1Z;
    if group_question l then begin
      let n = number_at l 8Z in let cells = cells_of rest in cells_are l 9Z n (-100_000_000_000_000Z) 100_000_000_000_000Z;
      if group_argument l || group_size l || group_range l then () else begin
        if number_at l 7Z = 0Z then begin
          group_says_def l a; no_group_def (); missing_def 1Z; let f = missing 1Z in
          let r5 = put f [] in let r4 = put f r5 in let r3 = put f r4 in let r2 = put f r3 in
          put_told a 1Z f r2; put_told a 3Z f r3; put_told a 5Z f r4; put_told a 7Z f r5; put_told a 9Z f []; tail_size a 9Z; put_def f []; size_def (tail a 9Z); size_def [ Some f.why ];
          over_def 1Z 0Z; over_told a 1Z 1Z 0Z; over_told a 3Z 1Z 0Z; over_told a 5Z 1Z 0Z; over_told a 7Z 1Z 0Z; over_told a 9Z 1Z 0Z
        end else members_told l (number_at l 1Z) cells a () end
    end else ()
  | _ -> ()

let (group_one @ total) (l : word list) (a : {a : t option list | gives a 0Z 0Z && group_says l a}) (b : {b : t option list | gives b 0Z 0Z && group_says l b}) : {u : unit | a === b} =
  group_says_def l a; group_says_def l b; same_before_def a b 0Z; one_more a b 0Z 0Z;
  let stop = amount l in let k = known_count l 9Z stop in let h = hit_count l (number_at l 1Z) (number_at l 2Z) 9Z stop in let reason = why_list l (number_at l 6Z) 9Z stop in
  (if number_at l 7Z = 0Z then begin figure_more a b 1Z 1Z 0Z; figure_more a b 3Z 1Z 0Z; figure_more a b 5Z 1Z 0Z; figure_more a b 7Z 1Z 0Z; figure_more a b 9Z 1Z 0Z end
  else begin
    figure_more a b 1Z 0Z (number_at l 8Z); figure_more a b 3Z 0Z k; figure_more a b 5Z 0Z h; quotient_more a b 7Z reason (h * 1_000_000Z) k;
    figure_more a b 9Z reason (flag (satisfies (if number_at l 5Z = 0Z then 5Z else 3Z) (h * number_at l 4Z) (number_at l 3Z * k))) end);
  same_list a b
