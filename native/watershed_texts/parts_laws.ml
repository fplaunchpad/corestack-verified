(* Section 8: the answer of parts_spec.ml is right by parts_plain.ml, and no other is. *)
open Bigint
open Word_spec
open Cell_spec
open Parts_spec
open Plain
open Parts_plain
open Place_laws

let rec (last_is @ total) (c : cell list) (x : cell) : {u : unit | first_missing (with_last c x) = or_else (first_missing c) x.why} =
  with_last_def c x; first_missing_def c; or_else_def (first_missing c) x.why; first_missing_def (with_last c x); first_missing_def []; match c with [] -> () | y :: r -> last_is r x; or_else_def (first_missing r) x.why
let (two_is @ total) (c : cell) (x : cell) : {u : unit | first_missing [ c; x ] = or_else c.why x.why} = first_missing_def [ c; x ]; first_missing_def [ x ]; first_missing_def []; or_else_def c.why x.why
(* A share, with [reason] for what is divided. *)
let (share_told @ total) (l : word list) (a : t option list) (o : t) (reason : t) (m : t)
    (f : {f : cell | 0Z <= number_at l 4Z && f === over (or_else reason (or_else (why l 4Z) (no_answer_if (number_at l 4Z = 0Z)))) (nearest (m * 1_000_000Z) (number_at l 4Z)) && out a o === f.v && out a (o + 1Z) === Some f.why}) :
    {u : unit | is_share l a o reason m} =
  let r = or_else reason (or_else (why l 4Z) (no_answer_if (number_at l 4Z = 0Z))) in is_share_def l a o reason m; no_answer_if_def (number_at l 4Z = 0Z);
  or_else_def (why l 4Z) (no_answer_if (number_at l 4Z = 0Z)); or_else_def reason (or_else (why l 4Z) (no_answer_if (number_at l 4Z = 0Z))); quotient_told a o r (m * 1_000_000Z) (number_at l 4Z)
let (chain @ total) (r : t) (s : t) (w : t) : {u : unit | or_else (or_else r s) w = or_else r (or_else s w)} = or_else_def r s; or_else_def (or_else r s) w; or_else_def s w; or_else_def r (or_else s w)

let rec (shares_told @ total) (l : word list) (whole : {c : cell | is_at l 4Z c && 0Z <= number_at l 4Z}) (c : cell list) (p : {p : t | stand l p c}) (a : t option list) (o : {o : t | 0Z <= o})
    (more : {r : t option list | tail a o === shares whole c r}) : {u : unit | shares_say l a p (p + 2Z * count c) o && tail a (o + 2Z * count c) === more} =
  let stop = p + 2Z * count c in shares_def whole c more; stand_def l p c; count_def c; count_up c; shares_say_def l a p stop o;
  match c with
  | [] -> ()
  | x :: r ->
    count_up r; let f = share whole x in put_told a o f (shares whole r more); share_def whole x; num_is l p x; num_is l 4Z whole; let w = number_at l 4Z in
    figure_is [ x; whole ] (num whole <> 0Z) (nearest (1_000_000Z * num x) (num whole)); two_is x whole; chain (why l p) (why l 4Z) (no_answer_if (w = 0Z)); no_answer_if_def (w = 0Z); no_answer_if_def (not (num whole <> 0Z));
    let reason = or_else (why l p) (or_else (why l 4Z) (no_answer_if (w = 0Z))) in or_else_def (why l 4Z) (no_answer_if (w = 0Z)); or_else_def (why l p) (or_else (why l 4Z) (no_answer_if (w = 0Z)));
    let own = or_else (first_missing [ x; whole ]) (no_answer_if (not (num whole <> 0Z))) in over_def own (nearest (1_000_000Z * num x) (num whole)); over_def reason (nearest (number_at l p * 1_000_000Z) w); missing_def own; missing_def reason;
    or_else_def (or_else (why l p) (why l 4Z)) (no_answer_if (not (num whole <> 0Z))); or_else_def (why l p) (why l 4Z); share_told l a o (why l p) (number_at l p) f; shares_told l whole r (p + 2Z) a (o + 2Z) more

let (figures_told @ total) (l : word list) (whole : {c : cell | is_at l 4Z c && 0Z <= number_at l 4Z && num c = number_at l 4Z}) (c : {c : cell list | stand l 6Z c && amount l = 6Z + 2Z * count c}) (op : {op : t | op = number_at l 1Z && 1Z <= op && op <= 6Z})
    (a : {a : t option list | tail a 1Z === part_figures op (number_at l 2Z) whole c}) : {u : unit | parts_says l a} =
  let limit = number_at l 2Z in let stop = amount l in let s = sum c in let w = number_at l 4Z in let left = left_over w s in left_over_def w s; count_up c;
  part_figures_def op limit whole c; parts_says_def l a; folds_are l 6Z c; num_is l 4Z whole; let all = with_last c whole in last_is c whole; let parts = first_missing c in let both = or_else parts (why l 4Z) in
  let _ : {u : unit | first_missing all = both} = () in
  let no = no_answer_if (w = 0Z) in no_answer_if_def false; no_answer_if_def (w = 0Z); or_else_def parts 0Z; or_else_def both 0Z; no_answer_if_def (not true); no_answer_if_def (not (w <> 0Z)); chain parts (why l 4Z) no;
  let f1 = figure c true s in let f3 = figure c true (one_if (holds op s limit)) in let f5 = figure all true left in let f7 = figure all true (one_if (w < s)) in
  let g1 = figure all (w <> 0Z) (nearest (1_000_000Z * s) w) in let g3 = figure all (w <> 0Z) (nearest (1_000_000Z * left) w) in
  figure_is c true s; figure_is c true (one_if (holds op s limit)); figure_is all true left; figure_is all true (one_if (w < s)); figure_is all (w <> 0Z) (nearest (1_000_000Z * s) w); figure_is all (w <> 0Z) (nearest (1_000_000Z * left) w);
  let r2 = put g3 [] in let r1 = put g1 r2 in let r0 = shares whole c r1 in let r7 = put f7 r0 in let r5 = put f5 r7 in let r3 = put f3 r5 in
  put_told a 1Z f1 r3; put_told a 3Z f3 r5; put_told a 5Z f5 r7; put_told a 7Z f7 r0; shares_told l whole c 6Z a 9Z r1; put_told a (stop + 3Z) g1 r2; put_told a (stop + 5Z) g3 [];
  tail_size a (stop + 5Z); put_def g3 []; size_def (tail a (stop + 5Z)); size_def [ Some g3.why ]; size_def [];
  holds_is op s limit; flag_is (holds op s limit); flag_is (w < s);
  over_told a 1Z parts s; over_told a 3Z parts (flag (satisfies op s limit)); over_told a 5Z both left; over_told a 7Z both (flag (w < s));
  share_told l a (stop + 3Z) parts s g1; share_told l a (stop + 5Z) parts left g3

let (parts_told @ total) (l : word list) : {u : unit | let a = parts_reply l in settled (parts_question l) (parts_argument l) (parts_size l) (parts_range l) (parts_says l a) a} =
  let a = parts_reply l in settled_def (parts_question l) (parts_argument l) (parts_size l) (parts_range l) (parts_says l a) a;
  parts_reply_def l; parts_question_def l; parts_argument_def l; parts_size_def l; parts_range_def l; answer_is a; size_def [];
  amount_up l; rest_at_def l 0Z; step l 0Z; step l 1Z; step l 2Z; step l 3Z; step l 4Z; step l 5Z; outside_def 1Z (number_at l 3Z) 100Z;
  match l with
  | _ :: op :: limit :: n :: v :: r :: rest ->
    word_is l 3Z; amount_rest l 6Z; amount_up rest; argument_is l 1Z 1Z 6Z; argument_is l 2Z 0Z 10_000_000_000_000_000Z;
    if parts_question l then begin
      let n = number_at l 3Z in let c = cells_of rest in cells_are l 6Z n 0Z 100_000_000_000_000Z; let whole = cell_of v r in cell_is l 4Z 0Z 100_000_000_000_000Z; some_bad_def l 4Z (amount l) 0Z 100_000_000_000_000Z;
      if parts_argument l || parts_size l || parts_range l then () else begin is_cell_def 0Z 100_000_000_000_000Z whole; num_is l 4Z whole; num_def whole; word_is l 4Z; bad_cell_def l 4Z 0Z 100_000_000_000_000Z; is_mark_def l 4Z; figures_told l whole c (number_at l 1Z) a end
    end else ()
  | _ -> ()

(* {1 No other answer} *)

let (share_more @ total) (l : word list) (a : t option list) (b : t option list) (o : {o : t | 0Z <= o && same_before a b o}) (reason : t) (m : {m : t | 0Z <= number_at l 4Z && is_share l a o reason m && is_share l b o reason m}) :
    {u : unit | same_before a b (o + 2Z)} =
  let w = number_at l 4Z in let r = or_else reason (or_else (why l 4Z) (no_answer_if (w = 0Z))) in is_share_def l a o reason m; is_share_def l b o reason m;
  no_answer_if_def (w = 0Z); or_else_def (why l 4Z) (no_answer_if (w = 0Z)); or_else_def reason (or_else (why l 4Z) (no_answer_if (w = 0Z)));
  if r = 0Z then quotient_more a b o r (m * 1_000_000Z) w else begin
    is_quotient_def a o r (m * 1_000_000Z) w; is_quotient_def b o r (m * 1_000_000Z) w; is_none_def a o; is_none_def b o; that_more a b o r end
let rec (shares_more @ total) (l : word list) (a : t option list) (b : t option list) (p : t) (stop : {s : t | p <= s && (s - p) mod 2Z = 0Z}) (o : {o : t | 0Z <= o && same_before a b o && 0Z <= number_at l 4Z && shares_say l a p stop o && shares_say l b p stop o}) :
    {u : unit | same_before a b (o + stop - p)} =
  shares_say_def l a p stop o; shares_say_def l b p stop o; if stop <= p then () else begin share_more l a b o (why l p) (number_at l p); shares_more l a b (p + 2Z) stop (o + 2Z) end
[@@decreases if p < stop then stop - p else 0Z]
let (parts_one @ total) (l : {l : word list | parts_question l && not (parts_range l)}) (a : {a : t option list | gives a 0Z 0Z && parts_says l a}) (b : {b : t option list | gives b 0Z 0Z && parts_says l b}) : {u : unit | a === b} =
  parts_question_def l; parts_range_def l; let stop = amount l in some_bad_def l 4Z stop 0Z 100_000_000_000_000Z; bad_cell_def l 4Z 0Z 100_000_000_000_000Z; word_is l 4Z; argument_is l 4Z 0Z 100_000_000_000_000Z;
  let s = known_total l 6Z stop in let w = number_at l 4Z in let parts = first_why l 6Z stop in let both = or_else parts (why l 4Z) in
  parts_says_def l a; parts_says_def l b; same_before_def a b 0Z; one_more a b 0Z 0Z; figure_more a b 1Z parts s; figure_more a b 3Z parts (flag (satisfies (number_at l 1Z) s (number_at l 2Z)));
  figure_more a b 5Z both (left_over w s); figure_more a b 7Z both (flag (w < s)); shares_more l a b 6Z stop 9Z; share_more l a b (stop + 3Z) parts s; share_more l a b (stop + 5Z) parts (left_over w s); same_list a b
