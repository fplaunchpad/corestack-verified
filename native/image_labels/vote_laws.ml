(* Sections 2 and 3: the answers of vote_spec.ml are right by vote_plain.ml, and no others are. *)
open Bigint
open Word_spec
open Cell_spec
open Window_spec
open Row_spec
open Vote_spec
open Plain
open Common_plain
open Row_plain
open Vote_plain
open Common_laws
open Row_laws

(* {1 Ranges} *)

let rec (ranges_long @ total) (w : {w : word list | are_ranges w}) : {u : unit | 0Z <= how_many_ranges (ranges_of w) && amount w = 2Z * how_many_ranges (ranges_of w)} =
  are_ranges_def w; ranges_of_def w; how_many_ranges_def (ranges_of w); amount_def w; match w with _ :: r -> amount_def r; (match r with _ :: more -> ranges_long more | [] -> ()) | [] -> ()
let rec (ranges_are @ total) (l : word list) (i : {i : t | 0Z <= i}) (n : {n : t | 0Z <= n && amount l = i + 2Z * n}) (v : t) :
    {u : unit | let w = words_from l i in let r = ranges_of w in
      are_ranges w === all_numbers l i (2Z * n) && (not (are_ranges w) || (how_many_ranges r = n && in_some v r === in_a_range l i n v && good_ranges r === not (bad_range l i n)))} =
  let w = words_from l i in let r = ranges_of w in are_ranges_def w; ranges_of_def w; how_many_ranges_def r; in_some_def v r; good_ranges_def r; in_a_range_def l i n v; bad_range_def l i n; all_numbers_def l i (2Z * n);
  place_is l i; place_is l (i + 1Z);
  if n = 0Z then begin amount_from l i; amount_def w; (match w with [] -> () | _ :: r -> words_up r) end
  else begin
    all_numbers_def l (i + 1Z) (2Z * n - 1Z); ranges_are l (i + 2Z) (n - 1Z) v; let a = number_at l i in let b = number_at l (i + 1Z) in from_to_def a v b;
    is_measure_def a; is_measure_def b; from_to_def (-1_000_000_000_000Z) a 1_000_000_000_000Z; from_to_def (-1_000_000_000_000Z) b 1_000_000_000_000Z end
[@@decreases n]
let (three_checks @ total) (c1 : check) (c2 : check) (c3 : check) : {u : unit | first_reason [ c1; c2; c3 ] = (if c1.holds_ then c1.code else if c2.holds_ then c2.code else if c3.holds_ then c3.code else 0Z)} =
  first_reason_def [ c1; c2; c3 ]; first_reason_def [ c2; c3 ]; first_reason_def [ c3 ]; first_reason_def []
let (vote_checks_told @ total) (l : word list) : {u : unit | first_reason (vote_checks l) =
    (if outside 1Z (number_at l 2Z) 20Z then 13Z else if bad_range l 3Z (number_at l 2Z) then 24Z else if wrong_at l 1Z (-1_000_000_000_000Z) 1_000_000_000_000Z then 15Z else 0Z)} =
  vote_checks_def l;
  three_checks { code = 13Z; holds_ = outside 1Z (number_at l 2Z) 20Z } { code = 24Z; holds_ = bad_range l 3Z (number_at l 2Z) } { code = 15Z; holds_ = wrong_at l 1Z (-1_000_000_000_000Z) 1_000_000_000_000Z }
let (vote_told @ total) (l : word list) : {u : unit | vote_right l (vote_reply l)} =
  let a = vote_reply l in vote_right_def l a; vote_reply_def l; vote_question_def l; vote_checks_told l; ends_right_def (vote_question l) (vote_checks l) (vote_say l a) a; vote_say_def l a;
  alone_told 2Z; alone_told 13Z; alone_told 24Z; alone_told 15Z; words_from_def l 0Z; words_up l; place_is l 0Z; place_is l 1Z; place_is l 2Z; amount_from l (if 3Z <= amount l then 3Z else 0Z);
  match l with
  | _ :: Word v :: Word (Some n) :: rest ->
    (if are_ranges rest then ranges_long rest else ()); range_is 1Z n 20Z; between_is l 1Z (-1_000_000_000_000Z) 1_000_000_000_000Z; Row_spec.is_allowed_def v; let r = ranges_of rest in vote_of_def v r; begins_told [ vote_of v r ];
    if 0Z <= n && amount l = 3Z + 2Z * n then begin ranges_are l 3Z n (number_at l 1Z); flag_def (in_a_range l 3Z n (number_at l 1Z)) end else ()
  | _ -> ()
let (vote_one @ total) (l : word list) (a : {a : t option list | vote_right l a}) (b : {b : t option list | vote_right l b}) : {u : unit | a === b} =
  vote_right_def l a; vote_right_def l b;
  ends_one (vote_question l) (vote_checks l) a b (vote_say l a) (vote_say l b) (fun _ -> Window_laws.first_same a b; vote_say_def l a; vote_say_def l b; is_mark_def l 1Z; is_number_def l 1Z)

(* {1 Votes counted} *)

let rec (votes_are @ total) (votes : {v : t option list | all_votes v}) :
    {u : unit | yes_of votes = votes_like votes 1Z && no_of votes = votes_like votes 0Z && missing_of votes = votes_gone votes && 0Z <= yes_of votes && 0Z <= no_of votes && 0Z <= missing_of votes && size votes = yes_of votes + no_of votes + missing_of votes} =
  all_votes_def votes; all_between_def 0Z 1Z votes; yes_of_def votes; no_of_def votes; missing_of_def votes; votes_like_def votes 1Z; votes_like_def votes 0Z; votes_gone_def votes; size_def votes;
  match votes with
  | [] -> ()
  | v :: rest ->
    all_votes_def rest; votes_are rest; is_between_def 0Z 1Z v; is_gone_def v; is_value_def v 1Z; is_value_def v 0Z; flag_def (is_gone v); flag_def (is_value v 1Z); flag_def (is_value v 0Z); (match v with Some x -> from_to_def 0Z x 1Z | None -> ())
(* [need] is the number of [needs] for as many votes as count. *)
let[@def] is_need (gap : t) (needs : t list) (votes : t option list) (need : t) : bool = turnout gap votes = 0Z || Figure_spec.number_in needs (turnout gap votes) = need
let (turnout_is @ total) (gap : t) (votes : {v : t option list | all_votes v}) : {u : unit | turnout gap votes = (if gap = 1Z then yes_of votes + no_of votes else size votes) && 0Z <= turnout gap votes && turnout gap votes <= size votes} = turnout_def gap votes; votes_are votes
let (verdict_told @ total) (gap : {g : t | 0Z <= g && g <= 3Z}) (needs : t list) (votes : {v : t option list | all_votes v}) (need : {n : t | is_need gap needs votes n}) :
    {u : unit | let x = counted gap needs votes in verdict gap votes need x.vote && x.reason = why_open gap votes need && x.need === (if turnout gap votes = 0Z then None else Some need)} =
  let x = counted gap needs votes in counted_def gap needs votes; decide_def gap needs (yes_of votes) (no_of votes) (missing_of votes); votes_are votes; turnout_is gap votes; is_need_def gap needs votes need; why_open_def gap votes need;
  verdict_def gap votes need x.vote; flag_def (need <= votes_like votes 1Z); some_told (flag (need <= votes_like votes 1Z))
let (counted_told @ total) (gap : {g : t | 0Z <= g && g <= 3Z}) (needs : t list) (votes : {v : t option list | all_votes v}) (need : {n : t | is_need gap needs votes n}) : {u : unit | counted_say gap votes need (outcome_put (counted gap needs votes) [])} =
  let x = counted gap needs votes in let r = outcome_put x [] in outcome_put_def x []; counted_say_def gap votes need r; verdict_told gap needs votes need; counted_def gap needs votes; decide_def gap needs (yes_of votes) (no_of votes) (missing_of votes); votes_are votes;
  some_told x.reason; some_told x.yes; some_told x.no; some_told x.missing; some_told need
let (verdict_one @ total) (gap : t) (votes : t option list) (need : t) (v : {v : t option | verdict gap votes need v}) (w : {w : t option | verdict gap votes need w}) : {u : unit | v === w} =
  verdict_def gap votes need v; verdict_def gap votes need w; if why_open gap votes need <> 0Z then gone_same v w else value_same v w (flag (need <= votes_like votes 1Z))
let (counted_one @ total) (gap : t) (votes : t option list) (need : t) (r : {r : t option list | counted_say gap votes need r}) (s : {s : t option list | counted_say gap votes need s}) : {u : unit | r === s} =
  counted_say_def gap votes need r; counted_say_def gap votes need s;
  match r, s with
  | [ v; why; yes; no; missing; needed ], [ v'; why'; yes'; no'; missing'; needed' ] ->
    verdict_one gap votes need v v'; value_same why why' (why_open gap votes need); value_same yes yes' (votes_like votes 1Z); value_same no no' (votes_like votes 0Z); value_same missing missing' (votes_gone votes);
    if turnout gap votes = 0Z then gone_same needed needed' else value_same needed needed' need
  | _ -> ()

let (counted_checks_told @ total) (l : word list) : {u : unit | let n = number_at l 2Z in first_reason (counted_checks l) =
    (if 101Z <= n || number_at l 3Z <> n then 13Z else if some_wrong l (4Z + n) (number_at l 3Z) 1Z 100Z then 25Z else if some_wrong l 4Z n 0Z 1Z then 26Z else 0Z)} =
  let n = number_at l 2Z in counted_checks_def l;
  three_checks { code = 13Z; holds_ = 101Z <= n || number_at l 3Z <> n } { code = 25Z; holds_ = some_wrong l (4Z + n) (number_at l 3Z) 1Z 100Z } { code = 26Z; holds_ = some_wrong l 4Z n 0Z 1Z }
let (all_three @ total) (l : word list) : {u : unit | all_numbers l 1Z 3Z === (is_number l 1Z && is_number l 2Z && is_number l 3Z)} = all_numbers_def l 1Z 3Z; all_numbers_def l 2Z 2Z; all_numbers_def l 3Z 1Z; all_numbers_def l 4Z 0Z
let (counted_reply_told @ total) (l : word list) : {u : unit | counted_right l (counted_reply l)} =
  let a = counted_reply l in counted_right_def l a; counted_reply_def l; counted_question_def l; counted_checks_told l; all_three l; let n = number_at l 2Z in let k = number_at l 3Z in let gap = number_at l 1Z in let votes = values_at l 4Z n in
  let need = number_at l (3Z + n + turnout gap votes) in
  ends_right_def (counted_question l) (counted_checks l) (match a with [] -> false | _ :: r -> counted_say gap votes need r) a;
  alone_told 2Z; alone_told 13Z; alone_told 25Z; alone_told 26Z; words_from_def l 0Z; words_up l; place_is l 0Z; place_is l 1Z; place_is l 2Z; place_is l 3Z;
  match l with
  | _ :: Word (Some _) :: Word (Some _) :: Word (Some _) :: rest ->
    from_to_def 0Z gap 3Z; outside_def 0Z gap 3Z; Place_laws.amount_up (past n rest);
    if 0Z <= gap && gap <= 3Z && 0Z <= n && 0Z <= k then begin
      figures_are l 4Z n; past_is l 4Z n; numbers_are l (4Z + n) k;
      if all_words l 4Z n then begin
        words_enough l 4Z n; amount_from l (4Z + n);
        if all_numbers l (4Z + n) k then begin
          numbers_say l (4Z + n) k 1Z 100Z 0Z; all_between_is l 4Z n 0Z 1Z; all_votes_def votes; let needs = numbers_of k (past n rest) in
          if k = n && all_votes votes && not (some_wrong l (4Z + n) k 1Z 100Z) then begin
            turnout_is gap votes; values_size l 4Z n; is_need_def gap needs votes need; let c = turnout gap votes in
            (if c = 0Z then () else number_in_is l (4Z + n) k c); counted_told gap needs votes need;
            begins_told (outcome_put (counted gap needs votes) []) end else () end else () end else () end else ()
  | _ -> ()
let (counted_reply_one @ total) (l : word list) (a : {a : t option list | counted_right l a}) (b : {b : t option list | counted_right l b}) : {u : unit | a === b} =
  let n = number_at l 2Z in let gap = number_at l 1Z in let votes = values_at l 4Z n in let need = number_at l (3Z + n + turnout gap votes) in counted_right_def l a; counted_right_def l b;
  ends_one (counted_question l) (counted_checks l) a b (match a with [] -> false | _ :: r -> counted_say gap votes need r) (match b with [] -> false | _ :: r -> counted_say gap votes need r) (fun _ ->
    Window_laws.first_same a b; match a, b with _ :: r, _ :: s -> counted_one gap votes need r s | _ -> ())
