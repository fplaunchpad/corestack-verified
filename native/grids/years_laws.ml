(* Section 6: the second statement says what the definition says. *)
open Bigint
open Basic_spec
open Land_spec
open Years_spec
open Plain
open Plain_laws
open Plain_years

(* {1 Votes} *)

let[@def transparent] good_classes (l : t option list) : bool = known_from_to 1Z 13Z l
let[@def transparent] is_class (c : t) : bool = 1Z <= c && c <= 14Z
let rec (in_year_good @ total) (y : t) (l : {l : t option list | good_classes l}) : {u : unit | match in_year y l with None -> true | Some c -> 1Z <= c && c <= 13Z} =
  in_year_def y l; known_from_to_def 1Z 13Z l; match l with [] -> () | v :: rest -> maybe_from_to_def 1Z v 13Z; (match v with None -> () | Some c -> from_to_def 1Z c 13Z); if y = 1Z then () else in_year_good (y - 1Z) rest
(* One year more in front moves all years by one. *)
let rec (polled_more @ total) (skip : bool) (v : t option) (l : t option list) (c : t) (y : {y : t | 0Z <= y}) : {u : unit | polled skip (v :: l) c (y + 1Z) = polled skip l c y + polled skip (v :: l) c 1Z} =
  polled_def skip (v :: l) c (y + 1Z); polled_def skip l c y; polled_def skip (v :: l) c 0Z; polled_def skip (v :: l) c 1Z;
  if y = 0Z then () else begin polled_more skip v l c (y - 1Z); ballot_def skip (v :: l) (y + 1Z); ballot_def skip l y; in_year_def (y + 1Z) (v :: l) end
[@@decreases y]
let rec (polls_are @ total) (skip : bool) (l : {l : t option list | good_classes l}) (c : {c : t | is_class c}) : {u : unit | polls skip l c = votes_for skip c l && 0Z <= polls skip l c} =
  polls_def skip l c; votes_for_def skip c l; amount_def l; known_from_to_def 1Z 13Z l; polled_def skip [] c 0Z; yes_def true; yes_def false; one_if_def true; one_if_def false;
  match l with [] -> () | v :: rest ->
    polls_are skip rest c; polls_def skip rest c; amount_is rest; polled_more skip v rest c (amount rest); polled_def skip l c 1Z; polled_def skip l c 0Z; ballot_def skip l 1Z; in_year_def 1Z l; is_vote_def skip c v;
    maybe_from_to_def 1Z v 13Z; (match v with None -> () | Some k -> from_to_def 1Z k 13Z)

(* {1 Leaders} *)

let[@def transparent] most_count (skip : bool) (l : t option list) : t = most_votes skip l 14Z
let rec (most_is @ total) (skip : bool) (l : {l : t option list | good_classes l}) (k : {k : t | k <= 14Z}) : {u : unit | 0Z <= most_votes skip l k} =
  most_votes_def skip l k; if k < 1Z then () else begin most_is skip l (k - 1Z); larger_def (votes_for skip k l) (most_votes skip l (k - 1Z)) end
[@@decreases if k < 1Z then 0Z else k]
let rec (above_all @ total) (skip : bool) (l : {l : t option list | good_classes l}) (c : {c : t | is_class c}) (k : {k : t | k <= 14Z}) :
    {u : unit | none_better skip l c k === (most_votes skip l k <= votes_for skip c l)} =
  none_better_def skip l c k; most_votes_def skip l k; polls_are skip l c; if k <= 0Z then () else begin above_all skip l c (k - 1Z); polls_are skip l k; larger_def (votes_for skip k l) (most_votes skip l (k - 1Z)) end
[@@decreases if k <= 0Z then 0Z else k]
let rec (at_most @ total) (skip : bool) (l : t option list) (c : t) (k : {k : t | c <= k}) : {u : unit | c < 1Z || votes_for skip c l <= most_votes skip l k} =
  most_votes_def skip l k; if k < 1Z then () else begin larger_def (votes_for skip k l) (most_votes skip l (k - 1Z)); if k = c then () else at_most skip l c (k - 1Z) end
[@@decreases if k < 1Z then 0Z else k]
let (leads_is @ total) (skip : bool) (l : {l : t option list | good_classes l}) (c : t) : {u : unit | c > 14Z || leads skip l c === (0Z < c && 0Z < most_count skip l && votes_for skip c l = most_count skip l)} =
  leads_def skip l c; if 0Z < c && c <= 14Z then begin polls_are skip l c; above_all skip l c 14Z; at_most skip l c 14Z end else ()
(* Counted from below and from above. *)
let rec (leading_up @ total) (skip : bool) (l : {l : t option list | good_classes l && 0Z < most_count skip l}) (k : {k : t | 0Z <= k && k <= 14Z}) :
    {u : unit | leading skip l k + leaders skip l (most_count skip l) (k + 1Z) = leaders skip l (most_count skip l) 1Z} =
  leading_def skip l k; leaders_def skip l (most_count skip l) k; yes_def true; yes_def false; one_if_def true; one_if_def false; if k = 0Z then () else begin leading_up skip l (k - 1Z); leads_is skip l k end
[@@decreases k]
let rec (none_leads @ total) (skip : bool) (l : {l : t option list | good_classes l && most_count skip l = 0Z}) (k : {k : t | k <= 14Z}) : {u : unit | leading skip l k = 0Z && lowest_ahead skip l k = 0Z} =
  leading_def skip l k; lowest_ahead_def skip l k; yes_def true; yes_def false; if k <= 0Z then () else begin none_leads skip l (k - 1Z); leads_is skip l k end
[@@decreases if k <= 0Z then 0Z else k]
let rec (lowest_up @ total) (skip : bool) (l : {l : t option list | good_classes l && 0Z < most_count skip l}) (k : {k : t | 0Z <= k && k <= 14Z}) :
    {u : unit | let low = lowest_ahead skip l k in lowest_leader skip l (most_count skip l) 1Z = (if low <> 0Z then low else lowest_leader skip l (most_count skip l) (k + 1Z)) && 0Z <= low && low <= k && (low = 0Z || leads skip l low)} =
  lowest_ahead_def skip l k; lowest_leader_def skip l (most_count skip l) k; if k = 0Z then () else begin lowest_up skip l (k - 1Z); leads_is skip l k end
[@@decreases k]
(* Some class has the most_count votes, when there are any. *)
let rec (some_leader @ total) (skip : bool) (l : {l : t option list | good_classes l}) (k : {k : t | k <= 14Z && 0Z < most_votes skip l k}) : {c : t | 1Z <= c && c <= k && votes_for skip c l = most_votes skip l k} =
  ghost_ (most_votes_def skip l k); if k < 1Z then 1Z else begin ghost_ (larger_def (votes_for skip k l) (most_votes skip l (k - 1Z))); if votes_for skip k l = most_votes skip l k then k else some_leader skip l (k - 1Z) end
[@@decreases if k < 1Z then 0Z else k]
let rec (lowest_there @ total) (skip : bool) (l : {l : t option list | good_classes l}) (c : {c : t | is_class c && leads skip l c}) (k : {k : t | c <= k}) : {u : unit | lowest_ahead skip l k <> 0Z} =
  lowest_ahead_def skip l k; if k = c then () else lowest_there skip l c (k - 1Z)
[@@decreases k - c]

(* {1 The year that decides} *)

let (led_is @ total) (skip : bool) (l : {l : t option list | good_classes l && 0Z < most_count skip l}) (y : {y : t | 1Z <= y && y <= amount l}) : {u : unit | leader_in skip l y = led_by skip l (most_count skip l) (in_year y l)} =
  let v = in_year y l in leader_in_def skip l y; ballot_def skip l y; led_by_def skip l (most_count skip l) v; in_year_good y l; leads_is skip l (ballot skip l y)
(* [rest] are the years after the first [k] of [all]. *)
let[@def] rec is_tail (all : t option list) (k : t) (rest : t option list) : bool @ ghost = ghost_ (if k <= 0Z then k = 0Z && all === rest else match all with [] -> false | _ :: later -> is_tail later (k - 1Z) rest)
[@@decreases if k <= 0Z then 0Z else k]
let rec (tail_is @ total) (all : t option list) (k : t) (rest : {l : t option list | is_tail all k l}) :
    {u : unit | 0Z <= k && amount all = k + amount rest && (match rest with [] -> true | v :: later -> in_year (k + 1Z) all === v && is_tail all (k + 1Z) later)} =
  is_tail_def all k rest; amount_def all;
  if k <= 0Z then begin in_year_def 1Z all; amount_is all; match rest with [] -> () | _ :: later -> is_tail_def all 1Z later; is_tail_def later 0Z later end
  else match all with [] -> () | _ :: more -> tail_is more (k - 1Z) rest; in_year_def (k + 1Z) all; (match rest with [] -> () | _ :: later -> is_tail_def all (k + 1Z) later)
[@@decreases if k <= 0Z then 0Z else k]
let (tail_all @ total) (all : t option list) : {u : unit | is_tail all 0Z all} = is_tail_def all 0Z all
let[@def transparent] led_in (skip : bool) (all : t option list) (y : t) : t = led_by skip all (most_count skip all) (in_year y all)

let rec (latest_is @ total) (skip : bool) (all : {l : t option list | good_classes l && 0Z < most_count skip l}) (k : t) (rest : {l : t option list | is_tail all k l}) :
    {u : unit | latest_ahead skip all (amount all) = (let c = latest_leader skip all (most_count skip all) rest in if c <> 0Z then c else latest_ahead skip all k)} =
  tail_is all k rest; latest_leader_def skip all (most_count skip all) rest; amount_is rest;
  match rest with [] -> amount_def rest | _ :: later -> amount_is later; amount_def rest; latest_is skip all (k + 1Z) later; latest_ahead_def skip all (k + 1Z); led_is skip all (k + 1Z)

let[@def transparent] from_middle (all : t option list) (y : t) : t = distance (amount all) y
let[@def transparent] near_of (skip : bool) (all : t option list) (y : t) (l : t option list) : near_middle = middle_leader skip all (most_count skip all) (amount all) y l
(* The year that is found, if one is. *)
let rec (near_year @ total) (skip : bool) (all : t option list) (k : t) (rest : {l : t option list | is_tail all k l}) :
    {y : t | let r = near_of skip all (k + 1Z) rest in r.code = 0Z || (k < y && y <= amount all && from_middle all y = r.far && led_in skip all y = r.code)} =
  ghost_ (tail_is all k rest; middle_leader_def skip all (most_count skip all) (amount all) (k + 1Z) rest; amount_is rest);
  match rest with [] -> 0Z | v :: later ->
    let y = near_year skip all (k + 1Z) later in let next = near_of skip all (k + 2Z) later in ghost_ (amount_def rest; amount_is later);
    if led_by skip all (most_count skip all) v <> 0Z && (next.code = 0Z || from_middle all (k + 1Z) <= next.far) then k + 1Z else y
(* No other year that votes for a leader is nearer, and with two as near the earlier is taken. *)
let rec (near_least @ total) (skip : bool) (all : t option list) (k : t) (rest : {l : t option list | is_tail all k l}) (y : {y : t | k < y && y <= amount all}) :
    {u : unit | let r = near_of skip all (k + 1Z) rest in let c = led_in skip all y in let d = from_middle all y in c = 0Z || (r.code <> 0Z && (r.far < d || (r.far = d && (amount all + 1Z < 2Z * y || c = r.code))))} =
  tail_is all k rest; middle_leader_def skip all (most_count skip all) (amount all) (k + 1Z) rest; amount_def rest; distance_def (amount all) y; distance_def (amount all) (k + 1Z);
  match rest with [] -> () | _ :: later -> if y = k + 1Z then () else near_least skip all (k + 1Z) later y
let rec (nearest_is @ total) (skip : bool) (all : {l : t option list | good_classes l && 0Z < most_count skip l}) (d : {d : t | 0Z <= d && (let r = near_of skip all 1Z all in r.code = 0Z || d <= r.far)}) :
    {u : unit | nearest_ahead skip all d = (near_of skip all 1Z all).code} =
  let years = amount all in let r = near_of skip all 1Z all in tail_all all; let y = near_year skip all 0Z all in nearest_ahead_def skip all d; distance_def years y;
  if years <= d then ()
  else if (years + 1Z - d) mod 2Z = 0Z then begin
    let a = (years + 1Z - d) / 2Z in let b = (years + 1Z + d) / 2Z in
    let _ : {u : unit | 2Z * a = years + 1Z - d && 2Z * b = years + 1Z + d} = () in
    distance_def years a; distance_def years b; led_is skip all a; led_is skip all b; near_least skip all 0Z all a; near_least skip all 0Z all b;
    if r.code <> 0Z && d = r.far then () else nearest_is skip all (d + 1Z) end
  else nearest_is skip all (d + 1Z)
[@@decreases if amount all <= d then 0Z else amount all - d]

(* {1 One pixel} *)

let rec (known_is @ total) (l : t option list) : {u : unit | classes_known l = known_count l} = classes_known_def l; known_count_def l; match l with [] -> () | _ :: rest -> known_is rest
(* Without a vote no year votes for a leader. *)
let rec (nothing_late @ total) (skip : bool) (l : {l : t option list | good_classes l && most_count skip l = 0Z}) (y : {y : t | y <= amount l}) : {u : unit | latest_ahead skip l y = 0Z} =
  latest_ahead_def skip l y; if y <= 0Z then () else begin nothing_late skip l (y - 1Z); leader_in_def skip l y; leads_is skip l (ballot skip l y); ballot_def skip l y; in_year_good y l end
[@@decreases if y <= 0Z then 0Z else y]
let (not_led @ total) (skip : bool) (l : {l : t option list | good_classes l && most_count skip l = 0Z}) (y : t) : {u : unit | leader_in skip l y = 0Z} = leader_in_def skip l y; leads_is skip l (ballot skip l y); ballot_def skip l y; in_year_good y l
let rec (nothing_ahead @ total) (skip : bool) (l : {l : t option list | good_classes l && most_count skip l = 0Z}) (d : t) : {u : unit | nearest_ahead skip l d = 0Z} =
  nearest_ahead_def skip l d; if amount l <= d then () else begin not_led skip l ((amount l + 1Z - d) / 2Z); not_led skip l ((amount l + 1Z + d) / 2Z); nothing_ahead skip l (d + 1Z) end
[@@decreases if amount l <= d then 0Z else amount l - d]
(* What a year votes for is 0, a class or 14. *)
let[@def transparent] in_classes (c : t) : bool = 0Z <= c && c <= 14Z
let rec (late_range @ total) (skip : bool) (all : t option list) (m : t) (l : {l : t option list | good_classes l}) : {u : unit | in_classes (latest_leader skip all m l)} =
  latest_leader_def skip all m l; known_from_to_def 1Z 13Z l; match l with [] -> () | v :: rest -> late_range skip all m rest; led_by_def skip all m v; maybe_from_to_def 1Z v 13Z; (match v with None -> () | Some c -> from_to_def 1Z c 13Z)
let rec (near_range @ total) (skip : bool) (all : t option list) (m : t) (years : t) (y : t) (l : {l : t option list | good_classes l}) : {u : unit | in_classes (middle_leader skip all m years y l).code} =
  middle_leader_def skip all m years y l; known_from_to_def 1Z 13Z l; match l with [] -> () | v :: rest -> near_range skip all m years (y + 1Z) rest; led_by_def skip all m v; maybe_from_to_def 1Z v 13Z; (match v with None -> () | Some c -> from_to_def 1Z c 13Z)
let (class_told @ total) (skip : bool) (tie : tie) (l : {l : t option list | good_classes l}) : {u : unit | some_class (class_said skip tie l) === winner skip tie l (most_count skip l)} =
  let m = most_count skip l in winner_def skip tie l m; class_said_def skip tie l; most_is skip l 14Z; some_class_def (class_said skip tie l); let low = lowest_leader skip l m 1Z in class_of_def low;
  let c = latest_leader skip l m l in class_of_def c; let r = middle_leader skip l m (amount l) 1Z l in class_of_def r.code; amount_is l; tail_all l;
  if m = 0Z then begin none_leads skip l 14Z; nothing_ahead skip l 0Z; nothing_late skip l (amount l) end
  else begin
    leading_up skip l 14Z; leaders_def skip l m 15Z; lowest_up skip l 14Z; lowest_leader_def skip l m 15Z; latest_is skip l 0Z l; latest_ahead_def skip l 0Z; distance_def (amount l) (near_year skip l 0Z l); nearest_is skip l 0Z;
    late_range skip l m l; near_range skip l m (amount l) 1Z l end
let (pixel_classes_told @ total) (skip : bool) (tie : tie) (l : {l : t option list | good_classes l}) (more : t list) :
    {u : unit | let m = most_count skip l in follow (pixel_classes skip tie l) more === maybe_written (winner skip tie l m) (m :: known_count l :: one_if (0Z < m && 1Z < leaders skip l m 1Z) :: more)} =
  let m = most_count skip l in let c = lowest_ahead skip l 14Z in pixel_classes_def skip tie l; class_told skip tie l; known_is l; most_is skip l 14Z; yes_is (2Z <= leading skip l 14Z); one_if_def (0Z < m && 1Z < leaders skip l m 1Z); one_if_def (2Z <= leading skip l 14Z);
  (if m = 0Z then none_leads skip l 14Z else begin leading_up skip l 14Z; leaders_def skip l m 15Z; lowest_up skip l 14Z; let k = some_leader skip l 14Z in leads_is skip l k; lowest_there skip l k 14Z; leads_is skip l c; polls_are skip l c end);
  let last = [ m; known_count l; one_if (0Z < m && 1Z < leaders skip l m 1Z) ] in let v = maybe_said (winner skip tie l m) in
  follow_join v last more; maybe_is (winner skip tie l m) (follow last more); follow_def last more; follow_def [ known_count l; one_if (0Z < m && 1Z < leaders skip l m 1Z) ] more; follow_def [ one_if (0Z < m && 1Z < leaders skip l m 1Z) ] more; follow_def [] more
let rec (years_told @ total) (skip : bool) (tie : tie) (pixels : {l : t option list list | rows_from_to 1Z 13Z l}) : {u : unit | years_said skip tie pixels === years_answer skip tie pixels} =
  years_said_def skip tie pixels; years_answer_def skip tie pixels; rows_from_to_def 1Z 13Z pixels;
  match pixels with [] -> () | l :: rest -> years_told skip tie rest; pixel_classes_told skip tie l (years_answer skip tie rest)
let (years_refused @ total) (years : t) (pixels : t option list list) : {u : unit | first_reason (years_reasons years pixels) === Question_spec.years_refusal years pixels} =
  years_reasons_def years pixels; Question_spec.years_refusal_def years pixels; reasons_end (); let r = { given_out = [ 61Z ]; holds_ = one_row_out 1Z 13Z pixels } in first_reason_def [ r ]; first_reason_def (years_reasons years pixels);
  out_is 1Z years 100Z; one_row_out_is 1Z 13Z pixels
