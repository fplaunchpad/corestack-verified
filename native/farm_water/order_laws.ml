(* Sections 5 and 6 from the numbers of a line to those of its answer: the order of the years has no effect, and with [worst], and one dry month
   in section 5, the moderate and the severe years are together the drought years. Refused lines are in it too. *)
open Bigint
open Rule_spec
open Question_spec
open Plain

(* {1 The order of the years} *)

(* The years with year [k] and the one behind it exchanged, counted from 0. Eight numbers are a year. Without two whole years there nothing changes. *)
let[@def] rec exchanged (k : t) (l : t list) : t list =
  match l with
  | a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: a8 :: rest ->
    if 0Z < k then a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: a8 :: exchanged (k - 1Z) rest
    else
      (match rest with
       | b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: b8 :: more -> b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: b8 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: a8 :: more
       | _ -> l)
  | _ -> l
(* A line of section 5 or 6 with two such years exchanged, and with one exchange after the other. *)
let[@def] line_exchanged (k : t) (l : t list) : t list =
  match l with
  | section :: need :: choice :: n :: years -> if section = 5Z || section = 6Z then section :: need :: choice :: n :: exchanged k years else l
  | _ -> l
let[@def] rec reordered (places : t list) (l : t list) : t list = match places with [] -> l | k :: later -> reordered later (line_exchanged k l)

(* Eight numbers in front of a list. *)
let (length_eight @ total) (a1 : t) (a2 : t) (a3 : t) (a4 : t) (a5 : t) (a6 : t) (a7 : t) (a8 : t) (r : t list) : {u : unit | length (a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: a8 :: r) = 8Z + length r} =
  length_def (a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: a8 :: r); length_def (a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: a8 :: r); length_def (a3 :: a4 :: a5 :: a6 :: a7 :: a8 :: r); length_def (a4 :: a5 :: a6 :: a7 :: a8 :: r);
  length_def (a5 :: a6 :: a7 :: a8 :: r); length_def (a6 :: a7 :: a8 :: r); length_def (a7 :: a8 :: r); length_def (a8 :: r)
let[@def] value_ok (m : t) (c : t) : bool = there_in_range 0Z 10_000Z m && there_in_range 0Z 2Z c
let[@def] pair_ok (m : t) (c : t) : bool = if is_missing m then is_missing c else not (is_missing c)
let (right_eight @ total) (a1 : t) (a2 : t) (a3 : t) (a4 : t) (a5 : t) (a6 : t) (a7 : t) (a8 : t) (r : t list) :
    {u : unit | let l = a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: a8 :: r in
      values_right l === (value_ok a1 a2 && value_ok a3 a4 && value_ok a5 a6 && value_ok a7 a8 && values_right r) && pairs_right l === (pair_ok a1 a2 && pair_ok a3 a4 && pair_ok a5 a6 && pair_ok a7 a8 && pairs_right r)} =
  let l1 = a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: a8 :: r in let l2 = a3 :: a4 :: a5 :: a6 :: a7 :: a8 :: r in let l3 = a5 :: a6 :: a7 :: a8 :: r in let l4 = a7 :: a8 :: r in
  values_right_def l1; values_right_def l2; values_right_def l3; values_right_def l4; pairs_right_def l1; pairs_right_def l2; pairs_right_def l3; pairs_right_def l4;
  value_ok_def a1 a2; value_ok_def a3 a4; value_ok_def a5 a6; value_ok_def a7 a8; pair_ok_def a1 a2; pair_ok_def a3 a4; pair_ok_def a5 a6; pair_ok_def a7 a8

(* What is looked at for a refusal is the same. *)
let rec (looks_same @ total) (k : t) (l : t list) : {u : unit | let m = exchanged k l in length m = length l && values_right m === values_right l && pairs_right m === pairs_right l} =
  exchanged_def k l;
  match l with
  | a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: a8 :: rest ->
    length_eight a1 a2 a3 a4 a5 a6 a7 a8 rest; right_eight a1 a2 a3 a4 a5 a6 a7 a8 rest;
    if 0Z < k then begin looks_same (k - 1Z) rest; let r = exchanged (k - 1Z) rest in length_eight a1 a2 a3 a4 a5 a6 a7 a8 r; right_eight a1 a2 a3 a4 a5 a6 a7 a8 r end
    else
      (match rest with
       | b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: b8 :: more ->
         let r = a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: a8 :: more in
         length_eight b1 b2 b3 b4 b5 b6 b7 b8 more; right_eight b1 b2 b3 b4 b5 b6 b7 b8 more; length_eight a1 a2 a3 a4 a5 a6 a7 a8 more; right_eight a1 a2 a3 a4 a5 a6 a7 a8 more;
         length_eight b1 b2 b3 b4 b5 b6 b7 b8 r; right_eight b1 b2 b3 b4 b5 b6 b7 b8 r
       | _ -> ())
  | _ -> ()
[@@decreases if 0Z < k then k else 0Z]
(* So are the totals, and with them all figures. *)
let rec (totals_same @ total) (need : t) (drought : drought) (k : t) (l : t list) : {u : unit | totals_of need drought (exchanged k l) === totals_of need drought l} =
  exchanged_def k l; totals_of_def need drought l; totals_of_def need drought (exchanged k l);
  match l with
  | m7 :: c7 :: m8 :: c8 :: m9 :: c9 :: m10 :: c10 :: rest ->
    if 0Z < k then totals_same need drought (k - 1Z) rest
    else
      (match rest with
       | n7 :: d7 :: n8 :: d8 :: n9 :: d9 :: n10 :: d10 :: more ->
         totals_of_def need drought rest; totals_of_def need drought (m7 :: c7 :: m8 :: c8 :: m9 :: c9 :: m10 :: c10 :: more);
         let y = with_month m7 c7 (with_month m8 c8 (with_month m9 c9 (with_month m10 c10 (no_month ())))) in let z = with_month n7 d7 (with_month n8 d8 (with_month n9 d9 (with_month n10 d10 (no_month ())))) in
         Drought_laws.years_exchanged need drought y z (totals_of need drought more)
       | _ -> ())
  | _ -> ()
[@@decreases if 0Z < k then k else 0Z]
let (figures_same @ total) (need : t) (drought : drought) (k : t) (l : t list) (tail : t list) : {u : unit | drought_figures need drought (exchanged k l) tail === drought_figures need drought l tail} =
  totals_same need drought k l; drought_figures_def need drought l tail; drought_figures_def need drought (exchanged k l) tail

let (one_exchange @ total) (k : t) (l : t list) : {u : unit | reply (Some (line_exchanged k l)) === reply (Some l)} =
  let m = line_exchanged k l in line_exchanged_def k l; reply_def (Some l); reply_def (Some m); read_def l; read_def m;
  match l with
  | section :: need :: choice :: n :: years ->
    let other = exchanged k years in
    if section = 5Z then begin
      let q = Droughts (need, choice, n, years) in let p = Droughts (need, choice, n, other) in
      looks_same k years; refusal_def q; refusal_def p; answer_def q; answer_def p; figures_same need (Dry_months choice) k years [] end
    else if section = 6Z then begin
      let kind = kind_of choice in let q = Types (need, kind, n, years) in let p = Types (need, kind, n, other) in
      looks_same k years; refusal_def q; refusal_def p; answer_def q; answer_def p; figures_same need (Typed (kind, 2Z)) k years [];
      figures_same need (Typed (kind, 1Z)) k years (drought_figures need (Typed (kind, 2Z)) years []) end
    else ()
  | _ -> ()
let rec (any_order @ total) (places : t list) (l : t list) : {u : unit | reply (Some (reordered places l)) === reply (Some l)} =
  reordered_def places l; match places with [] -> () | k :: later -> any_order later (line_exchanged k l); one_exchange k l

(* Two lines of the input whose numbers are the same but for the order of the years get the same characters. *)
let (order_of_years @ total) (places : t list) (l : t list) (line : {t : Text_spec.text | Text_spec.numbers_of (Text_spec.cut t) === Some l}) (other : {t : Text_spec.text | Text_spec.numbers_of (Text_spec.cut t) === Some (reordered places l)}) :
    {u : unit | Text_spec.answer_line other === Text_spec.answer_line line} =
  any_order places l; Text_spec.answer_line_def line; Text_spec.answer_line_def other

(* {1 The two sections together} *)

let rec (totals_right @ total) (need : t) (drought : drought) (l : t list) : {u : unit | let s = totals_of need drought l in 0Z <= s.droughts && s.droughts <= s.years} =
  totals_of_def need drought l;
  match l with
  | m7 :: c7 :: m8 :: c8 :: m9 :: c9 :: m10 :: c10 :: rest ->
    totals_right need drought rest; with_year_def need drought (with_month m7 c7 (with_month m8 c8 (with_month m9 c9 (with_month m10 c10 (no_month ()))))) (totals_of need drought rest)
  | _ -> ()

(* Of one farm: [five] is the answer of section 5 with [dry] 1, and [six] that of section 6 with [worst]. Both are refused or none is. If none is,
   N is the same three times, and D of the moderate and of the severe years add up to D of the drought years. *)
let (sections_agree @ total) (need : t) (n : t) (years : t list) :
    {u : unit | let five = reply (Some (5Z :: need :: 1Z :: n :: years)) in let six = reply (Some (6Z :: need :: 1Z :: n :: years)) in
      if number_at five 0Z = 0Z then number_at six 0Z = 0Z && number_at six 2Z = number_at five 2Z && number_at six 7Z = number_at five 2Z && number_at six 3Z + number_at six 8Z = number_at five 3Z
      else number_at six 0Z <> 0Z} =
  let l5 = 5Z :: need :: 1Z :: n :: years in let l6 = 6Z :: need :: 1Z :: n :: years in
  let five = reply (Some l5) in let six = reply (Some l6) in
  let q5 = Droughts (need, 1Z, n, years) in let q6 = Types (need, Worst, n, years) in
  reply_def (Some l5); reply_def (Some l6); read_def l5; read_def l6; two_def 1Z; kind_of_def 1Z; refusal_def q5; refusal_def q6; in_range_def 1Z 4Z 1Z; answer_def q5; answer_def q6;
  let severe = drought_figures need (Typed (Worst, 2Z)) years [] in
  drought_figures_def need (Dry_months 1Z) years []; drought_figures_def need (Typed (Worst, 2Z)) years []; drought_figures_def need (Typed (Worst, 1Z)) years severe;
  totals_right need (Dry_months 1Z) years; totals_right need (Typed (Worst, 1Z)) years; totals_right need (Typed (Worst, 2Z)) years; in_range_def 1Z 4Z need;
  if 1Z <= need then Drought_laws.types_add_up need years else ();
  Place_laws.start five; Place_laws.start six; number_at_def five 0Z; number_at_def six 0Z;
  if number_at five 0Z = 0Z then begin
    let s = Place_laws.step in s five 0Z; s five 1Z; s five 2Z; s five 3Z; s six 0Z; s six 1Z; s six 2Z; s six 3Z; s six 4Z; s six 5Z; s six 6Z; s six 7Z; s six 8Z end
  else ()
