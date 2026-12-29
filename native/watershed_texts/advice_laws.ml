(* Section 17, entry 300: the answer of advice_spec.ml is right by advice_plain.ml. *)
open Bigint
open Word_spec
open Cell_spec
open Rows_spec
open Grid_spec
open Marked_spec
open Advice_spec
open Plain
open Grid_plain
open Marked_plain
open Advice_plain
open Place_laws
open Rows_laws
open Grid_laws
open Marked_laws

(* {1 A watershed} *)

let[@def] is_land (l : word list) (p : t) (x : land_) : bool @ ghost = ghost_ (
  is_at l p x.wood && is_at l (p + 2Z) x.bush && is_at l (p + 4Z) x.kharif && is_at l (p + 6Z) x.other && is_at l (p + 8Z) x.two && is_at l (p + 10Z) x.three && is_at l (p + 12Z) x.form)
let (seven_of @ total) (l : word list) (p : t) (c : {c : cell list | stand l p c}) :
    {u : unit | match c with
      | a :: b :: k :: o :: r :: z :: f :: rest -> is_land l p { wood = a; bush = b; kharif = k; other = o; two = r; three = z; form = f } && stand l (p + 14Z) rest && count c = 7Z + count rest && 0Z <= count rest
      | _ -> 0Z <= count c && count c < 7Z} =
  stand_def l p c; count_def c;
  match c with [] -> () | a :: c -> stand_def l (p + 2Z) c; count_def c; (match c with [] -> () | b :: c -> stand_def l (p + 4Z) c; count_def c; (match c with [] -> () | k :: c -> stand_def l (p + 6Z) c; count_def c;
    (match c with [] -> () | o :: c -> stand_def l (p + 8Z) c; count_def c; (match c with [] -> () | r :: c -> stand_def l (p + 10Z) c; count_def c; (match c with [] -> () | z :: c -> stand_def l (p + 12Z) c; count_def c;
      (match c with [] -> () | f :: c -> count_up c; is_land_def l p { wood = a; bush = b; kharif = k; other = o; two = r; three = z; form = f }))))))

(* What a list of cells adds up to, and its first missing one, as a cell in front of the others. *)
let (one_added @ total) (c : cell) (l : cell list) :
    {u : unit | product_sum (single (c :: l)) = (if c.why = 0Z then num c else 0Z) + product_sum (single l) && first_gap_of (single (c :: l)) = or_else c.why (first_gap_of (single l))} =
  let one = known 1Z in known_def 1Z; num_def one; let e = { x = c; y = one } in single_def (c :: l); gap_of_def e; let more = single l in product_sum_def (e :: more); first_gap_of_def (e :: more); or_else_def c.why (first_gap_of more)
let (none_added @ total) () : {u : unit | product_sum (single []) = 0Z && first_gap_of (single []) = 0Z} = single_def []; product_sum_def []; first_gap_of_def []
let (total_told @ total) (c : cell) (l : cell list) : {u : unit | let e = single (c :: l) in let t_ = total_of 0Z e in t_.lack = first_gap_of e && t_.top = product_sum e && t_.under = 1Z} =
  let e = single (c :: l) in single_def (c :: l); total_of_def 0Z e; why_pairs_def 0Z e; answered_def (why_pairs 0Z e) true (product_sum e) 1Z
let (farmland_is @ total) (l : word list) (p : t) (x : {x : land_ | is_land l p x}) : {u : unit | let e = farmland (number_at l 7Z) x in e.lack = farm_reason l p && e.under = 1Z && (e.lack <> 0Z || e.top = farm_share l p)} =
  is_land_def l p x; let one = number_at l 7Z in farmland_def one x; farm_reason_def l p; farm_share_def l p; num_is l (p + 4Z) x.kharif; num_is l (p + 6Z) x.other; num_is l (p + 8Z) x.two; num_is l (p + 10Z) x.three;
  let l2 = [ x.three ] in let l1 = x.two :: l2 in let l0 = x.other :: l1 in none_added (); one_added x.three []; one_added x.two l2; one_added x.other l1; one_added x.kharif l0; one_added x.kharif l1; total_told x.kharif l0; total_told x.kharif l1;
  let a = why l (p + 10Z) in let b = or_else (why l (p + 8Z)) a in or_else_def a 0Z; or_else_def (why l (p + 8Z)) a; or_else_def (why l (p + 6Z)) b; or_else_def 0Z b; or_else_def (why l (p + 4Z)) b; or_else_def (why l (p + 4Z)) (or_else (why l (p + 6Z)) b)

(* {1 Conditions} *)

let (above_is @ total) (limit : t) (e : exact) (c : {c : condition | c.open_ = e.lack && (c.open_ <> 0Z || (e.under = 1Z && c.met === (limit < e.top)))}) : {u : unit | is_state_of 0Z c (is_above limit e)} =
  is_above_def limit e; satisfies_def 3Z (e.top * 1Z) (limit * e.under); judged_is 0Z 3Z limit 1Z e c
let (above_put @ total) (limit : t) (e : exact) (reason : t) (v : {v : t | e.lack = reason && (reason <> 0Z || (e.under = 1Z && e.top = v))}) (r : t option list) (items : {i : item list | is_written r i}) :
    {u : unit | is_written (put (is_above limit e) r) (Figure (reason, flag (limit < v), 1Z) :: items)} =
  let c = { open_ = reason; met = limit < v } in above_is limit e c; is_state_of_def 0Z c (is_above limit e); is_true_def c;
  over_def reason (flag (is_true c)); over_def reason (flag (limit < v)); whole_put reason (flag (limit < v)) (is_above limit e) r items
let (not_is @ total) (l : word list) (p : t) (code : t) (x : {x : cell | is_at l p x}) : {u : unit | is_state_of 0Z { open_ = why l p; met = number_at l p <> code } (is_not code x)} =
  num_is l p x; is_not_def code x; exactly_def x; let e = exactly x in satisfies_def 2Z (e.top * 1Z) (code * e.under); judged_is 0Z 2Z code 1Z e { open_ = why l p; met = number_at l p <> code }
(* Three conditions that all have to hold. *)
let (three_hold @ total) (c : condition) (d : condition) (e : condition) (s : {s : cell | is_state_of 0Z c s}) (s' : {s : cell | is_state_of 0Z d s}) (s'' : {s : cell | is_state_of 0Z e s}) :
    {u : unit | let r = if is_false c || is_false d || is_false e then 0Z else or_else c.open_ (or_else d.open_ e.open_) in Pattern_spec.pattern_state [ s; s'; s'' ] === over r (flag (is_true c && is_true d && is_true e))} =
  is_state_of_def 0Z c s; is_state_of_def 0Z d s'; is_state_of_def 0Z e s''; is_true_def c; is_true_def d; is_true_def e; is_false_def c; is_false_def d; is_false_def e; let l2 = [ s'' ] in let l1 = s' :: l2 in let l = s :: l1 in Pattern_spec.pattern_state_def l;
  Pattern_spec.some_fails_def l; Pattern_spec.some_fails_def l1; Pattern_spec.some_fails_def l2; Pattern_spec.some_fails_def []; first_missing_def l; first_missing_def l1; first_missing_def l2; first_missing_def []; num_def s; num_def s'; num_def s'';
  over_def c.open_ (flag (is_true c)); over_def d.open_ (flag (is_true d)); over_def e.open_ (flag (is_true e)); missing_def c.open_; missing_def d.open_; missing_def e.open_; known_def (flag (is_true c)); known_def (flag (is_true d)); known_def (flag (is_true e));
  flag_def true; flag_def false; or_else_def d.open_ e.open_; or_else_def c.open_ (or_else d.open_ e.open_); let r = if is_false c || is_false d || is_false e then 0Z else or_else c.open_ (or_else d.open_ e.open_) in
  over_def r (flag (is_true c && is_true d && is_true e)); missing_def r; known_def 0Z; known_def 1Z; let f = first_missing l in over_def f 1Z; missing_def f

let[@def transparent] limits_at (l : word list) : limits = { trees = number_at l 4Z; shrubs = number_at l 5Z; farms = number_at l 6Z; one = number_at l 7Z }
let (advice_is @ total) (l : word list) (p : t) (x : {x : land_ | is_land l p x}) : {u : unit | advice (limits_at l) x === over (advice_reason l p) (flag (not (is_settled l p)))} =
  let k = limits_at l in let q = p + 12Z in farmland_is l p x; is_land_def l p x; advice_def k x; not_is l q 0Z x.form; not_is l q 2Z x.form; let e = farmland k.one x in
  let c = { open_ = why l q; met = number_at l q <> 0Z } in let d = { open_ = why l q; met = number_at l q <> 2Z } in let f = { open_ = farm_reason l p; met = is_farmed l p } in is_farmed_def l p; above_is k.farms e f;
  three_hold c d f (is_not 0Z x.form) (is_not 2Z x.form) (is_above k.farms e); is_true_def c; is_true_def d; is_true_def f; is_false_def c; is_false_def d; is_false_def f; is_hilly_def l p; is_settled_def l p; advice_reason_def l p;
  let r = farm_reason l p in or_else_def (why l q) r; or_else_def (why l q) (or_else (why l q) r); let s = advice_reason l p in over_def s (flag (not (is_settled l p))); over_def s (flag (is_true c && is_true d && is_true f))

(* {1 All watersheds} *)

let rec (farms_put @ total) (l : word list) (p : t) (n : {n : t | 0Z <= n}) (c : {c : cell list | stand l p c && count c = 7Z * n}) : {u : unit | is_written (put_farmland (limits_at l) (lands c)) (farm_items l p n)} =
  let k = limits_at l in seven_of l p c; lands_def c; put_farmland_def k (lands c); farm_items_def l p n; is_written_def [] [];
  match c with
  | wood :: bush :: kharif :: other :: two :: three :: form :: rest ->
    let x = { wood; bush; kharif; other; two; three; form } in farms_put l (p + 14Z) (n - 1Z) rest; farmland_is l p x; let e = farmland k.one x in let r = put_farmland k (lands rest) in let items = farm_items l (p + 14Z) (n - 1Z) in
    is_farmed_def l p; let reason = farm_reason l p in let v = farm_share l p in above_put k.farms e reason v r items; rounded_put 1Z e reason v 1Z (put (is_above k.farms e) r) (Figure (reason, flag (is_farmed l p), 1Z) :: items)
  | _ -> ()
[@@decreases n]
let rec (advice_put @ total) (l : word list) (p : t) (n : {n : t | 0Z <= n}) (c : {c : cell list | stand l p c && count c = 7Z * n}) (r : t option list) (items : {i : item list | is_written r i}) :
    {u : unit | is_written (put_advice (limits_at l) (lands c) r) (advice_items l p n items)} =
  let k = limits_at l in seven_of l p c; lands_def c; put_advice_def k (lands c) r; advice_items_def l p n items;
  match c with
  | wood :: bush :: kharif :: other :: two :: three :: form :: rest ->
    let x = { wood; bush; kharif; other; two; three; form } in advice_put l (p + 14Z) (n - 1Z) rest r items; advice_is l p x; is_land_def l p x; num_is l p wood; num_is l (p + 2Z) bush; exactly_def wood; exactly_def bush;
    let r3 = put_advice k (lands rest) r in let i3 = advice_items l (p + 14Z) (n - 1Z) items in let s = advice_reason l p in let v = flag (not (is_settled l p)) in whole_put s v (advice k x) r3 i3; let r2 = put (advice k x) r3 in let i2 = Figure (s, v, 1Z) :: i3 in
    above_put k.shrubs (exactly bush) (why l (p + 2Z)) (number_at l (p + 2Z)) r2 i2; above_put k.trees (exactly wood) (why l p) (number_at l p) (put (is_above k.shrubs (exactly bush)) r2) (Figure (why l (p + 2Z), flag (k.shrubs < number_at l (p + 2Z)), 1Z) :: i2)
  | _ -> ()
[@@decreases n]

let (advice_told @ total) (l : word list) : {u : unit | let a = advice_reply l in settled (grid_question l 8Z 7Z 0Z) (advice_argument l) (once_size l) (advice_range l) (advice_says l a) a} =
  let a = advice_reply l in settled_def (grid_question l 8Z 7Z 0Z) (advice_argument l) (once_size l) (advice_range l) (advice_says l a) a;
  advice_reply_def l; grid_question_def l 8Z 7Z 0Z; advice_argument_def l; once_size_def l; advice_range_def l; advice_says_def l a; answer_is a; watershed_size_def l 7Z 0Z;
  amount_up l; rest_at_def l 0Z; step l 0Z; step l 1Z; step l 2Z; step l 3Z; step l 4Z; step l 5Z; step l 6Z; step l 7Z;
  match l with
  | _ :: _ :: _ :: _ :: trees :: shrubs :: farms :: _ :: rest ->
    word_is l 2Z; word_is l 3Z; amount_rest l 8Z; amount_up rest; let w = number_at l 2Z in let y = number_at l 3Z in is_grid_def 7Z 0Z w y rest; has_no_years_def w y; outside_def 1Z w 100_000Z;
    is_limit_def trees; is_limit_def shrubs; is_limit_def farms; argument_is l 4Z 0Z 1_000_000Z; argument_is l 5Z 0Z 1_000_000Z; argument_is l 6Z 0Z 1_000_000Z; argument_is l 7Z 0Z 1Z;
    if grid_question l 8Z 7Z 0Z && not (advice_argument l) && not (once_size l) then begin
      let cells = cells_of rest in cells_are l 8Z (7Z * w) 0Z 1_000_000Z; reads_all l 8Z (7Z * w); column_is l 8Z 6Z 1Z 1Z 7Z w cells 0Z 3Z;
      if advice_range l then () else begin
        farms_put l 8Z w cells; let r = put_farmland (limits_at l) (lands cells) in let items = farm_items l 8Z w in advice_put l 8Z w cells r items; size_def a; size_up (tail a 1Z); written_shows a 1Z (advice_items l 8Z w items) end end
    else ()
  | _ -> ()
let (advice_one @ total) (l : word list) (a : {a : t option list | gives a 0Z 0Z && advice_says l a}) (b : {b : t option list | gives b 0Z 0Z && advice_says l b}) : {u : unit | a === b} =
  advice_says_def l a; advice_says_def l b; same_before_def a b 0Z; one_more a b 0Z 0Z; one_shown a b 1Z (advice_items l 8Z (number_at l 2Z) (farm_items l 8Z (number_at l 2Z)))
