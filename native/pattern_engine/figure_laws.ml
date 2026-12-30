(* Laws for a reader, in the words of figure_plain.ml: when a pattern holds and when it is unknown, and what one more watershed, year, village or condition changes. They
   are about question_spec.ml, whose answer is the only right one for a line. *)
open Bigint
open Word_spec
open Cell_spec
open Rows_spec
open Grid_spec
open Marked_spec
open Pattern_spec
open Layers_spec
open Reduce_spec
open Engine_spec
open Figure_plain

(* {1 A condition and a pattern} *)

let (compared_is @ total) (op : {op : t | 1Z <= op && op <= 6Z}) (a : t) (b : t) : {u : unit | compared op a b === holds op a b} = compared_def op a b; holds_def op a b
let[@def] has_sign (c : condition) : bool = 1Z <= number c.op && number c.op <= 6Z
let[@def] rec have_signs (l : condition list) : bool = match l with [] -> true | c :: more -> has_sign c && have_signs more
let (value_is @ total) (c : {c : condition | has_sign c}) (x : {x : value | is_whole x}) :
    {u : unit | of_one (number c.op) (limit_of c) x === (if value_meets c x then known 1Z else if no_value x then missing x.r else known 0Z)} =
  has_sign_def c; value_meets_def c x; no_value_def x; is_whole_def x; of_one_def (number c.op) (limit_of c) x; limit_of_def c; one_if_def true; one_if_def false;
  match x.f with None -> () | Some f -> compares_def (number c.op) f (limit_of c); compared_is (number c.op) (f.up * number c.down_) (number c.up_ * f.down)
let rec (values_are @ total) (c : {c : condition | has_sign c}) (l : {l : value list | are_whole l}) :
    {u : unit | some_holds (number c.op) (limit_of c) l === one_meets c l && first_unknown l = reason_among l && (reason_among l <> 0Z) === one_silent l} =
  let op = number c.op in let limit = limit_of c in are_whole_def l; some_holds_def op limit l; one_meets_def c l; first_unknown_def l; reason_among_def l; one_silent_def l;
  match l with
  | [] -> ()
  | x :: more -> values_are c more; has_sign_def c; value_meets_def c x; no_value_def x; is_whole_def x; limit_of_def c; (match x.f with None -> () | Some f -> compares_def op f limit; compared_is op (f.up * number c.down_) (number c.up_ * f.down))
let rec (entry_is @ total) (x : {x : entry list | whole_entries x}) (i : t) :
    {u : unit | entry_at x i === entry_number x i && (match entry_number x i with One v -> is_whole v | Any l -> are_whole l | Absent r -> r <> 0Z)} =
  whole_entries_def x; entry_at_def x i; entry_number_def x i; match x with [] -> () | _ :: more -> entry_is more (i - 1Z)
(* A condition holds when the value meets the limit, for villages when one of them does. It is undecided when none does and a value is not known, and else it fails. With
   [unknown] = 1 an undecided one fails. *)
let (condition_told @ total) (unknown : t) (x : {x : entry list | whole_entries x}) (c : {c : condition | has_sign c}) :
    {u : unit | state unknown x c === (if meets x c then known 1Z else if is_open x c && unknown <> 1Z then missing (open_reason x c) else known 0Z) && (not (is_open x c) || (open_reason x c <> 0Z && not (meets x c)))} =
  state_def unknown x c; meets_def x c; is_open_def x c; open_reason_def x c; let i = number c.figure_ in entry_is x i; known_def 1Z; known_def 0Z; missing_def (open_reason x c);
  match entry_number x i with
  | One v -> value_is c v; is_whole_def v
  | Any l -> values_are c l; of_any_def (number c.op) (limit_of c) l; over_def (first_unknown l) 0Z
  | Absent _ -> ()
let rec (counts_told @ total) (unknown : {k : t | 0Z <= k && k <= 1Z}) (x : {x : entry list | whole_entries x}) (l : {l : condition list | have_signs l}) :
    {u : unit | let s = states unknown x l in let m = met x l in let o = left_open x l in 0Z <= m && 0Z <= o && m + o <= many l && how_many_hold s = m
      && some_fails s === (if unknown = 1Z then m < many l else m + o < many l) && first_missing s = (if unknown = 1Z then 0Z else first_open x l) && (first_open x l <> 0Z) === (1Z <= o)} =
  let s = states unknown x l in have_signs_def l; states_def unknown x l; met_def x l; left_open_def x l; many_def l; how_many_hold_def s; some_fails_def s; first_missing_def s; first_open_def x l;
  match l with
  | [] -> ()
  | c :: more -> counts_told unknown x more; condition_told unknown x c; if_so_def (meets x c); if_so_def (is_open x c); let a = state unknown x c in num_def a; one_if_def (a.why = 0Z && num a = 1Z); known_def 1Z; known_def 0Z; missing_def (open_reason x c)
(* A pattern holds exactly when all its conditions do. It is unknown when none fails and one is undecided, with the reason of the first of these. Else it fails. *)
let (pattern_told @ total) (unknown : {k : t | 0Z <= k && k <= 1Z}) (x : {x : entry list | whole_entries x}) (p : {p : pattern | have_signs p.conditions}) :
    {u : unit | let c = p.conditions in pattern_in unknown p x === (if it_holds x c then known 1Z else if it_is_open unknown x c then missing (first_open x c) else known 0Z)
      && not (it_holds x c && it_is_open unknown x c) && (not (it_is_open unknown x c) || first_open x c <> 0Z) && how_many_hold (states unknown x c) = met x c} =
  let c = p.conditions in counts_told unknown x c; pattern_in_def unknown p x; let s = states unknown x c in pattern_state_def s; over_def (first_missing s) 1Z; it_holds_def x c; it_is_open_def unknown x c

(* {1 One more condition, and their order} *)

let rec (condition_put @ total) (x : entry list) (front : condition list) (c : condition) (back : condition list) :
    {u : unit | let l = behind front back in let more = behind front (c :: back) in met x more = met x l + if_so (meets x c) && left_open x more = left_open x l + if_so (is_open x c) && many more = many l + 1Z} =
  behind_def front back; behind_def front (c :: back); let l = behind front back in let more = behind front (c :: back) in met_def x l; met_def x more; left_open_def x l; left_open_def x more; many_def l; many_def more; match front with [] -> () | _ :: f -> condition_put x f c back
let rec (signs_up @ total) (front : condition list) (back : condition list) : {u : unit | have_signs (behind front back) === (have_signs front && have_signs back)} =
  behind_def front back; have_signs_def front; have_signs_def (behind front back); match front with [] -> () | _ :: f -> signs_up f back
(* With one more condition, at any place, a pattern holds exactly when it held and the condition holds. *)
let (one_condition_more @ total) (unknown : {k : t | 0Z <= k && k <= 1Z}) (x : {x : entry list | whole_entries x}) (front : condition list) (c : condition) (back : {b : condition list | have_signs (behind front (c :: b))}) :
    {u : unit | let l = behind front back in let more = behind front (c :: back) in it_holds x more === (it_holds x l && meets x c) && met x more = met x l + if_so (meets x c)} =
  condition_put x front c back; signs_up front (c :: back); signs_up front back; have_signs_def (c :: back); let l = behind front back in counts_told unknown x l; it_holds_def x l; it_holds_def x (behind front (c :: back)); if_so_def (meets x c)
(* Two neighbours that change places, and so any other order, leave the state and the number of conditions that hold as they are. Only the reason can be another. *)
let (conditions_change_places @ total) (unknown : {k : t | 0Z <= k && k <= 1Z}) (x : {x : entry list | whole_entries x}) (counted : word) (front : condition list) (a : condition) (b : condition) (back : {r : condition list | have_signs (behind front (a :: b :: r))}) :
    {u : unit | let p = { counted; conditions = behind front (a :: b :: back) } in let q = { counted; conditions = behind front (b :: a :: back) } in
      (pattern_in unknown p x).v === (pattern_in unknown q x).v && met x p.conditions = met x q.conditions} =
  condition_put x front a (b :: back); condition_put x front b back; condition_put x front b (a :: back); condition_put x front a back; signs_up front (a :: b :: back); signs_up front (b :: a :: back);
  have_signs_def (a :: b :: back); have_signs_def (b :: back); have_signs_def (b :: a :: back); have_signs_def (a :: back);
  let p = { counted; conditions = behind front (a :: b :: back) } in let q = { counted; conditions = behind front (b :: a :: back) } in pattern_told unknown x p; pattern_told unknown x q;
  it_holds_def x p.conditions; it_holds_def x q.conditions; it_is_open_def unknown x p.conditions; it_is_open_def unknown x q.conditions; known_def 1Z; known_def 0Z; missing_def (first_open x p.conditions); missing_def (first_open x q.conditions)

(* {1 The answer of a watershed} *)

let[@def] rec table_signs (l : pattern list) : bool = match l with [] -> true | p :: more -> have_signs p.conditions && table_signs more
(* For each pattern what is said of it, and behind them how many counted ones hold and how many are unknown. *)
let rec (watershed_told @ total) (unknown : {k : t | 0Z <= k && k <= 1Z}) (x : {x : entry list | whole_entries x}) (l : {l : pattern list | table_signs l}) (hold : t) (open_ : t) (rest : t option list) :
    {u : unit | pattern_answers unknown x l hold open_ rest === said unknown x l (Some (hold + counted_that_hold x l) :: Some (open_ + counted_open unknown x l) :: rest)} =
  let last = Some (hold + counted_that_hold x l) :: Some (open_ + counted_open unknown x l) :: rest in
  table_signs_def l; pattern_answers_def unknown x l hold open_ rest; counted_that_hold_def x l; counted_open_def unknown x l; said_def unknown x l last;
  match l with
  | [] -> ()
  | p :: more ->
    let c = p.conditions in pattern_told unknown x p; pattern_in_def unknown p x; let s = pattern_in unknown p x in let one = number p.counted = 1Z in num_def s; one_if_def (one && s.why = 0Z && num s = 1Z); one_if_def (one && s.why <> 0Z);
    if_so_def (one && it_holds x c); if_so_def (one && it_is_open unknown x c); known_def 1Z; known_def 0Z; missing_def (first_open x c);
    let h = hold + one_if (one && s.why = 0Z && num s = 1Z) in let o = open_ + one_if (one && s.why <> 0Z) in watershed_told unknown x more h o rest; put_def s (Some (how_many_hold (states unknown x c)) :: pattern_answers unknown x more h o rest)
(* The intensity, the unknown ones and those that fail are together the patterns that count. *)
let rec (counted_together @ total) (unknown : {k : t | 0Z <= k && k <= 1Z}) (x : {x : entry list | whole_entries x}) (l : {l : pattern list | table_signs l}) :
    {u : unit | counted_that_hold x l + counted_open unknown x l + counted_that_fail unknown x l = counted_ l && 0Z <= counted_that_hold x l && 0Z <= counted_open unknown x l && 0Z <= counted_that_fail unknown x l} =
  table_signs_def l; counted_that_hold_def x l; counted_open_def unknown x l; counted_that_fail_def unknown x l; counted__def l;
  match l with
  | [] -> ()
  | p :: more -> counted_together unknown x more; pattern_told unknown x p; let c = p.conditions in let one = number p.counted = 1Z in if_so_def one; if_so_def (one && it_holds x c); if_so_def (one && it_is_open unknown x c); if_so_def (one && not (it_holds x c) && not (it_is_open unknown x c))
(* Whether what is undecided fails or not has no effect on what holds. *)
let (open_or_fails @ total) (x : {x : entry list | whole_entries x}) (p : {p : pattern | have_signs p.conditions}) :
    {u : unit | let a = pattern_in 0Z p x in let b = pattern_in 1Z p x in (a === known 1Z) === (b === known 1Z) && b.why = 0Z && (a.why <> 0Z || a === b)} =
  pattern_told 0Z x p; pattern_told 1Z x p; let c = p.conditions in it_is_open_def 1Z x c; known_def 1Z; known_def 0Z; missing_def (first_open x c)

(* {1 The tehsil} *)

(* For each pattern: how many watersheds it holds in, how many it is unknown in, and 1 when it holds in one. *)
let rec (watersheds_counted @ total) (unknown : {k : t | 0Z <= k && k <= 1Z}) (p : {p : pattern | have_signs p.conditions}) (l : {l : entry list list | all_whole l}) :
    {u : unit | let c = p.conditions in holds_in unknown p l = holding c l && unknown_in unknown p l = opening unknown c l && 0Z <= holding c l && (0Z < holding c l) === somewhere c l} =
  let c = p.conditions in all_whole_def l; holds_in_def unknown p l; unknown_in_def unknown p l; holding_def c l; opening_def unknown c l; somewhere_def c l;
  match l with
  | [] -> ()
  | x :: more ->
    watersheds_counted unknown p more; pattern_told unknown x p; let s = pattern_in unknown p x in num_def s; one_if_def (s.why = 0Z && num s = 1Z); one_if_def (s.why <> 0Z); if_so_def (it_holds x c); if_so_def (it_is_open unknown x c);
    known_def 1Z; known_def 0Z; missing_def (first_open x c)
let rec (tehsil_told @ total) (unknown : {k : t | 0Z <= k && k <= 1Z}) (table : {t : pattern list | table_signs t}) (l : {l : entry list list | all_whole l}) : {u : unit | tehsil unknown table l === said_of_all unknown table l} =
  table_signs_def table; tehsil_def unknown table l; said_of_all_def unknown table l; match table with [] -> () | p :: more -> watersheds_counted unknown p l; let n = holds_in unknown p l in one_if_def (0Z < n); if_so_def (somewhere p.conditions l); tehsil_told unknown more l
(* One more watershed, at any place, adds its own, and the answers of the others stand in front of its answer and behind it as before. *)
let rec (watershed_put @ total) (unknown : t) (c : condition list) (front : entry list list) (x : entry list) (back : entry list list) :
    {u : unit | let l = behind front back in let more = behind front (x :: back) in holding c more = holding c l + if_so (it_holds x c) && opening unknown c more = opening unknown c l + if_so (it_is_open unknown x c) && somewhere c more === (somewhere c l || it_holds x c)} =
  behind_def front back; behind_def front (x :: back); let l = behind front back in let more = behind front (x :: back) in holding_def c l; holding_def c more; opening_def unknown c l; opening_def unknown c more; somewhere_def c l; somewhere_def c more;
  match front with [] -> () | _ :: f -> watershed_put unknown c f x back
let rec (answers_stand @ total) (unknown : t) (table : pattern list) (front : entry list list) (back : entry list list) (rest : t option list) :
    {u : unit | watersheds_answers unknown table (behind front back) rest === watersheds_answers unknown table front (watersheds_answers unknown table back rest)} =
  behind_def front back; watersheds_answers_def unknown table (behind front back) rest; watersheds_answers_def unknown table front (watersheds_answers unknown table back rest); match front with [] -> () | _ :: f -> answers_stand unknown table f back rest
let rec (said_in_order @ total) (unknown : t) (table : pattern list) (front : entry list list) (back : entry list list) (rest : t option list) :
    {u : unit | said_of_each unknown table (behind front back) rest === said_of_each unknown table front (said_of_each unknown table back rest)} =
  behind_def front back; said_of_each_def unknown table (behind front back) rest; said_of_each_def unknown table front (said_of_each unknown table back rest); match front with [] -> () | _ :: f -> said_in_order unknown table f back rest
(* Two neighbours that change places, and so any other order, leave the answers of the tehsil as they are. *)
let rec (watersheds_change_places @ total) (unknown : t) (table : pattern list) (front : entry list list) (x : entry list) (y : entry list) (back : entry list list) :
    {u : unit | said_of_all unknown table (behind front (x :: y :: back)) === said_of_all unknown table (behind front (y :: x :: back))} =
  let a = behind front (x :: y :: back) in let b = behind front (y :: x :: back) in said_of_all_def unknown table a; said_of_all_def unknown table b;
  match table with
  | [] -> ()
  | p :: more ->
    let c = p.conditions in watershed_put unknown c front x (y :: back); watershed_put unknown c front y back; watershed_put unknown c front y (x :: back); watershed_put unknown c front x back; watersheds_change_places unknown more front x y back

let rec (rows_go_on @ total) (i : {i : t | 1Z <= i}) (l : column list) : {u : unit | rows_of_it (i - 1Z) (later_rows l) === rows_of_it i l} =
  later_rows_def l; rows_of_it_def i l; rows_of_it_def (i - 1Z) (later_rows l); match l with [] -> () | c :: more -> row_number_def i c.rows_; row_number_def (i - 1Z) []; rows_go_on i more
let rec (rows_first @ total) (l : column list) : {u : unit | rows_of_it 0Z l === first_rows l} = first_rows_def l; rows_of_it_def 0Z l; match l with [] -> () | c :: more -> row_number_def 0Z c.rows_; rows_first more
let rec (names_go_on @ total) (i : {i : t | 1Z <= i}) (l : Names_spec.name list list) : {u : unit | names_of_it (i - 1Z) (later_names l) === names_of_it i l} =
  later_names_def l; names_of_it_def i l; names_of_it_def (i - 1Z) (later_names l); match l with [] -> () | c :: more -> name_number_def i c; name_number_def (i - 1Z) []; names_go_on i more
let rec (names_first @ total) (l : Names_spec.name list list) : {u : unit | names_of_it 0Z l === first_names l} = first_names_def l; names_of_it_def 0Z l; match l with [] -> () | c :: more -> name_number_def 0Z c; names_first more
(* The figures of a watershed come from its own row in each column, its own names and its own list, and from nothing that another watershed has. *)
let rec (stands_alone @ total) (q : given) (lists : lists) (wanted : wanted list) (w : t) (last : t) (columns : column list) (names : Names_spec.name list list) (i : {i : t | 0Z <= i && w + i <= last}) :
    {u : unit | watershed_number i (watersheds_from q lists wanted w last columns names) === figures_of q { rows = rows_of_it i columns; names = names_of_it i names; villages = list_at lists (w + i) } wanted} =
  let l = watersheds_from q lists wanted w last columns names in watersheds_from_def q lists wanted w last columns names; watershed_number_def i l;
  if i = 0Z then begin rows_first columns; names_first names end else begin rows_go_on i columns; names_go_on i names; stands_alone q lists wanted (w + 1Z) last (later_rows columns) (later_names names) (i - 1Z) end
[@@decreases if i <= 0Z then 0Z else i]

(* {1 The figures have a number or a reason} *)

let (value_whole @ total) (e : exact) : {u : unit | is_whole (as_value e)} = as_value_def e; is_whole_def (as_value e); no_value_def (as_value e)
let rec (amounts_whole @ total) (values : values) (l : t list) : {u : unit | are_whole (amounts_of values l)} =
  amounts_of_def values l; are_whole_def (amounts_of values l); match l with [] -> () | v :: more -> value_whole (exactly (amount_of values v)); amounts_whole values more
let (figure_whole @ total) (q : given) (own : {o : own | match o.villages with Unlisted r -> r <> 0Z | Listed _ -> true}) (f : wanted) : {u : unit | match figure_of q own f with One v -> is_whole v | Any l -> are_whole l | Absent r -> r <> 0Z} =
  figure_of_def q own f; value_whole (single_figure q own f); let values = values_at q.values (first_of f.columns) in village_figure_def values own.villages; match own.villages with Unlisted _ -> () | Listed l -> amounts_whole values (different [] l)
let rec (figures_whole @ total) (q : given) (own : {o : own | match o.villages with Unlisted r -> r <> 0Z | Listed _ -> true}) (l : wanted list) : {u : unit | whole_entries (figures_of q own l)} =
  figures_of_def q own l; whole_entries_def (figures_of q own l); match l with [] -> () | f :: more -> figure_whole q own f; figures_whole q own more
let rec (watersheds_whole @ total) (q : given) (lists : lists) (wanted : wanted list) (w : t) (last : t) (columns : column list) (names : Names_spec.name list list) : {u : unit | all_whole (watersheds_from q lists wanted w last columns names)} =
  let l = watersheds_from q lists wanted w last columns names in watersheds_from_def q lists wanted w last columns names; all_whole_def l;
  if last < w then () else begin list_at_def lists w; figures_whole q { rows = first_rows columns; names = first_names names; villages = list_at lists w } wanted; watersheds_whole q lists wanted (w + 1Z) last (later_rows columns) (later_names names) end
[@@decreases if last < w then 0Z else last - w + 1Z]

(* {1 The whole answer}  The answer of a question that is not refused is 0 and what figure_plain.ml says of its figures. *)

let rec (signs_are @ total) (top : t) (n : t) (l : {l : condition list | are_conditions top n l}) : {u : unit | have_signs l} =
  are_conditions_def top n l; have_signs_def l; match l with [] -> () | c :: more -> signs_are top n more; is_condition_def top n c; is_from_to_def 1Z c.op 6Z; number_def c.op; has_sign_def c
let rec (table_is_signed @ total) (top : t) (n : t) (l : {l : pattern list | is_table top n l}) : {u : unit | table_signs l} =
  is_table_def top n l; table_signs_def l; match l with [] -> () | p :: more -> signs_are top n p.conditions; table_is_signed top n more
let rec (each_told @ total) (unknown : {k : t | 0Z <= k && k <= 1Z}) (table : {t : pattern list | table_signs t}) (l : {l : entry list list | all_whole l}) (rest : t option list) :
    {u : unit | watersheds_answers unknown table l rest === said_of_each unknown table l rest} =
  all_whole_def l; watersheds_answers_def unknown table l rest; said_of_each_def unknown table l rest; match l with [] -> () | x :: more -> each_told unknown table more rest; watershed_told unknown x table 0Z 0Z (watersheds_answers unknown table more rest)
let (answer_told @ total) (unknown : {k : t | 0Z <= k && k <= 1Z}) (w : t) (unrated : t) (crit : t) (k : counts) (q : {q : engine | right_arguments k q}) :
    {u : unit | let l = engine_figures w unrated crit q in engine_answer unknown q.table l === said_in_all unknown q.table l} =
  right_arguments_def k q; table_is_signed (ten_to 300Z) k.some_f q.table; engine_figures_def w unrated crit q; watersheds_whole { unrated; crit; values = q.values_ } q.lists_ q.wanted_ 1Z w q.columns_ q.names_;
  let l = engine_figures w unrated crit q in engine_answer_def unknown q.table l; said_in_all_def unknown q.table l; tehsil_told unknown q.table l; each_told unknown q.table l (tehsil unknown q.table l)

(* The counts of a table in plain words, for any figures: what holds, what is undecided and what fails are together the patterns that count, and with [unknown] = 1 none is undecided. *)
let rec (open_up @ total) (x : entry list) (l : condition list) : {u : unit | 0Z <= met x l && 0Z <= left_open x l && met x l + left_open x l <= many l} =
  met_def x l; left_open_def x l; many_def l; match l with [] -> () | c :: more -> open_up x more; is_open_def x c; if_so_def (meets x c); if_so_def (is_open x c)
let rec (parts_together @ total) (unknown : t) (x : entry list) (l : pattern list) :
    {u : unit | counted_that_hold x l + counted_open unknown x l + counted_that_fail unknown x l = counted_ l && 0Z <= counted_that_hold x l && 0Z <= counted_open unknown x l && 0Z <= counted_that_fail unknown x l && (unknown = 0Z || counted_open unknown x l = 0Z)} =
  counted_that_hold_def x l; counted_open_def unknown x l; counted_that_fail_def unknown x l; counted__def l;
  match l with
  | [] -> ()
  | p :: more -> parts_together unknown x more; let c = p.conditions in it_holds_def x c; it_is_open_def unknown x c; let one = number p.counted = 1Z in if_so_def one; if_so_def (one && it_holds x c); if_so_def (one && it_is_open unknown x c); if_so_def (one && not (it_holds x c) && not (it_is_open unknown x c))
(* Two neighbours in the order of the conditions, in the same words. *)
let (any_order @ total) (unknown : t) (x : entry list) (front : condition list) (a : condition) (b : condition) (back : condition list) :
    {u : unit | let l = behind front (a :: b :: back) in let m = behind front (b :: a :: back) in met x l = met x m && it_holds x l === it_holds x m && it_is_open unknown x l === it_is_open unknown x m} =
  condition_put x front a (b :: back); condition_put x front b back; condition_put x front b (a :: back); condition_put x front a back; let l = behind front (a :: b :: back) in let m = behind front (b :: a :: back) in
  it_holds_def x l; it_holds_def x m; it_is_open_def unknown x l; it_is_open_def unknown x m
let (condition_more @ total) (x : entry list) (front : condition list) (c : condition) (back : condition list) :
    {u : unit | let l = behind front back in let more = behind front (c :: back) in it_holds x more === (it_holds x l && meets x c) && met x more = met x l + if_so (meets x c) && left_open x more = left_open x l + if_so (is_open x c)} =
  condition_put x front c back; let l = behind front back in open_up x l; it_holds_def x l; it_holds_def x (behind front (c :: back)); if_so_def (meets x c)
