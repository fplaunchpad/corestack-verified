(* Sections 5 and 6: the figures of rule_spec.ml are those that plain.ml says of the numbers of the line. *)
open Bigint
open Rule_spec
open Question_spec
open Plain
open Place_laws

let[@def] is_input (l : t list) : bool =
  let n = amount l in
  0Z <= number_at l 3Z && n = 4Z + 8Z * number_at l 3Z && within 1Z (number_at l 1Z) 4Z && not (some_odd l 4Z n 2Z 0Z 10_000Z) && not (some_odd l 5Z n 2Z 0Z 2Z) && not (some_single l 4Z n)
let rec (none_single @ total) (l : t list) (i : t) (stop : {s : t | not (some_single l i s)}) (k : {k : t | 0Z <= k && i + 2Z * k < stop}) : {u : unit | gone (number_at l (i + 2Z * k)) === gone (number_at l (i + 2Z * k + 1Z))} =
  some_single_def l i stop; if k = 0Z then () else none_single l (i + 2Z) stop (k - 1Z)
[@@decreases if 0Z <= k then k else 0Z]

(* {1 One year} *)

let (month_is @ total) (l : {l : t list | is_input l}) (j : {j : t | 0Z <= j && j < number_at l 3Z}) (h : {h : t | 0Z <= h && h <= 3Z}) :
    {u : unit | let m = mai_at l j h in let c = class_at l j h in
      if gone m then one_there l j h = 0Z && mai_there l j h = 0Z && one_with l j 0Z h = 0Z && one_with l j 1Z h = 0Z && one_with l j 2Z h = 0Z
      else one_there l j h = 1Z && mai_there l j h = m && 0Z <= m && m <= 10_000Z && one_with l j 0Z h = one_if (c = 0Z) && one_with l j 1Z h = one_if (c = 1Z) && one_with l j 2Z h = one_if (c = 2Z)
        && one_with l j 0Z h + one_with l j 1Z h + one_with l j 2Z h = 1Z && 0Z <= one_with l j 0Z h && 0Z <= one_with l j 1Z h && 0Z <= one_with l j 2Z h} =
  is_input_def l; let k = 4Z * j + h in let n = amount l in
  Month_laws.none_odd l 4Z n 2Z 0Z 10_000Z k; Month_laws.none_odd l 5Z n 2Z 0Z 2Z k; none_single l 4Z n k;
  mai_at_def l j h; class_at_def l j h; odd_def 0Z 10_000Z (mai_at l j h); odd_def 0Z 2Z (class_at l j h);
  one_there_def l j h; mai_there_def l j h; one_with_def l j 0Z h; one_with_def l j 1Z h; one_with_def l j 2Z h; one_if_def true; one_if_def false

let[@def] year_at (l : t list) (j : t) : year = { there = here l j; good = votes l j 0Z; moderate = votes l j 1Z; severe = votes l j 2Z; sum = added l j }
let (year_is @ total) (l : {l : t list | is_input l}) (j : {j : t | 0Z <= j && j < number_at l 3Z}) :
    {u : unit | match rest_at l (4Z + 8Z * j) with
      | m7 :: c7 :: m8 :: c8 :: m9 :: c9 :: m10 :: c10 :: rest ->
        with_month m7 c7 (with_month m8 c8 (with_month m9 c9 (with_month m10 c10 (no_month ())))) === year_at l j && rest === rest_at l (4Z + 8Z * (j + 1Z))
        && here l j <= 4Z && here l j = votes l j 0Z + votes l j 1Z + votes l j 2Z && 0Z <= votes l j 0Z && 0Z <= votes l j 1Z && 0Z <= votes l j 2Z && 0Z <= added l j
      | _ -> false} =
  is_input_def l; let p = 4Z + 8Z * j in
  step l p; step l (p + 1Z); step l (p + 2Z); step l (p + 3Z); step l (p + 4Z); step l (p + 5Z); step l (p + 6Z); step l (p + 7Z);
  month_is l j 0Z; month_is l j 1Z; month_is l j 2Z; month_is l j 3Z;
  let v (h : t) : {u : unit | mai_at l j h = number_at l (p + 2Z * h) && class_at l j h = number_at l (p + 2Z * h + 1Z)} = mai_at_def l j h; class_at_def l j h in v 0Z; v 1Z; v 2Z; v 3Z;
  here_def l j; votes_def l j 0Z; votes_def l j 1Z; votes_def l j 2Z; added_def l j; year_at_def l j; no_month_def (); missing_def ();
  let add (h : t) (y : year) : {u : unit | let m = mai_at l j h in let c = class_at l j h in
      with_month m c y === (if gone m then y else { there = y.there + 1Z; good = y.good + one_if (c = 0Z); moderate = y.moderate + one_if (c = 1Z); severe = y.severe + one_if (c = 2Z); sum = y.sum + m })} =
    with_month_def (mai_at l j h) (class_at l j h) y; is_missing_def (mai_at l j h); missing_def () in
  let y3 = with_month (mai_at l j 3Z) (class_at l j 3Z) (no_month ()) in let y2 = with_month (mai_at l j 2Z) (class_at l j 2Z) y3 in let y1 = with_month (mai_at l j 1Z) (class_at l j 1Z) y2 in
  add 3Z (no_month ()); add 2Z y3; add 1Z y2; add 0Z y1

(* {1 The years that are asked for} *)

let[@def] asks (l : t list) (drought : drought) (k : t) : bool @ ghost = ghost_ (
  match drought with Dry_months dry -> k = 0Z && dry = number_at l 2Z | Typed (kind, cls) -> k = cls && within 1Z k 2Z && kind === kind_of (number_at l 2Z) && within 0Z (number_at l 2Z) 1Z)
let (asked_is @ total) (l : {l : t list | is_input l}) (drought : drought) (k : {k : t | asks l drought k}) (j : {j : t | 0Z <= j && j < number_at l 3Z}) :
    {u : unit | is_counted l j === not (here l j < number_at l 1Z) && (here l j = 0Z || is_drought drought (year_at l j) === is_asked l k j)} =
  is_input_def l; year_is l j; year_at_def l j; is_counted_def l j; is_asked_def l k j; asks_def l drought k; is_drought_def drought (year_at l j); kind_of_def (number_at l 2Z);
  beats_def l j k 0Z; beats_def l j k 1Z; beats_def l j k 2Z;
  match drought with Dry_months _ -> () | Typed (kind, _) -> type_of_def kind (year_at l j)

(* The sum of the means in twelfths, from the four sums. *)
let[@def] means (l : t list) (k : t) (j : t) : t = 12Z * added_from l k 1Z j + 6Z * added_from l k 2Z j + 4Z * added_from l k 3Z j + 3Z * added_from l k 4Z j
let rec (totals_are @ total) (l : {l : t list | is_input l}) (drought : drought) (k : {k : t | asks l drought k}) (j : {j : t | 0Z <= j && j <= number_at l 3Z}) :
    {u : unit | let s = totals_of (number_at l 1Z) drought (rest_at l (4Z + 8Z * j)) in
      s.years = years_from l j && s.droughts = asked_from l k j && s.twelfths = means l k j && 0Z <= s.droughts && s.droughts <= s.years} =
  let need = number_at l 1Z in let r = rest_at l (4Z + 8Z * j) in
  is_input_def l; totals_of_def need drought r; years_from_def l j; asked_from_def l k j; means_def l k j;
  added_from_def l k 1Z j; added_from_def l k 2Z j; added_from_def l k 3Z j; added_from_def l k 4Z j;
  if j = number_at l 3Z then step l (amount l)
  else begin
    totals_are l drought k (j + 1Z); means_def l k (j + 1Z); year_is l j; asked_is l drought k j; year_at_def l j; twelfths_of_def (year_at l j);
    with_year_def need drought (year_at l j) (totals_of need drought (rest_at l (4Z + 8Z * (j + 1Z))))
  end
[@@decreases if 0Z <= number_at l 3Z - j then number_at l 3Z - j else 0Z]

(* {1 Five figures}  They stand in the answer from place [p] on. *)

let (five_told @ total) (l : {l : t list | is_input l}) (drought : drought) (k : {k : t | asks l drought k}) (a : t list) (tail : t list)
    (p : {p : t | 0Z <= p && rest_at a p === drought_figures (number_at l 1Z) drought (rest_at l 4Z) tail}) : {u : unit | drought_says l a k p && p + 5Z <= amount a && rest_at a (p + 5Z) === tail} =
  is_input_def l; drought_figures_def (number_at l 1Z) drought (rest_at l 4Z) tail; drought_says_def l a k p; totals_are l drought k 0Z; means_def l k 0Z; missing_def ();
  step a p; step a (p + 1Z); step a (p + 2Z); step a (p + 3Z); step a (p + 4Z);
  let s = totals_of (number_at l 1Z) drought (rest_at l 4Z) in
  if s.droughts = 0Z then () else begin Month_laws.rounds_is (100Z * s.years) s.droughts; Month_laws.rounds_is s.twelfths (12Z * s.droughts) end

let (input_is @ total) (l : t list) (n : {n : t | n = number_at l 3Z && n <= 1_000Z && amount l = 4Z + 8Z * n && within 1Z (number_at l 1Z) 4Z && values_right (rest_at l 4Z) && pairs_right (rest_at l 4Z)}) : {u : unit | is_input l} =
  is_input_def l; amount_up l; amount_rest l 4Z; amount_up (rest_at l 4Z); Refusal_laws.pairs_are l 4Z (4Z * n)

let (droughts_told @ total) (l : t list) (need : t) (dry : t) (n : t) (years : {b : t list | let q = Droughts (need, dry, n, b) in stands l q && refusal q = 0Z}) :
    {u : unit | let a = 0Z :: drought_figures need (Dry_months dry) years [] in number_at a 0Z = 0Z && amount a = 6Z && drought_says l a 0Z 1Z} =
  let q = Droughts (need, dry, n, years) in let a = 0Z :: drought_figures need (Dry_months dry) years [] in
  stands_def l q; refusal_def q; in_range_def 1Z 4Z need; amount_up years; amount_rest l 4Z; input_is l n; asks_def l (Dry_months dry) 0Z; start a; step a 0Z;
  five_told l (Dry_months dry) 0Z a [] 1Z; step a 5Z; step a 6Z
let (types_told @ total) (l : t list) (need : t) (kind : kind) (n : t) (years : {b : t list | let q = Types (need, kind, n, b) in stands l q && refusal q = 0Z}) :
    {u : unit | let a = 0Z :: drought_figures need (Typed (kind, 1Z)) years (drought_figures need (Typed (kind, 2Z)) years []) in number_at a 0Z = 0Z && amount a = 11Z && drought_says l a 1Z 1Z && drought_says l a 2Z 6Z} =
  let q = Types (need, kind, n, years) in let more = drought_figures need (Typed (kind, 2Z)) years [] in let a = 0Z :: drought_figures need (Typed (kind, 1Z)) years more in
  stands_def l q; refusal_def q; in_range_def 1Z 4Z need; amount_up years; amount_rest l 4Z; input_is l n; asks_def l (Typed (kind, 1Z)) 1Z; asks_def l (Typed (kind, 2Z)) 2Z; start a; step a 0Z;
  five_told l (Typed (kind, 1Z)) 1Z a more 1Z; five_told l (Typed (kind, 2Z)) 2Z a [] 6Z; step a 10Z; step a 11Z

(* {1 The two sections together}  With [worst], and with one dry month in section 5, the moderate and the severe years are the drought years, and
   the sums of their means add up too. *)

let rec (types_add_up @ total) (need : {n : t | 1Z <= n}) (l : t list) :
    {u : unit | let all = totals_of need (Dry_months 1Z) l in let moderate = totals_of need (Typed (Worst, 1Z)) l in let severe = totals_of need (Typed (Worst, 2Z)) l in
      moderate.years = all.years && severe.years = all.years && moderate.droughts + severe.droughts = all.droughts && moderate.twelfths + severe.twelfths = all.twelfths} =
  totals_of_def need (Dry_months 1Z) l; totals_of_def need (Typed (Worst, 1Z)) l; totals_of_def need (Typed (Worst, 2Z)) l;
  match l with
  | m7 :: c7 :: m8 :: c8 :: m9 :: c9 :: m10 :: c10 :: rest ->
    let y4 = no_month () in let y3 = with_month m10 c10 y4 in let y2 = with_month m9 c9 y3 in let y1 = with_month m8 c8 y2 in let y = with_month m7 c7 y1 in
    no_month_def (); with_month_def m10 c10 y4; with_month_def m9 c9 y3; with_month_def m8 c8 y2; with_month_def m7 c7 y1; one_if_def true; one_if_def false;
    types_add_up need rest; let u (d : drought) : {u : unit | with_year need d y (totals_of need d rest) === (if y.there < need then totals_of need d rest else if is_drought d y then
        { years = (totals_of need d rest).years + 1Z; droughts = (totals_of need d rest).droughts + 1Z; twelfths = (totals_of need d rest).twelfths + twelfths_of y }
        else { years = (totals_of need d rest).years + 1Z; droughts = (totals_of need d rest).droughts; twelfths = (totals_of need d rest).twelfths })} = with_year_def need d y (totals_of need d rest) in
    u (Dry_months 1Z); u (Typed (Worst, 1Z)); u (Typed (Worst, 2Z)); is_drought_def (Dry_months 1Z) y; is_drought_def (Typed (Worst, 1Z)) y; is_drought_def (Typed (Worst, 2Z)) y; type_of_def Worst y
  | _ -> ()

(* Two years that stand next to each other can be exchanged, so the order of the years has no effect. *)
let (years_exchanged @ total) (need : t) (drought : drought) (y : year) (z : year) (s : totals) : {u : unit | with_year need drought y (with_year need drought z s) === with_year need drought z (with_year need drought y s)} =
  with_year_def need drought y (with_year need drought z s); with_year_def need drought z s; with_year_def need drought z (with_year need drought y s); with_year_def need drought y s
