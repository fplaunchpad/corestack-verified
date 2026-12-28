(* Section 4: the figures of rule_spec.ml are those that plain.ml says of the numbers of the line. *)
open Bigint
open Rule_spec
open Question_spec
open Plain
open Place_laws

let[@def] is_input (l : t list) : bool =
  let v (i : t) = number_at l i in
  amount l = 44Z && within 0Z (v 1Z) 2Z && within 0Z (v 2Z) 1Z && within 0Z (v 3Z) 1Z && 1Z <= v 7Z
  && not (some_odd l 8Z 44Z 3Z 0Z 1_000_000Z) && not (some_odd l 9Z 44Z 3Z 0Z 1_000_000Z) && not (some_odd l 10Z 44Z 3Z 0Z 50_000_000_000_000_000Z)
  && not (odd 0Z 1_000_000_000Z (v 4Z)) && not (odd 0Z 1_000_000_000Z (v 5Z)) && (v 6Z = missing () * v 7Z || 0Z <= v 6Z)

(* AET, PET and corrected AET of month [i], and what the months are from there on. *)
let (month_is @ total) (l : {l : t list | is_input l}) (i : {i : t | 1Z <= i && i <= 12Z}) :
    {u : unit | match rest_at l (5Z + 3Z * i) with
      | aet :: pet :: w :: rest ->
        aet = number_at l (5Z + 3Z * i) && pet = number_at l (6Z + 3Z * i) && w = number_at l (7Z + 3Z * i) && rest === rest_at l (5Z + 3Z * (i + 1Z))
        && (gone aet || 0Z <= aet) && (gone pet || 0Z <= pet) && (gone w || 0Z <= w)
      | _ -> false} =
  is_input_def l; step l (5Z + 3Z * i); step l (6Z + 3Z * i); step l (7Z + 3Z * i);
  Month_laws.none_odd l 8Z 44Z 3Z 0Z 1_000_000Z (i - 1Z); Month_laws.none_odd l 9Z 44Z 3Z 0Z 1_000_000Z (i - 1Z); Month_laws.none_odd l 10Z 44Z 3Z 0Z 50_000_000_000_000_000Z (i - 1Z);
  odd_def 0Z 1_000_000Z (number_at l (5Z + 3Z * i)); odd_def 0Z 1_000_000Z (number_at l (6Z + 3Z * i)); odd_def 0Z 50_000_000_000_000_000Z (number_at l (7Z + 3Z * i))
let (after_last @ total) (l : {l : t list | is_input l}) : {u : unit | rest_at l 44Z === []} = is_input_def l; step l 43Z; step l 44Z

let (index_is @ total) (v : {v : t | gone v || 0Z <= v}) (d : {d : t | gone d || 0Z <= d}) :
    {u : unit | let m = index v d in index_says v d m && is_missing m === gone m && gone m === no_index v d && has_ratio v d === not (no_index v d) && (gone m || (0Z <= m && m <= 10_000Z))} =
  index_def v d; index_says_def v d (index v d); has_ratio_def v d; no_index_def v d; is_missing_def v; is_missing_def d; is_missing_def (index v d); missing_def ();
  if gone v || gone d || d = 0Z then ()
  else if v < d then begin
    Month_laws.rounds_is (10_000Z * v) d; rounds_def (10_000Z * v) d (index v d); let m = index v d in
    (if m < 0Z then begin let _ : {u : unit | m * d <= -1Z * d} = (let _ : {u : unit | 0Z <= (-1Z - m) * d} = () in ()) in () end
     else if 10_000Z < m then begin let _ : {u : unit | 10_001Z * d <= m * d} = (let _ : {u : unit | 0Z <= (m - 10_001Z) * d} = () in ()) in () end else ())
  end else ()
let (class_is @ total) (decide : decide) (choice : {c : t | decide === decide_of c && within 0Z c 1Z}) (v : {v : t | gone v || 0Z <= v}) (d : {d : t | gone d || 0Z <= d}) :
    {u : unit | class_says choice v d (index v d) (class_of decide v d)} =
  index_is v d; class_of_def decide v d; class_says_def choice v d (index v d) (class_of decide v d); decide_of_def choice; missing_def ()

let (month_told @ total) (l : {l : t list | is_input l}) (i : {i : t | 1Z <= i && i <= 12Z}) :
    {u : unit | match rest_at l (5Z + 3Z * i) with
      | aet :: pet :: w :: _ ->
        let v = water_of (water_named (number_at l 1Z)) aet w in let d = demand_of pet in
        v = supply l i && d = need_of l i && (gone v || 0Z <= v) && (gone d || 0Z <= d) && is_cut v d === (not (no_index v d) && d < v)
      | _ -> false} =
  month_is l i; is_input_def l;
  let aet = number_at l (5Z + 3Z * i) in let pet = number_at l (6Z + 3Z * i) in let w = number_at l (7Z + 3Z * i) in
  let water = water_named (number_at l 1Z) in let v = water_of water aet w in let d = demand_of pet in
  water_named_def (number_at l 1Z); water_of_def water aet w; demand_of_def pet; supply_def l i; need_of_def l i; in_fine_def aet; in_fine_def pet; is_missing_def aet; is_missing_def pet; is_missing_def w; missing_def (); fine_def ();
  index_is v d; is_cut_def v d

let rec (indices_told @ total) (l : {l : t list | is_input l}) (a : t list) (tail : t list)
    (i : {i : t | 1Z <= i && i <= 13Z && rest_at a (2Z * i - 1Z) === month_figures (water_named (number_at l 1Z)) (decide_of (number_at l 2Z)) (rest_at l (5Z + 3Z * i)) tail}) :
    {u : unit | let water = water_named (number_at l 1Z) in let r = rest_at l (5Z + 3Z * i) in
      indices_say l a i && above_one l i = months_cut water r && rest_at a 25Z === tail
      && (4Z < i || (season_known a i = index_count water (5Z - i) r && season_added a i = index_sum water (5Z - i) r)) && (i <> 5Z || (season_known a i = 0Z && season_added a i = 0Z && index_count water 0Z r = 0Z && index_sum water 0Z r = 0Z))
      && 0Z <= season_known a i} =
  let water = water_named (number_at l 1Z) in let decide = decide_of (number_at l 2Z) in let r = rest_at l (5Z + 3Z * i) in
  indices_say_def l a i; above_one_def l i; months_cut_def water r; month_figures_def water decide r tail; season_known_def a i; season_added_def a i; index_count_def water (5Z - i) r; index_sum_def water (5Z - i) r;
  index_count_def water 0Z r; index_sum_def water 0Z r;
  if i = 13Z then after_last l
  else begin
    month_is l i; month_told l i; is_input_def l; step a (2Z * i - 1Z); step a (2Z * i);
    let v = supply l i in let d = need_of l i in
    index_is v d; class_is decide (number_at l 2Z) v d; one_if_def true; one_if_def false;
    indices_told l a tail (i + 1Z)
  end
[@@decreases 13Z - i]

let (year_told @ total) (l : {l : t list | is_input l}) : {u : unit | year_says l (year_index (annual_of (number_at l 3Z)) (number_at l 4Z) (number_at l 5Z) { over = number_at l 6Z; under = number_at l 7Z })} =
  let w = { over = number_at l 6Z; under = number_at l 7Z } in let aet = number_at l 4Z in let pet = number_at l 5Z in let annual = annual_of (number_at l 3Z) in
  is_input_def l; annual_of_def (number_at l 3Z); year_index_def annual aet pet w; year_says_def l (year_index annual aet pet w); is_missing_fraction_def w; is_missing_def pet; missing_def (); fine_def ();
  odd_def 0Z 1_000_000_000Z aet; odd_def 0Z 1_000_000_000Z pet;
  if number_at l 3Z = 0Z then index_is aet pet
  else if gone pet || w.over = missing () * w.under then ()
  else begin let _ : {u : unit | 0Z <= w.under * pet} = () in index_is w.over (w.under * pet * 10_000_000_000Z) end

let (adequacy_told @ total) (l : t list) (water : water) (decide : decide) (annual : annual) (aet : t) (pet : t) (w : fraction)
    (months : {b : t list | let q = Adequacy (water, decide, annual, aet, pet, w, b) in stands l q && refusal q = 0Z}) : {u : unit | adequacy_answer l (0Z :: index_figures water decide annual aet pet w months)} =
  let q = Adequacy (water, decide, annual, aet, pet, w, months) in let f = index_figures water decide annual aet pet w months in let a = 0Z :: f in
  stands_def l q; Refusal_laws.refused_told l q; refusal_def q; amount_up months; is_input_def l; Refusal_laws.months_are l 8Z 12Z; years_right_def aet pet w; is_missing_fraction_def w;
  Refusal_laws.odd_is 0Z 1_000_000_000Z aet; Refusal_laws.odd_is 0Z 1_000_000_000Z pet;
  index_figures_def water decide annual aet pet w months; adequacy_answer_def l a; start a; step a 0Z;
  let tail = [ season_index water months; year_index annual aet pet w; months_cut water months ] in
  indices_told l a tail 1Z; step a 25Z; step a 26Z; step a 27Z; step a 28Z; year_told l;
  season_index_def water months; season_says_def a (season_index water months); missing_def ();
  if index_count water 4Z months = 0Z then () else Month_laws.rounds_is (index_sum water 4Z months) (index_count water 4Z months)
