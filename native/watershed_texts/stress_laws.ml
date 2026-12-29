(* Section 17, entry 311: the answer of stress_spec.ml is right by stress_plain.ml. *)
open Bigint
open Word_spec
open Cell_spec
open Rows_spec
open Grid_spec
open Marked_spec
open Stress_spec
open Plain
open Rows_plain
open Names_plain
open Grid_plain
open Marked_plain
open Stress_plain
open Place_laws
open Rows_laws
open Names_laws
open Grid_laws
open Marked_laws

let[@def] stress_line (l : word list) : bool @ ghost = ghost_ (1Z <= number_at l 3Z && 1Z <= number_at l 4Z && number_at l 4Z <= 2Z)
let[@def transparent] stress_here (l : word list) (aquifer : cell) (class_ : cell) (changes : pair list) : stress =
  stress_of (number_at l 4Z) (number_at l 5Z) (number_at l 6Z) (number_at l 7Z) (number_at l 8Z) aquifer class_ changes
let (codes_up @ total) (l : word list) (p : t) : {u : unit | code_at l 1Z p <= 4Z} = code_at_def l 1Z p; class_code_def l (p + 2Z) (name_end l p)
let (stress_is @ total) (l : {l : word list | stress_line l}) (q : t) (p : {p : t | 0Z <= p}) (aquifer : {c : cell | c === over (code_reason l 0Z q) (code_at l 0Z q)}) (class_ : {c : cell | c === over (class_reason l q) (class_at l q)})
    (c : {c : cell list | in_column l (p + 2Z) 2Z (number_at l 3Z) c}) :
    {u : unit | let x = stress_here l aquifer class_ (single c) in x.stressed === over (stress_reason l q p) (flag (is_stressed l q p)) && x.extracted === over (extraction_reason l q) (extraction_code l q) && x.class_ === class_
      && x.change.lack = stress_open l p && (x.change.lack <> 0Z || (x.change.top = stress_trend l p && x.change.under = 1Z))} =
  stress_line_def l; let turn = number_at l 4Z in let gaps = number_at l 5Z in let crit = number_at l 6Z in let unknown = number_at l 7Z in let unrated = number_at l 8Z in let e = single c in stress_of_def turn gaps crit unknown unrated aquifer class_ e;
  let r = stress_years l p in stress_years_def l p; x_at_def r 1Z; single_is l r 1Z c; turns_is l r turn gaps crit e; stress_trend_def l p; stress_open_def l p; let f = trend_of turn gaps crit e in
  let ra = code_reason l 0Z q in let va = code_at l 0Z q in let rs = class_reason l q in let vs = class_at l q in over_def ra va; missing_def ra; known_def va; over_def rs vs; missing_def rs; known_def vs; num_def aquifer; num_def class_;
  let safe = is_not_safe l q in let sink = is_sinking l p in is_not_safe_def l q; is_sinking_def l p; or_else_def rs (if vs = 4Z && unrated = 1Z then 4Z else 0Z); let code = rated unrated class_ in rated_def unrated class_; missing_def 4Z; num_def code; exactly_def code;
  let g = exactly code in satisfies_def 2Z (g.top * 1Z) (0Z * g.under); satisfies_def 1Z (f.top * 1Z) (-1Z * f.under); judged_is unknown 2Z 0Z 1Z g safe; judged_is unknown 1Z (-1Z) 1Z f sink;
  both_is unknown safe sink (judged unknown 2Z 0Z 1Z g) (judged unknown 1Z (-1Z) 1Z f); stress_reason_def l q p; is_stressed_def l q p;
  codes_up l (name_end l q); class_at_def l q; Water_spec.extraction_def aquifer class_; known_def 0Z; figure_def [ class_ ] (num class_ <> 4Z) (num class_ + 1Z); first_missing_def [ class_ ]; first_missing_def [];
  is_hard_def l q; extraction_reason_def l q; extraction_code_def l q; let last = no_answer_if (vs = 4Z) in no_answer_if_def (vs = 4Z); or_else_def rs last; or_else_def ra (or_else rs last);
  let t_ = extraction_reason l q in let v = extraction_code l q in over_def t_ v; missing_def t_; known_def v; let inner = if rs <> 0Z then rs else if num class_ <> 4Z then 0Z else 5Z in over_def inner (num class_ + 1Z); missing_def inner; known_def (num class_ + 1Z)

let[@def] stress_fits (y : t) (n : t) (c : cell list) : bool @ ghost = ghost_ (
  let s = 1Z + y in let high = 100_000_000_000_000Z in count c = s * n && column_fits 0Z high 0Z 1Z 1Z s n c && column_fits (-100_000_000_000_000Z) high 1Z 1Z y s n c)
let[@def transparent] stresses_here (l : word list) (names : Names_spec.name list) (c : cell list) : stress list =
  stresses (number_at l 4Z) (number_at l 5Z) (number_at l 6Z) (number_at l 7Z) (number_at l 8Z) (number_at l 3Z) names c
let rec (stresses_are @ total) (l : {l : word list | stress_line l}) (q : t) (p : {p : t | 0Z <= p}) (n : {n : t | 0Z <= n}) (names : {x : Names_spec.name list | names_here l q x && how_many_names x = 2Z * n && not (some_bad_name l q (2Z * n))})
    (c : {c : cell list | reads l p c && stress_fits (number_at l 3Z) n c}) (areas : {a : cell list | in_column l p (stress_size l) n a && are_cells 0Z 100_000_000_000_000Z a}) :
    {u : unit | let x = stresses_here l names c in is_written (put_stresses x) (stress_items l q p n) && are_parts (beside (stress_states x) areas) (stress_parts l q p n)} =
  stress_line_def l; let y = number_at l 3Z in let x = stresses_here l names c in stresses_def (number_at l 4Z) (number_at l 5Z) (number_at l 6Z) (number_at l 7Z) (number_at l 8Z) y names c; put_stresses_def x; stress_items_def l q p n; stress_states_def x;
  stress_parts_def l q p n; is_written_def [] []; let states = stress_states x in beside_def states areas; are_parts_def (beside states areas) (stress_parts l q p n); stress_size_def l; watershed_size_def l 1Z 1Z; in_column_def l p (stress_size l) n areas;
  are_cells_def 0Z 100_000_000_000_000Z areas; let s = 1Z + y in let high = 100_000_000_000_000Z in stress_fits_def y n c; column_fits_def 0Z high 0Z 1Z 1Z s n c; column_fits_def (-100_000_000_000_000Z) high 1Z 1Z y s n c;
  names_here_def l q names; how_many_names_def names; some_bad_name_def l q (2Z * n);
  match names with
  | [] -> ()
  | aquifer :: others ->
    let q1 = name_end l q in names_here_def l q1 others; how_many_names_def others; some_bad_name_def l q1 (2Z * n - 1Z);
    (match others with
     | [] -> ()
     | class_ :: names' ->
       (match areas with [] -> names_wrong l (name_end l q1) names' | area :: areas -> begin
         names_wrong l (name_end l q1) names';
         one_less s n; not_less s (n - 1Z); let changes = pick 1Z 1Z y c in pick_is l p 1Z 1Z y c (-100_000_000_000_000Z) high; code_is l 0Z q aquifer; code_is l 1Z q1 class_; class_reason_def l q; class_at_def l q;
         let ca = Names_spec.code_of 0Z aquifer in let cs = Names_spec.code_of 1Z class_ in stress_is l q p ca cs changes; behind_reads l p s c; next_names_def l q;
         let later = cells_behind s c in let p' = p + 2Z * s in let q' = next_names l q in stress_fits_def y (n - 1Z) later; stresses_are l q' p' (n - 1Z) names' later areas;
         let h = stress_here l ca cs (single changes) in let r = stress_reason l q p in let b = is_stressed l q p in let more = stresses_here l names' later in
         let e = { x = h.stressed; y = area } in let part = { lack_ = or_else r (why l p); marked = b; area = number_at l p } in is_part_def e part; gap_of_def e; num_is l p area; over_def r (flag b); missing_def r; known_def (flag b); num_def h.stressed;
         or_else_def r (why l p); is_cell_def 0Z high area; num_def area;
         let r0 = put_stresses more in let i0 = stress_items l q' p' (n - 1Z) in let r1 = put (rounded 1Z h.change) r0 in let i1 = Figure (stress_open l p, 1Z * stress_trend l p, 1Z) :: i0 in rounded_put 1Z h.change (stress_open l p) (stress_trend l p) 1Z r0 i0;
         let r2 = put h.class_ r1 in let i2 = Figure (class_reason l q, class_at l q, 1Z) :: i1 in whole_put (class_reason l q) (class_at l q) h.class_ r1 i1;
         let r3 = put h.extracted r2 in let i3 = Figure (extraction_reason l q, extraction_code l q, 1Z) :: i2 in whole_put (extraction_reason l q) (extraction_code l q) h.extracted r2 i2;
         whole_put r (flag b) h.stressed r3 i3 end))
[@@decreases n]

let (stress_told @ total) (l : word list) : {u : unit | let a = stress_reply l in settled (stress_question l) (stress_argument l) (stress_wrong_size l) (stress_range l) (stress_says l a) a} =
  let a = stress_reply l in settled_def (stress_question l) (stress_argument l) (stress_wrong_size l) (stress_range l) (stress_says l a) a;
  stress_reply_def l; stress_question_def l; stress_argument_def l; stress_wrong_size_def l; yearly_size_def l; stress_range_def l; stress_says_def l a; answer_is a; watershed_size_def l 1Z 1Z; stress_size_def l; first_area_def l;
  amount_up l; rest_at_def l 0Z; step l 0Z; step l 1Z; step l 2Z; step l 3Z; step l 4Z; step l 5Z; step l 6Z; step l 7Z; step l 8Z;
  match l with
  | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: behind ->
    word_is l 2Z; word_is l 3Z; let w = number_at l 2Z in let y = number_at l 3Z in
    argument_is l 4Z 1Z 2Z; argument_is l 5Z 0Z 1Z; argument_is l 6Z 0Z 1_000_000_000Z; argument_is l 7Z 0Z 1Z; argument_is l 8Z 0Z 1Z;
    if is_number l 2Z && is_number l 3Z && 0Z <= w then begin
      names_are l 9Z (2Z * w);
      match Names_spec.names_of (2Z * w) behind with
      | Names_spec.No_names -> ()
      | Names_spec.Names (names, rest) ->
        let p = first_area l in amount_rest l p; amount_up rest; is_grid_def 1Z 1Z w y rest; has_years_def w y; outside_def 1Z w 100_000Z; outside_def 1Z y 100Z; names_wrong l 9Z names;
        if stress_question l && not (stress_argument l) && not (stress_wrong_size l) then begin
          let s = 1Z + y in not_less s w; one_less s w; let cells = cells_of rest in let high = 100_000_000_000_000Z in reads_all l p (s * w);
          is_area_def 0Z 1Z 1Z s w cells; is_amount_def 1Z 1Z y s w cells; bad_areas_def l p 2Z 1Z (2Z * s); bad_amounts_def l (p + 2Z) 2Z y (2Z * s);
          column_is l p 0Z 1Z 1Z s w cells 0Z high; column_is l p 1Z 1Z y s w cells (-100_000_000_000_000Z) high;
          if stress_range l then () else begin
            stress_line_def l; stress_fits_def y w cells; let areas = pick 0Z s w cells in whole_column l p 0Z s w cells 0Z high; stresses_are l 9Z p w names cells areas; let x = stresses_here l names cells in all_stress_items_def l;
            marked_put (number_at l 5Z) (stress_states x) areas (stress_parts l 9Z p w) (put_stresses x) (stress_items l 9Z p w); size_def a; size_up (tail a 1Z); written_shows a 1Z (all_stress_items l) end end
        else () end
    else ()
  | _ -> ()
let (stress_one @ total) (l : word list) (a : {a : t option list | gives a 0Z 0Z && stress_says l a}) (b : {b : t option list | gives b 0Z 0Z && stress_says l b}) : {u : unit | a === b} =
  stress_says_def l a; stress_says_def l b; same_before_def a b 0Z; one_more a b 0Z 0Z; one_shown a b 1Z (all_stress_items l)
