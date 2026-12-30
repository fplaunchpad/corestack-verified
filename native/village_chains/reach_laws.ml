(* Section 6: the answer of reach_spec.ml is right by reach_plain.ml. *)
open Bigint
open Cell_spec
open Question_spec
open Ask_spec
open Reach_spec
open Plain
open Plain_answers
open Ask_plain
open Reach_plain
open Place_laws
open Refusal_laws
open Cell_laws
open Ask_laws

(* {1 The farthest and the nearest}  The cells [f] stand from place [i] on. *)

let[@def transparent] end_of (i : t) (f : figure list) : t = i + 2Z * count f
let rec (none_known @ total) (far : bool) (l : word list) (i : t) (f : {f : figure list | cells_stand l i f && knowns f = 0Z}) (d : t) : {u : unit | not (some_past far l i (end_of i f) d)} =
  cell_first l i f; some_past_def far l i (end_of i f) d; knowns_def f; match f with [] -> () | c :: r -> one_if_def (c.why = 0Z); count_up r; none_known far l (i + 2Z) r d
(* What is not past [d] is not past what is further away, or nearer. *)
let rec (past_more @ total) (far : bool) (l : word list) (i : t) (f : {f : figure list | cells_stand l i f}) (d : {d : t | not (some_past far l i (end_of i f) d)}) (e : {e : t | if far then d <= e else e <= d}) : {u : unit | not (some_past far l i (end_of i f) e)} =
  cell_first l i f; some_past_def far l i (end_of i f) d; some_past_def far l i (end_of i f) e; match f with [] -> () | _ :: r -> past_more far l (i + 2Z) r d e
let[@def transparent] is_end (far : bool) (l : word list) (i : t) (f : figure list) (d : t) : bool = if knowns f = 0Z then d = gone () else some_at l i (end_of i f) d && not (some_past far l i (end_of i f) d) && 0Z <= d
let rec (largest_is @ total) (high : t) (l : word list) (i : t) (f : {f : figure list | cells_stand l i f && cells_right 0Z high f}) : {u : unit | is_end true l i f (Rule_spec.largest f)} =
  let d = Rule_spec.largest f in cell_first l i f; cells_right_def 0Z high f; Rule_spec.largest_def f; knowns_def f; some_at_def l i (end_of i f) d; some_past_def true l i (end_of i f) d;
  match f with
  | [] -> ()
  | c :: r ->
    one_if_def (c.why = 0Z); count_up r; cell_right_def 0Z high c; from_to_def 0Z c.v high; largest_is high l (i + 2Z) r; let e = Rule_spec.largest r in
    if c.why = 0Z && not (c.v < e) then (if knowns r = 0Z then none_known true l (i + 2Z) r c.v else past_more true l (i + 2Z) r e c.v) else ()
let rec (smallest_is @ total) (high : t) (l : word list) (i : t) (f : {f : figure list | cells_stand l i f && cells_right 0Z high f}) : {u : unit | is_end false l i f (smallest f)} =
  let d = smallest f in cell_first l i f; cells_right_def 0Z high f; smallest_def f; knowns_def f; some_at_def l i (end_of i f) d; some_past_def false l i (end_of i f) d;
  match f with
  | [] -> ()
  | c :: r ->
    one_if_def (c.why = 0Z); count_up r; cell_right_def 0Z high c; from_to_def 0Z c.v high; smallest_is high l (i + 2Z) r; let e = smallest r in
    if c.why = 0Z && (e = m () || not (e < c.v)) then (if knowns r = 0Z then none_known false l (i + 2Z) r c.v else past_more false l (i + 2Z) r e c.v) else ()

(* {1 The groups} *)

let[@def] rec in_a_row (k : t) (l : t list) : bool = match l with [] -> true | j :: rest -> j = k && in_a_row (k + 1Z) rest
let[@def] fits_group (n : t) (g : group) : bool = (if g.far then is_far n else not (is_far n)) && in_a_row (first_class n) g.classes && length g.classes = Reach_plain.classes n && 1Z <= first_class n && 1Z <= Reach_plain.classes n && first_class n + Reach_plain.classes n <= 24Z
let[@def] rec are_groups (n : t) (l : group list) : bool = match l with [] -> n = 11Z | g :: rest -> n <= 10Z && fits_group n g && are_groups (n + 1Z) rest
let rec (row_of @ total) (k : t) (a : t) (b : t) (c : t) (d : t) (n : {n : t | n = 1Z || n = 2Z || n = 3Z || n = 4Z}) :
    {u : unit | let l = (if n = 1Z then [ a ] else if n = 2Z then [ a; b ] else if n = 3Z then [ a; b; c ] else [ a; b; c; d ]) in length l = n && in_a_row k l === (a = k && (n < 2Z || b = k + 1Z) && (n < 3Z || c = k + 2Z) && (n < 4Z || d = k + 3Z))} =
  length_def []; in_a_row_def (k + n) [];
  if n = 1Z then begin length_def [ a ]; in_a_row_def k [ a ] end
  else begin
    row_of (k + 1Z) b c d d (n - 1Z);
    let l = (if n = 2Z then [ a; b ] else if n = 3Z then [ a; b; c ] else [ a; b; c; d ]) in length_def l; in_a_row_def k l end
[@@decreases n]
(* One group more in front of those behind it. *)
let (group_more @ total) (n : {n : t | 1Z <= n && n <= 10Z}) (g : {g : group | (if g.far then is_far n else not (is_far n)) && in_a_row (first_class n) g.classes && length g.classes = Reach_plain.classes n}) (rest : {r : group list | are_groups (n + 1Z) r}) :
    {u : unit | are_groups n (g :: rest) && fits_group n g} = are_groups_def n (g :: rest); fits_group_def n g; first_class_def n; Reach_plain.classes_def n
let (groups_are @ total) (u : unit) : {u : unit | are_groups 1Z (groups ()) && (match groups () with a :: more -> (match more with b :: _ -> fits_group 1Z a && fits_group 2Z b | [] -> false) | [] -> false)} =
  groups_def (); are_groups_def 11Z [];
  first_class_def 10Z; Reach_plain.classes_def 10Z; is_far_def 10Z; row_of 18Z 18Z 0Z 0Z 0Z 1Z; let g10 = { far = false; classes = [ 18Z ] } in group_more 10Z g10 []; let l10 = g10 :: [] in
  first_class_def 9Z; Reach_plain.classes_def 9Z; is_far_def 9Z; row_of 23Z 23Z 0Z 0Z 0Z 1Z; let g9 = { far = false; classes = [ 23Z ] } in group_more 9Z g9 l10; let l9 = g9 :: l10 in
  first_class_def 8Z; Reach_plain.classes_def 8Z; is_far_def 8Z; row_of 22Z 22Z 0Z 0Z 0Z 1Z; let g8 = { far = false; classes = [ 22Z ] } in group_more 8Z g8 l9; let l8 = g8 :: l9 in
  first_class_def 7Z; Reach_plain.classes_def 7Z; is_far_def 7Z; row_of 20Z 20Z 21Z 0Z 0Z 2Z; let g7 = { far = false; classes = [ 20Z; 21Z ] } in group_more 7Z g7 l8; let l7 = g7 :: l8 in
  first_class_def 6Z; Reach_plain.classes_def 6Z; is_far_def 6Z; row_of 16Z 16Z 17Z 18Z 19Z 4Z; let g6 = { far = false; classes = [ 16Z; 17Z; 18Z; 19Z ] } in group_more 6Z g6 l7; let l6 = g6 :: l7 in
  first_class_def 5Z; Reach_plain.classes_def 5Z; is_far_def 5Z; row_of 12Z 12Z 13Z 14Z 15Z 4Z; let g5 = { far = true; classes = [ 12Z; 13Z; 14Z; 15Z ] } in group_more 5Z g5 l6; let l5 = g5 :: l6 in
  first_class_def 4Z; Reach_plain.classes_def 4Z; is_far_def 4Z; row_of 9Z 9Z 10Z 11Z 0Z 3Z; let g4 = { far = false; classes = [ 9Z; 10Z; 11Z ] } in group_more 4Z g4 l5; let l4 = g4 :: l5 in
  first_class_def 3Z; Reach_plain.classes_def 3Z; is_far_def 3Z; row_of 7Z 7Z 8Z 0Z 0Z 2Z; let g3 = { far = true; classes = [ 7Z; 8Z ] } in group_more 3Z g3 l4; let l3 = g3 :: l4 in
  first_class_def 2Z; Reach_plain.classes_def 2Z; is_far_def 2Z; row_of 4Z 4Z 5Z 6Z 0Z 3Z; let g2 = { far = false; classes = [ 4Z; 5Z; 6Z ] } in group_more 2Z g2 l3; let l2 = g2 :: l3 in
  first_class_def 1Z; Reach_plain.classes_def 1Z; is_far_def 1Z; row_of 1Z 1Z 2Z 3Z 0Z 3Z; let g1 = { far = true; classes = [ 1Z; 2Z; 3Z ] } in group_more 1Z g1 l2;
  ()

(* Class [k] stands two places behind the one before it. *)
let rec (class_is @ total) (l : word list) (i : t) (cs : {c : figure list | cells_stand l i c}) (k : {k : t | 1Z <= k && k <= count cs}) (high : {h : t | cells_right 0Z h cs}) :
    {u : unit | let c = class_at cs k in c.v = number_at l (i + 2Z * k - 2Z) && c.why = number_at l (i + 2Z * k - 1Z) && cell_right 0Z high c} =
  cell_first l i cs; class_at_def cs k; cells_right_def 0Z high cs; match cs with [] -> () | _ :: r -> if k <= 1Z then () else class_is l (i + 2Z) r (k - 1Z) high
let rec (chosen_are @ total) (l : word list) (i : t) (cs : {c : figure list | cells_stand l i c}) (high : {h : t | cells_right 0Z h cs}) (k : {k : t | 1Z <= k}) (g : {g : t list | in_a_row k g && k + length g <= count cs + 1Z}) :
    {u : unit | let f = chosen cs g in cells_stand l (i + 2Z * k - 2Z) f && count f = length g && cells_right 0Z high f} =
  let f = chosen cs g in chosen_def cs g; in_a_row_def k g; length_def g; cells_stand_def l (i + 2Z * k - 2Z) f; count_def f; cells_right_def 0Z high f;
  match g with [] -> () | _ :: r -> length_up r; class_is l i cs k high; chosen_are l i cs high (k + 1Z) r

(* {1 A village} *)

(* The 23 cells of the village at place [p]. *)
let[@def] are_distances (l : word list) (p : t) (cs : figure list) : bool = cells_stand l (p + 1Z) cs && count cs = 23Z && cells_right 0Z 20_015_114_000Z cs
let (group_told @ total) (l : word list) (p : t) (cs : {c : figure list | are_distances l p c}) (n : {n : t | 1Z <= n && n <= 10Z}) (g : {g : group | fits_group n g}) :
    {u : unit | let d = distance (number_at l 2Z) (number_at l 3Z) cs g in let i = from_class p n in let stop = to_class p n in
      d.why = why_group l p n && (if d.why = 0Z then some_at l i stop d.v && not (some_past (is_far n) l i stop d.v) else d.v = gone ()) && knowns (chosen cs g.classes) = known_of l p n} =
  let far = number_at l 2Z in let near = number_at l 3Z in let high = 20_015_114_000Z in are_distances_def l p cs; fits_group_def n g; let k = first_class n in chosen_are l (p + 1Z) cs high k g.classes; let f = chosen cs g.classes in
  distance_def far near cs g; from_class_def p n; to_class_def p n; let i = from_class p n in sums_are l i f 0Z; as_they_are f; known_of_def l p n; why_group_def l p n;
  let gaps = if g.far then far else near in gaps_are gaps f; count_up f; let v = if g.far then Rule_spec.largest f else smallest f in over_is (gap_reason gaps f) v; if g.far then largest_is high l i f else smallest_is high l i f
let rec (groups_told @ total) (l : word list) (p : t) (cs : {c : figure list | are_distances l p c}) (n : {n : t | 1Z <= n}) (gs : {g : group list | are_groups n g}) (a : t list) (o : t)
    (rest : {r : t list | is_tail a o (distances (number_at l 2Z) (number_at l 3Z) cs gs r)}) :
    {u : unit | groups_say l p n a o && is_tail a (o + 22Z - 2Z * n) rest && (match gs with [] -> true | g :: _ -> out a o = (distance (number_at l 2Z) (number_at l 3Z) cs g).v)} =
  let far = number_at l 2Z in let near = number_at l 3Z in distances_def far near cs gs rest; are_groups_def n gs; groups_say_def l p n a o;
  match gs with
  | [] -> ()
  | g :: r ->
    let d = distance far near cs g in group_told l p cs n g; let more = distances far near cs r rest in put_def d more; one_told a o d.v (d.why :: more); one_told a (o + 1Z) d.why more; group_says_def l p n a o;
    groups_told l p cs (n + 1Z) r a (o + 2Z) rest
let rec (numbers_told @ total) (l : word list) (p : t) (cs : {c : figure list | are_distances l p c}) (n : {n : t | 1Z <= n}) (gs : {g : group list | are_groups n g}) (a : t list) (o : t)
    (rest : {r : t list | is_tail a o (known_classes cs gs r)}) : {u : unit | numbers_known l p n a o && is_tail a (o + 11Z - n) rest} =
  known_classes_def cs gs rest; are_groups_def n gs; numbers_known_def l p n a o;
  match gs with [] -> () | g :: r -> group_told l p cs n g; one_told a o (knowns (chosen cs g.classes)) (known_classes cs r rest); numbers_told l p cs (n + 1Z) r a (o + 1Z) rest

let (args_are @ total) (l : word list) : {u : unit | arg l 2Z = number_at l 2Z && arg l 3Z = number_at l 3Z && arg l 4Z = number_at l 4Z && arg l 5Z = number_at l 5Z} = arg_is l 2Z; arg_is l 3Z; arg_is l 4Z; arg_is l 5Z
let (service_told @ total) (l : word list) (p : t) (x : {x : line | are_distances l p (cells_of (Rule_spec.entries x))}) (a : t list) (o : t) (rest : {r : t list | is_tail a o (services l x r)}) :
    {u : unit | service_says l p a o && is_tail a (o + 33Z) rest} =
  let cs = cells_of (Rule_spec.entries x) in let far = number_at l 2Z in let near = number_at l 3Z in let le = number_at l 4Z in let lh = number_at l 5Z in args_are l; services_def l x rest; service_says_def l p a o; groups_are ();
  let gs = groups () in let r1 = known_classes cs gs rest in let c = schools le lh far near cs in let r2 = Rule_spec.put_class c r1 in groups_told l p cs 1Z gs a o r2; schools_def le lh far near cs;
  distances_def far near cs gs r2; are_groups_def 1Z gs;
  (match gs with
   | g :: more ->
     (match more with
      | k :: _ ->
        let e = distance far near cs g in let h = distance far near cs k in group_told l p cs 1Z g; group_told l p cs 2Z k; put_def e (distances far near cs more r2); one_told a o e.v (e.why :: distances far near cs more r2);
        one_told a (o + 1Z) e.why (distances far near cs more r2); groups_told l p cs 2Z more a (o + 2Z) r2;
        Rule_spec.schools_def le lh e h; first_missing_def [ e; h ]; first_missing_def [ h ]; first_missing_def []; let why = first_missing [ e; h ] in
        let v = if e.v > le && h.v > lh then 3Z else if e.v < le && h.v < lh then 1Z else 2Z in over_is why v; near_or_far_def (out a o - le) (out a (o + 2Z) - lh);
        Line_laws.class_told c why v a (o + 20Z) r1
      | [] -> ())
   | [] -> ());
  numbers_told l p cs 1Z gs a (o + 23Z) rest

(* {1 All villages} *)

(* What stands for one village: a bag, with an even number of numbers when the line is a question. *)
let (bag_first @ total) (l : word list) (p : t) (x : {x : line | line_stands l p 0Z 1Z x}) :
    {u : unit | bag_stands l p x.one && behind_line l p 0Z 1Z = behind_bag l p && (match x.one with Blank -> number_at l p = gone () | Full b -> number_at l p <> gone () && number_at l p = length b && Rule_spec.entries x === b && nums_at l (p + 1Z) b && behind_bag l p = p + 1Z + length b)} =
  line_stands_def l p 0Z 1Z x; bag_stands_def l p x.one; Rule_spec.entries_def x
let rec (paired_are @ total) (l : word list) (p : t) (xs : {xs : line list | lines_stand l p 0Z 1Z xs}) : {u : unit | some_unpaired l p (how_many xs) === not (all_paired xs)} =
  first_line l p 0Z 1Z xs; some_unpaired_def l p (how_many xs); all_paired_def xs; match xs with [] -> () | x :: r -> bag_first l p x; paired_are l (behind_line l p 0Z 1Z) r
let rec (complete_are @ total) (l : word list) (p : t) (xs : {xs : line list | lines_stand l p 0Z 1Z xs && all_paired xs}) : {u : unit | some_other_length l p (how_many xs) === not (all_complete xs)} =
  first_line l p 0Z 1Z xs; some_other_length_def l p (how_many xs); all_complete_def xs; all_paired_def xs; match xs with [] -> () | x :: r -> bag_first l p x; complete_are l (behind_line l p 0Z 1Z) r
let rec (ranges_are @ total) (l : word list) (p : t) (xs : {xs : line list | lines_stand l p 0Z 1Z xs && all_paired xs}) : {u : unit | some_wrong_distance l p (how_many xs) === not (distances_right xs)} =
  first_line l p 0Z 1Z xs; some_wrong_distance_def l p (how_many xs); distances_right_def xs; all_paired_def xs;
  match xs with
  | [] -> ()
  | x :: r ->
    bag_first l p x; (match x.one with Blank -> () | Full b -> cells_are l (p + 1Z) b (length b / 2Z); wrong_cells l (p + 1Z) (cells_of b) 0Z 20_015_114_000Z); ranges_are l (behind_line l p 0Z 1Z) r
let rec (services_told @ total) (l : word list) (p : t) (xs : {xs : line list | lines_stand l p 0Z 1Z xs && all_paired xs && all_complete xs && distances_right xs}) (a : t list) (o : {o : t | is_tail a o (all_services l xs)}) :
    {u : unit | services_say l p (how_many xs) a o} =
  first_line l p 0Z 1Z xs; services_say_def l p (how_many xs) a o; all_services_def l xs; all_paired_def xs; all_complete_def xs; distances_right_def xs; is_tail_def a o [];
  match xs with
  | [] -> ()
  | x :: r ->
    bag_first l p x; let e = Rule_spec.entries x in (match x.one with Blank -> () | Full b -> cells_are l (p + 1Z) b 23Z); are_distances_def l p (cells_of e);
    service_told l p x a o (all_services l r); services_told l (behind_line l p 0Z 1Z) r a (o + 33Z)

let (reach_told @ total) (l : word list) : {u : unit | let a = reach_reply l in settled (reach_question l) (reach_argument l) (reach_size l) (reach_range l) (reach_says l a) a} =
  let a = reach_reply l in reach_reply_def l; reach_question_def l; args_are l;
  let s = { g = 0Z; h = 1Z } in let shapes = [ s ] in all_shapes_def shapes; all_shapes_def []; tables_told l 6Z shapes; tables_fit_def l 6Z shapes; tables_fit_def l (behind_table l 6Z 0Z 1Z) [];
  match tables_behind 6Z shapes l with
  | No_tables -> no_question (reach_argument l) (reach_size l) (reach_range l) (reach_says l a)
  | Tables ts ->
    table_first l 6Z shapes ts;
    (match ts with
     | [] -> ()
     | x :: more ->
       table_first l (behind_table l 6Z 0Z 1Z) [] more; lines_there l 6Z 0Z 1Z x;
       (match more with
        | _ :: _ -> ()
        | [] ->
          match x with
          | Absent -> no_question (reach_argument l) (reach_size l) (reach_range l) (reach_says l a)
          | Lines xs ->
            lines_in_def x; paired_are l 8Z xs;
            if not (all_paired xs) then no_question (reach_argument l) (reach_size l) (reach_range l) (reach_says l a)
            else begin
              let argument = reach_arguments l in let size_ = reach_sizes xs in let range = reach_ranges xs in
              reach_arguments_def l; reach_argument_def l; odd_args_are l 2Z 6Z; choice_is (number_at l 2Z); choice_is (number_at l 3Z); from_to_def 0Z (number_at l 4Z) 20_015_114_000Z; from_to_def 0Z (number_at l 5Z) 20_015_114_000Z;
              reach_sizes_def xs; reach_size_def l; from_to_def 1Z (how_many xs) 100_000Z; complete_are l 8Z xs;
              reach_ranges_def xs; reach_range_def l; odd_lines l 8Z 0Z 1Z xs; ranges_are l 8Z xs;
              reach_says_def l a; let body = all_services l xs in let why = reason argument size_ range in reason_def argument size_ range;
              (if why = 0Z then begin behind_zero body; services_told l 8Z xs a 1Z end else ());
              settled_so argument size_ range body (reach_says l a)
            end))
