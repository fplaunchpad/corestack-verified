(* Section 5: the answer of works_spec.ml is right by works_plain.ml. *)
open Bigint
open Cell_spec
open Question_spec
open Ask_spec
open Works_spec
open Plain
open Plain_texts
open Plain_answers
open Ask_plain
open Works_plain
open Place_laws
open Refusal_laws
open Cell_laws
open Ask_laws

(* {1 Classes} *)

let[@def transparent] are_limits (low : t) (high : t) (top : t) : bool = 0Z <= low && low <= high && (top = 0Z || top = 1Z)
let (level_is @ total) (low : t) (high : t) (top : {top : t | are_limits low high top}) (v : {v : t | 0Z <= v}) :
    {u : unit | Rule_spec.class_by_number low high top v === known (level low high top v) && 1Z <= level low high top v && level low high top v <= 3Z} =
  Rule_spec.class_by_number_def low high top v; level_def low high top v; known_def (level low high top v)
let (by_works @ total) (low : t) (high : t) (top : {top : t | are_limits low high top}) (works : {w : figure | w.why <> 0Z || 0Z <= w.v}) :
    {u : unit | let c = works_class low high top works in c.why = works.why && c.v = (if c.why = 0Z then level low high top works.v else gone ()) && Rule_spec.score c = (if c.why = 0Z then points c.v else gone ())} =
  let c = works_class low high top works in works_class_def low high top works; missing_def works.why; Rule_spec.score_def c; points_def c.v;
  if works.why = 0Z then begin Rule_spec.class_of_def 1Z low high top Blank works.v; level_is low high top works.v; known_def (level low high top works.v) end else ()
let (by_name @ total) (l : word list) (p : t) (name : {b : bag | bag_stands l p b}) (low : t) (high : t) (top : {top : t | are_limits low high top}) (index : {c : figure | if c.why = 0Z then 0Z <= c.v else c.v = m ()}) :
    {u : unit | let c = irrigation low high top name index in let n = named_class l p in
      c.why = (if n = 0Z then index.why else if n = -1Z then 6Z else 0Z) && c.v = (if c.why = 0Z then (if n = 0Z then level low high top index.v else n) else gone ())} =
  let r = Rule_spec.class_of 2Z low high top name index.v in irrigation_def low high top name index; Rule_spec.class_of_def 2Z low high top name index.v; Stamp_laws.class_is l p name; missing_def 4Z; missing_def index.why; missing_def r.why;
  if index.why = 0Z then begin level_is low high top index.v; known_def (level low high top index.v) end else Rule_spec.class_by_number_def low high top index.v

let rec (sum_up @ total) (absent : t) (high : t) (cs : {c : figure list | cells_right 0Z high c}) : {u : unit | 0Z <= sum (all_filled absent cs)} =
  cells_right_def 0Z high cs; all_filled_def absent cs; sum_def (all_filled absent cs); match cs with [] -> () | c :: r -> cell_right_def 0Z high c; from_to_def 0Z c.v high; filled_def absent c; known_def 0Z; sum_up absent high r

(* {1 A village} *)

let[@def transparent] taken (l : word list) : bool =
  0Z <= number_at l 10Z && are_limits (number_at l 4Z) (number_at l 5Z) (number_at l 6Z) && are_limits (number_at l 7Z) (number_at l 8Z) (number_at l 9Z)
let (args_are @ total) (l : word list) : {u : unit | arg l 2Z = number_at l 2Z && arg l 3Z = number_at l 3Z && arg l 4Z = number_at l 4Z && arg l 5Z = number_at l 5Z && arg l 6Z = number_at l 6Z && arg l 7Z = number_at l 7Z
    && arg l 8Z = number_at l 8Z && arg l 9Z = number_at l 9Z && arg l 10Z = number_at l 10Z && is_odd_arg l 10Z === odd_at l 10Z} =
  arg_is l 2Z; arg_is l 3Z; arg_is l 4Z; arg_is l 5Z; arg_is l 6Z; arg_is l 7Z; arg_is l 8Z; arg_is l 9Z; arg_is l 10Z

let (village_told @ total) (l : {l : word list | taken l}) (p : t) (x : {x : line | line_stands l p (wide_line l) 1Z x && cells_right 0Z 1_000_000Z (cells_of x.nums)}) (a : t list) (o : t)
    (rest : {r : t list | is_tail a o (village l x r)}) : {u : unit | village_says l p a o && is_tail a (o + 11Z) rest} =
  let g = wide_line l in let f = number_at l 10Z in wide_line_def l; line_stands_def l p g 1Z x; args_are l; let cs = cells_of x.nums in cells_are l p x.nums (2Z + f); village_def l x rest; village_says_def l p a o;
  cell_first l p cs; cells_right_def 0Z 1_000_000Z cs;
  match cs with
  | [] -> ()
  | index :: more ->
    cell_first l (p + 2Z) more; cells_right_def 0Z 1_000_000Z more; cell_right_def 0Z 1_000_000Z index; from_to_def 0Z index.v 1_000_000Z;
    (match more with
     | [] -> ()
     | organic :: ws ->
       cell_right_def 0Z 1_000_000Z organic; from_to_def 0Z organic.v 1_000_000Z; let absent = number_at l 3Z in let gaps = number_at l 2Z in let fs = all_filled absent ws in let works = total gaps fs in
       sums_are l (p + 4Z) ws absent; total_is gaps fs; sum_up absent 1_000_000Z ws; let low = number_at l 7Z in let high = number_at l 8Z in let top = number_at l 9Z in let c = works_class low high top works in by_works low high top works;
       works_known_def l p; works_sum_def l p; why_works_def l p; level_of_works_def l p; name_of_def l p; why_water_def l p; water_class_def l p;
       let i = irrigation (number_at l 4Z) (number_at l 5Z) (number_at l 6Z) x.one index in by_name l (p + g) x.one (number_at l 4Z) (number_at l 5Z) (number_at l 6Z) index;
       let r4 = knowns fs :: rest in let r3 = put works r4 in let r2 = Rule_spec.put_class c r3 in let r1 = Rule_spec.put_class i r2 in
       let s = village_score organic c in let n = organic.v + 10_000Z * Rule_spec.score c in village_score_def organic c; first_missing_def [ organic; c ]; first_missing_def [ c ]; first_missing_def [];
       over_is (first_missing [ organic; c ]) (nearest n 2Z); nearest_is n 2Z;
       quotient_told a o s r1 (or_else (number_at l (p + 3Z)) (why_works l p)) (number_at l (p + 2Z) + 10_000Z * points (level_of_works l p)) 2Z;
       Line_laws.class_told i (why_water l p) (water_class l p) a (o + 2Z) r2; Line_laws.class_told c (why_works l p) (level_of_works l p) a (o + 5Z) r3;
       figure_told a (o + 8Z) works r4 (why_works l p) (works_sum l p); one_told a (o + 10Z) (knowns fs) rest)

let rec (villages_told @ total) (l : {l : word list | taken l}) (p : t) (xs : {xs : line list | lines_stand l p (wide_line l) 1Z xs && villages_right xs}) (a : t list) (o : {o : t | is_tail a o (villages l xs)}) :
    {u : unit | all_villages_say l p (how_many xs) a o} =
  first_line l p (wide_line l) 1Z xs; villages_def l xs; villages_right_def xs; all_villages_say_def l p (how_many xs) a o; is_tail_def a o []; many_up xs;
  match xs with [] -> () | x :: r -> village_told l p x a o (villages l r); villages_told l (behind_line l p (wide_line l) 1Z) r a (o + 11Z)
let rec (ranges_are @ total) (l : word list) (p : t) (xs : {xs : line list | lines_stand l p (wide_line l) 1Z xs && 0Z <= number_at l 10Z}) : {u : unit | some_wrong_village l p (how_many xs) === not (villages_right xs)} =
  let g = wide_line l in wide_line_def l; first_line l p g 1Z xs; some_wrong_village_def l p (how_many xs); villages_right_def xs;
  match xs with [] -> () | x :: r -> let cs = cells_of x.nums in cells_are l p x.nums (2Z + number_at l 10Z); wrong_cells l p cs 0Z 1_000_000Z; ranges_are l (behind_line l p g 1Z) r

(* {1 The question} *)

let (limits_are @ total) (l : word list) (i : t) : {u : unit | limits_right (number_at l i) (number_at l (i + 1Z)) (number_at l (i + 2Z)) === not (bad_limits l i)} =
  let low = number_at l i in let high = number_at l (i + 1Z) in let top = number_at l (i + 2Z) in limits_right_def low high top; bad_limits_def l i; from_to_def 0Z low 1_000_000_000Z; from_to_def 0Z high 1_000_000_000Z; choice_is top
let (works_told @ total) (l : word list) : {u : unit | let a = works_reply l in settled (works_question l) (works_argument l) (works_size l) (works_range l) (works_says l a) a} =
  let f = arg l 10Z in let a = works_reply l in works_reply_def l; works_question_def l; args_are l; wide_line_def l; amount_up l;
  if is_odd_arg l 10Z || f < 0Z then no_question (works_argument l) (works_size l) (works_range l) (works_says l a)
  else begin
    let g = 4Z + 2Z * f in let s = { g; h = 1Z } in let shapes = [ s ] in all_shapes_def shapes; all_shapes_def []; tables_told l 11Z shapes; tables_fit_def l 11Z shapes; tables_fit_def l (behind_table l 11Z g 1Z) [];
    match tables_behind 11Z shapes l with
    | No_tables -> no_question (works_argument l) (works_size l) (works_range l) (works_says l a)
    | Tables ts ->
      table_first l 11Z shapes ts;
      (match ts with
       | [] -> ()
       | x :: more ->
         table_first l (behind_table l 11Z g 1Z) [] more; lines_there l 11Z g 1Z x;
         (match more with
          | _ :: _ -> ()
          | [] ->
            match x with
            | Absent -> no_question (works_argument l) (works_size l) (works_range l) (works_says l a)
            | Lines xs ->
              lines_in_def x; texts_are l 13Z g 1Z xs;
              if not (are_texts xs) then no_question (works_argument l) (works_size l) (works_range l) (works_says l a)
              else begin
                let argument = works_arguments l in let size_ = works_sizes l xs in let range = works_ranges xs in
                works_arguments_def l; works_argument_def l; odd_args_are l 2Z 10Z; choice_is (number_at l 2Z); choice_is (number_at l 3Z); limits_are l 4Z; limits_are l 7Z;
                works_sizes_def l xs; works_size_def l; from_to_def 1Z (how_many xs) 100_000Z; from_to_def 1Z f 1_000Z; long_is l 13Z g 1Z xs 1_000Z;
                works_ranges_def xs; works_range_def l; odd_lines l 13Z g 1Z xs; ranges_are l 13Z xs;
                works_says_def l a; let body = villages l xs in let why = reason argument size_ range in reason_def argument size_ range;
                (if why = 0Z then begin
                  behind_zero body; limits_right_def (number_at l 4Z) (number_at l 5Z) (number_at l 6Z); limits_right_def (number_at l 7Z) (number_at l 8Z) (number_at l 9Z); is_choice_def (number_at l 6Z); is_choice_def (number_at l 9Z);
                  from_to_def 0Z (number_at l 4Z) 1_000_000_000Z; from_to_def 0Z (number_at l 7Z) 1_000_000_000Z; villages_told l 13Z xs a 1Z end else ());
                settled_so argument size_ range body (works_says l a)
              end))
  end
