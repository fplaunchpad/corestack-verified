(* Section 8: the answer of marked_spec.ml is right by marked_plain.ml. *)
open Bigint
open Cell_spec
open Question_spec
open Ask_spec
open Marked_spec
open Plain
open Plain_answers
open Ask_plain
open Marked_plain
open Place_laws
open Refusal_laws
open Cell_laws
open Ask_laws

(* {1 Data and lists} *)

(* The two layers stand where the question has them, and F is not below 0. *)
let[@def] has_both (l : word list) (lists : layer) (data : layer) : bool @ ghost = ghost_ (
  let e = behind_table l 10Z 1Z 0Z in layer_stands l e 1Z 1Z lists && layer_stands l (behind_table l e 1Z 1Z) (1Z + 2Z * number_at l 9Z) 0Z data && 0Z <= number_at l 9Z)
let (datum_is @ total) (l : word list) (lists : layer) (data : {d : layer | has_both l lists d}) (k : t) (j : {j : t | 0Z <= j && j < number_at l 9Z}) :
    {u : unit | let v = data_of l k in let c = datum data k j in c.why = why_datum v j && (if c.why = 0Z then c.v = seen v (2Z * j + 1Z) else c.v = gone ())} =
  let v = data_of l k in data_of_def l k; has_both_def l lists data; kept_at_def v data; let a = 2Z * j + 1Z in let b = 2Z * j + 2Z in cell_told v data a; cell_told v data b; is_cell_def v a (cell data k a); is_cell_def v b (cell data k b);
  datum_def data k j; why_datum_def v j; why_def v a; why_def v b; let r = cell data k b in let c = cell data k a in missing_def r.why; missing_def 4Z; missing_def 3Z; known_def (if c.why = 4Z then m () else c.v)

(* The list of a watershed and its reason, and where the list stands when it is known. *)
let (list_is @ total) (l : word list) (lists : layer) (data : {d : layer | has_both l lists d}) (w : t) :
    {u : unit | let v = lists_of l w in let r = list_reason lists w in let xs = villages_in lists w in
      r = why_list v && is_listed v === (r = 0Z) && (r = 0Z || xs === []) && (r <> 0Z || bag_stands l (home v + v.g) (Full xs)) && (match bag_cell lists w with Blank -> r <> 0Z | Full b -> r = 0Z && b === xs)} =
  let v = lists_of l w in lists_of_def l w; has_both_def l lists data; kept_at_def v lists; bag_told v lists 0Z; layer_stands_def v.l v.p v.g v.h lists; home_def v; why_list_def v; list_reason_def lists w; villages_in_def lists w; bag_cell_def lists w; is_listed_def v;
  match lists with
  | Absent -> ()
  | Lines xs ->
    let q = home v in let f = bags_found w xs in let r = last_bag v.l (v.p + 2Z) v.g xs v.key in is_home_bag_def v.l q v.g r f;
    (match r with
     | Nowhere -> ()
     | There b ->
       bag_stands_def v.l (q + v.g) b; other_bag v.l (v.p + 2Z) v.g xs v.key (q + v.g) b; has_bag_def b f;
       (match f with
        | [] -> ()
        | c :: rest ->
          all_same_bags_def c f; all_same_bags_def b f; same_self c; has_bag_def c f; (if all_same_bags b f then same_bags b f c else ()); (if all_same_bags c rest then same_bags c f b else ())))
let (lists_are @ total) (l : word list) (lists : layer) (data : {d : layer | has_both l lists d}) (w : t) (x : t) : {u : unit | Plain.lists (lists_of l w) x === is_in x (villages_in lists w)} =
  let v = lists_of l w in lists_of_def l w; has_both_def l lists data; kept_at_def v lists; bag_told v lists x; villages_in_def lists w; is_in_def x []

(* {1 The mark by villages} *)

let (so_is @ total) (op : t) (x : t) (y : t) : {u : unit | holds op x y === is_so op (x - y)} = holds_def op x y; is_so_def op (x - y)
let (test_is @ total) (op : t) (limit : t) (c : figure) : {u : unit | let r = test op limit c in r.why = c.why && r.v = (if c.why <> 0Z then gone () else yes (is_so op (c.v - limit)))} =
  test_def op limit c; so_is op c.v limit; let b = holds op c.v limit in one_if_def b; over_is c.why (one_if b)
let rec (tests_are @ total) (l : {l : word list | number_at l 9Z = 1Z}) (lists : layer) (data : {d : layer | has_both l lists d}) (i : t) (xs : {xs : t list | nums_at l i xs}) :
    {u : unit | let s = tests (number_at l 3Z) (number_at l 4Z) data xs in let stop = i + length xs in some_one s === some_passes l i stop && first_missing s = first_silent l i stop} =
  let op = number_at l 3Z in let limit = number_at l 4Z in let s = tests op limit data xs in let stop = i + length xs in nums_at_def l i xs; length_def xs; tests_def op limit data xs; some_one_def s; first_missing_def s; some_passes_def l i stop; first_silent_def l i stop;
  match xs with
  | [] -> ()
  | v :: r -> length_up r; tests_are l lists data (i + 1Z) r; datum_is l lists data v 0Z; let c = datum data v 0Z in test_is op limit c; passes_def l (seen (data_of l v) 1Z)
let (any_is @ total) (unknown : t) (s : figure list) : {u : unit | let c = any_of unknown s in c.why = (if some_one s || unknown = 1Z then 0Z else first_missing s) && c.v = (if c.why = 0Z then yes (some_one s) else gone ())} =
  any_of_def unknown s; known_def 1Z; over_is (if unknown = 1Z then 0Z else first_missing s) 0Z

(* {1 The mark by works} *)

let rec (works_are @ total) (l : word list) (lists : layer) (data : {d : layer | has_both l lists d}) (w : t) (j : {j : t | 0Z <= j && j <= number_at l 9Z}) :
    {u : unit | let n = number_at l 9Z in let f = all_filled (number_at l 7Z) (data_from data w j n) in
      count f = n - j && knowns f = works_there l w j n && sum f = works_of l w j n && first_missing f = first_lacking l w j n} =
  let n = number_at l 9Z in let absent = number_at l 7Z in let s = data_from data w j n in let f = all_filled absent s in data_from_def data w j n; all_filled_def absent s; count_def f; knowns_def f; sum_def f; first_missing_def f;
  works_there_def l w j n; works_of_def l w j n; first_lacking_def l w j n;
  if j < n then begin let c = datum data w j in datum_is l lists data w j; filled_def absent c; known_def 0Z; lacks_def l w j; one_if_def ((filled absent c).why = 0Z); works_are l lists data w (j + 1Z) end else ()
[@@decreases number_at l 9Z - j]

(* {1 The marks} *)

(* What the arguments have to be, and [q] holds them. *)
let[@def] are_terms (l : word list) (q : terms) : bool =
  q.by = number_at l 2Z && q.op = number_at l 3Z && q.limit = number_at l 4Z && q.gaps = number_at l 5Z && q.unknown = number_at l 6Z && q.absent = number_at l 7Z && q.last = number_at l 8Z && q.f = number_at l 9Z
  && (q.by <> 0Z || q.f = 1Z)
let (mark_is @ total) (l : word list) (q : {q : terms | are_terms l q}) (lists : layer) (data : {d : layer | has_both l lists d}) (w : t) :
    {u : unit | let c = watershed_mark q lists data w in c.why = why_marked l w && c.v = (if c.why = 0Z then yes (is_marked l w) else gone ())} =
  are_terms_def l q; watershed_mark_def q lists data w; why_marked_def l w; is_marked_def l w; has_both_def l lists data;
  if q.by = 0Z then begin
    let v = lists_of l w in let r = list_reason lists w in let xs = villages_in lists w in list_is l lists data w; why_by_villages_def l w; list_passes_def l w; missing_def r;
    if r = 0Z then begin
      let p = home v + v.g in lists_of_def l w; bag_stands_def l p (Full xs); let s = tests q.op q.limit data xs in tests_are l lists data (p + 1Z) xs; any_is q.unknown s end else () end
  else begin
    let n = q.f in let fs = all_filled q.absent (data_from data w 0Z n) in works_are l lists data w 0Z; let t = total q.gaps fs in total_is q.gaps fs; test_is q.op q.limit t; why_by_works_def l w; passes_def l (works_of l w 0Z n) end
let rec (marks_are @ total) (l : word list) (q : {q : terms | are_terms l q}) (lists : layer) (data : {d : layer | has_both l lists d}) (w : t) (a : t list) (o : t) (rest : {r : t list | is_tail a o (put_all (marks q lists data w) r)}) :
    {u : unit | marks_given l w a o && is_tail a (if w <= q.last then o + 2Z * (q.last - w + 1Z) else o) rest} =
  let ms = marks q lists data w in marks_def q lists data w; put_all_def ms rest; marks_given_def l w a o; are_terms_def l q;
  if w <= q.last then begin
    let c = watershed_mark q lists data w in mark_is l q lists data w; let more = put_all (marks q lists data (w + 1Z)) rest in figure_told a o c more (why_marked l w) (yes (is_marked l w)); marks_are l q lists data (w + 1Z) a (o + 2Z) rest end
  else ()
[@@decreases if w <= q.last then q.last - w + 1Z else 0Z]

(* {1 The villages} *)

let rec (spoken_is @ total) (l : word list) (q : {q : terms | are_terms l q}) (lists : layer) (data : {d : layer | has_both l lists d}) (x : t) (w : t) :
    {u : unit | let c = marks_on lists (marks q lists data w) w x in let k = spoken l x 3Z w in count c = spoken l x 1Z w && knowns c = spoken l x 2Z w && first_missing c = first_open l x w && 0Z <= k && k <= knowns c
      && Rule_spec.largest c = (if knowns c = 0Z then gone () else if 1Z <= k then 1Z else 0Z)} =
  let ms = marks q lists data w in let c = marks_on lists ms w x in are_terms_def l q; marks_def q lists data w; marks_on_def lists ms w x; spoken_def l x 1Z w; spoken_def l x 2Z w; spoken_def l x 3Z w; first_open_def l x w;
  count_def c; knowns_def c; first_missing_def c; Rule_spec.largest_def c; count_up c;
  if w <= q.last then begin
    spoken_is l q lists data x (w + 1Z); mark_is l q lists data w; lists_are l lists data w x; speaks_def l x 1Z w; speaks_def l x 2Z w; speaks_def l x 3Z w;
    count_up (marks_on lists (marks q lists data (w + 1Z)) (w + 1Z) x); one_if_def ((watershed_mark q lists data w).why = 0Z) end
  else ()
[@@decreases if w <= q.last then q.last - w + 1Z else 0Z]
let[@def transparent] mark_at (q : terms) (lists : layer) (data : layer) (x : t) : Rule_spec.mark = Rule_spec.mark q.gaps (marks_on lists (marks q lists data 1Z) 1Z x)
let (one_village @ total) (l : word list) (q : {q : terms | are_terms l q}) (lists : layer) (data : {d : layer | has_both l lists d}) (x : t) :
    {u : unit | let r = mark_at q lists data x in r.Rule_spec.of_.v = village_mark l x && r.Rule_spec.of_.why = why_village l x && r.Rule_spec.k = spoken l x 2Z 1Z && r.Rule_spec.n = spoken l x 1Z 1Z} =
  are_terms_def l q; let c = marks_on lists (marks q lists data 1Z) 1Z x in spoken_is l q lists data x 1Z; Rule_spec.mark_def q.gaps c; gaps_are q.gaps c; count_up c; over_is (gap_reason q.gaps c) (Rule_spec.largest c); why_village_def l x; village_mark_def l x

let rec (often_is @ total) (l : word list) (q : {q : terms | are_terms l q}) (lists : layer) (data : {d : layer | has_both l lists d}) (i : t) (xs : {xs : t list | nums_at l i xs}) (v : t) :
    {u : unit | Rule_spec.how_often v (village_marks q.gaps lists (marks q lists data 1Z) xs) = with_mark l v i (i + length xs)} =
  let ms = village_marks q.gaps lists (marks q lists data 1Z) xs in nums_at_def l i xs; length_def xs; length_up xs; village_marks_def q.gaps lists (marks q lists data 1Z) xs; Rule_spec.how_often_def v ms; with_mark_def l v i (i + length xs);
  match xs with [] -> () | x :: r -> length_up r; one_village l q lists data x; one_if_def ((mark_at q lists data x).Rule_spec.of_.v = v); often_is l q lists data (i + 1Z) r v
let rec (each_is @ total) (l : word list) (q : {q : terms | are_terms l q}) (lists : layer) (data : {d : layer | has_both l lists d}) (i : t) (xs : {xs : t list | nums_at l i xs}) (a : t list)
    (o : {o : t | is_tail a o (Rule_spec.each_mark (village_marks q.gaps lists (marks q lists data 1Z) xs))}) : {u : unit | each_village l i (i + length xs) a o} =
  let s = marks q lists data 1Z in let ms = village_marks q.gaps lists s xs in nums_at_def l i xs; length_def xs; length_up xs; village_marks_def q.gaps lists s xs; Rule_spec.each_mark_def ms; each_village_def l i (i + length xs) a o; is_tail_def a o [];
  match xs with
  | [] -> ()
  | x :: r ->
    length_up r; one_village l q lists data x; let y = mark_at q lists data x in let more = Rule_spec.each_mark (village_marks q.gaps lists s r) in let k = y.Rule_spec.k in let n = y.Rule_spec.n in let f = y.Rule_spec.of_ in put_def f (k :: n :: more);
    one_told a o f.v (f.why :: k :: n :: more); one_told a (o + 1Z) f.why (k :: n :: more); one_told a (o + 2Z) k (n :: more); one_told a (o + 3Z) n more; each_is l q lists data (i + 1Z) r a (o + 4Z)
let rec (unlisted_is @ total) (l : word list) (lists : layer) (data : {d : layer | has_both l lists d}) (w : t) : {u : unit | Rule_spec.without_list lists w (number_at l 8Z) = unlisted l w} =
  Rule_spec.without_list_def lists w (number_at l 8Z); unlisted_def l w;
  if w <= number_at l 8Z then begin unlisted_is l lists data (w + 1Z); list_is l lists data w; one_if_def (match bag_cell lists w with Blank -> true | Full _ -> false) end else ()
[@@decreases if w <= number_at l 8Z then number_at l 8Z - w + 1Z else 0Z]
let (marked_right @ total) (l : {l : word list | 1Z <= number_at l 8Z}) (q : {q : terms | are_terms l q}) (lists : layer) (data : {d : layer | has_both l lists d}) (xs : {xs : t list | nums_at l 12Z xs && length xs = number_at l 11Z})
    (a : {a : t list | is_tail a 1Z (marked_answer q lists data xs)}) : {u : unit | marked_says l a} =
  let s = marks q lists data 1Z in let ms = village_marks q.gaps lists s xs in let n = Rule_spec.without_list lists 1Z q.last in are_terms_def l q; marked_answer_def q lists data xs; marked_says_def l a;
  let tail = Rule_spec.marks_answer n ms in marks_are l q lists data 1Z a 1Z tail; Rule_spec.marks_answer_def n ms; let o = 1Z + 2Z * number_at l 8Z in
  often_is l q lists data 12Z xs 1Z; often_is l q lists data 12Z xs 0Z; often_is l q lists data 12Z xs (m ()); unlisted_is l lists data 1Z; let rest = Rule_spec.each_mark ms in
  let one = Rule_spec.how_often 1Z ms in let none = Rule_spec.how_often 0Z ms in let open_ = Rule_spec.how_often (m ()) ms in
  one_told a o one (none :: open_ :: n :: rest); one_told a (o + 1Z) none (open_ :: n :: rest); one_told a (o + 2Z) open_ (n :: rest); one_told a (o + 3Z) n rest; each_is l q lists data 12Z xs a (o + 4Z)

(* {1 The question} *)

let rec (asked_are @ total) (l : word list) (p : t) (xs : {xs : line list | lines_stand l p 1Z 0Z xs}) :
    {u : unit | nums_at l p (Rule_spec.keys_of xs) && length (Rule_spec.keys_of xs) = how_many xs && some_outside l p (p + how_many xs) 1Z 1_000_000_000Z === not (asked_right xs)} =
  let ks = Rule_spec.keys_of xs in first_line l p 1Z 0Z xs; Rule_spec.keys_of_def xs; nums_at_def l p ks; length_def ks; asked_right_def xs; some_outside_def l p (p + how_many xs) 1Z 1_000_000_000Z;
  match xs with [] -> () | x :: r -> one_number l p x; from_to_def 1Z (key x) 1_000_000_000Z; asked_are l (p + 1Z) r
let rec (keys_are @ total) (l : word list) (p : t) (g : {g : t | 1Z <= g}) (h : t) (xs : {xs : line list | lines_stand l p g h xs}) : {u : unit | some_low_key l p g h (how_many xs) === not (keys_right xs)} =
  first_line l p g h xs; some_low_key_def l p g h (how_many xs); keys_right_def xs; match xs with [] -> () | x :: r -> key_is l p g h x; keys_are l (behind_line l p g h) g h r
let rec (values_are @ total) (l : word list) (i : t) (cs : {c : figure list | cells_stand l i c}) (low : t) (high : t) : {u : unit | some_wrong_value l i (i + 2Z * count cs) low high === not (values_right low high cs)} =
  cell_first l i cs; some_wrong_value_def l i (i + 2Z * count cs) low high; values_right_def low high cs; match cs with [] -> () | c :: r -> from_to_def low c.v high; values_are l (i + 2Z) r low high
let rec (data_are @ total) (l : word list) (p : t) (f : {f : t | 0Z <= f}) (xs : {xs : line list | lines_stand l p (1Z + 2Z * f) 0Z xs}) (low : t) (high : t) : {u : unit | some_wrong_data l p (1Z + 2Z * f) (how_many xs) low high === not (data_right low high xs)} =
  let g = 1Z + 2Z * f in first_line l p g 0Z xs; some_wrong_data_def l p g (how_many xs) low high; data_right_def low high xs;
  match xs with
  | [] -> ()
  | x :: r ->
    let b = behind_key x.nums in behind_key_def x.nums; nums_at_def l p x.nums; length_def x.nums; (match x.nums with [] -> () | _ :: _ -> cells_are l (p + 1Z) b f; values_are l (p + 1Z) (cells_of b) low high); data_are l (behind_line l p g 0Z) f r low high

let (args_are @ total) (l : word list) : {u : unit | arg l 2Z = number_at l 2Z && arg l 3Z = number_at l 3Z && arg l 4Z = number_at l 4Z && arg l 5Z = number_at l 5Z && arg l 6Z = number_at l 6Z && arg l 7Z = number_at l 7Z
    && arg l 8Z = number_at l 8Z && arg l 9Z = number_at l 9Z && is_odd_arg l 9Z === odd_at l 9Z} =
  arg_is l 2Z; arg_is l 3Z; arg_is l 4Z; arg_is l 5Z; arg_is l 6Z; arg_is l 7Z; arg_is l 8Z; arg_is l 9Z
let (marked_told @ total) (l : word list) : {u : unit | let a = marked_reply l in settled (marked_question l) (marked_argument l) (marked_size l) (marked_range l) (marked_says l a) a} =
  let a = marked_reply l in let f = number_at l 9Z in marked_reply_def l; marked_question_def l; args_are l;
  let none () : {u : unit | settled false (marked_argument l) (marked_size l) (marked_range l) (marked_says l a) [ 2Z ]} = no_question (marked_argument l) (marked_size l) (marked_range l) (marked_says l a) in
  if odd_at l 9Z || f < 0Z || (number_at l 2Z = 0Z && f <> 1Z) then none ()
  else begin
    let g = 1Z + 2Z * f in let third_ = [ { g; h = 0Z } ] in let second_ = { g = 1Z; h = 1Z } :: third_ in let shapes = { g = 1Z; h = 0Z } :: second_ in all_shapes_def shapes; all_shapes_def second_; all_shapes_def third_; all_shapes_def [];
    let e = behind_table l 10Z 1Z 0Z in let z = behind_table l e 1Z 1Z in tables_told l 10Z shapes; tables_fit_def l 10Z shapes; tables_fit_def l e second_; tables_fit_def l z third_; tables_fit_def l (behind_table l z g 0Z) [];
    match tables_behind 10Z shapes l with
    | No_tables -> none ()
    | Tables ts ->
      table_first l 10Z shapes ts;
      (match ts with
       | [] -> ()
       | v :: more ->
         table_first l e second_ more; lines_there l 10Z 1Z 0Z v;
         (match more with
          | [] -> ()
          | lists :: more ->
            table_first l z third_ more; lines_there l e 1Z 1Z lists;
            (match more with
             | [] -> ()
             | data :: more ->
               table_first l (behind_table l z g 0Z) [] more; lines_there l z g 0Z data;
               (match more with
                | _ :: _ -> ()
                | [] ->
                  match v with
                  | Absent -> none ()
                  | Lines vs ->
                    lines_in_def v; let ls = lines_in lists in let ds = lines_in data in
                    let argument = marked_arguments l in let size_ = marked_sizes l vs in let range = marked_ranges l vs ls ds in
                    marked_arguments_def l; marked_argument_def l; odd_args_are l 2Z 9Z; choice_is (number_at l 2Z); from_to_def 1Z (number_at l 3Z) 6Z; from_to_def (-100_000_000_000_000Z) (number_at l 4Z) 100_000_000_000_000Z;
                    choice_is (number_at l 5Z); choice_is (number_at l 6Z); choice_is (number_at l 7Z); from_to_def 1Z (number_at l 8Z) 100_000Z;
                    marked_sizes_def l vs; marked_size_def l; from_to_def 1Z f 1_000Z; twice_is l 12Z vs;
                    marked_ranges_def l vs ls ds; marked_range_def l; odd_lines l 12Z 1Z 0Z vs; odd_lines l (e + 2Z) 1Z 1Z ls; odd_lines l (z + 2Z) g 0Z ds; asked_are l 12Z vs; keys_are l (e + 2Z) 1Z 1Z ls; keys_are l (z + 2Z) g 0Z ds;
                    data_are l (z + 2Z) f ds (-100_000_000_000_000Z) 100_000_000_000_000Z; data_are l (z + 2Z) f ds 0Z 1_000_000Z;
                    let q = terms_of l in terms_of_def l; are_terms_def l q; has_both_def l lists data; let body = marked_answer q lists data (Rule_spec.keys_of vs) in behind_zero body;
                    let why = reason argument size_ range in reason_def argument size_ range; (if why = 0Z then marked_right l q lists data (Rule_spec.keys_of vs) a else ());
                    settled_so argument size_ range body (marked_says l a)))))
  end
