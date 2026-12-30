(* Section 7: the answer of homes_spec.ml is right by homes_plain.ml. The groups, their order and their first records are taken over from group_laws.ml of
   native/village_texts, for the same words at the same places. *)
open Bigint
open Cell_spec
open Words_spec
open Question_spec
open Ask_spec
open Homes_spec
open Sort
open Plain
open Plain_answers
open Ask_plain
open Homes_plain
open Place_laws
open Refusal_laws
open Cell_laws
open Group_laws
open Ask_laws

(* {1 One group} *)

(* The records [ys] from place [q] on and their cells from place [i] on. The group with the key [g] has number [n]. *)
let rec (members_are @ total) (l : word list) (all : {xs : line list | all_records l xs}) (g : {g : t list | has g (Rule_spec.sorted (Rule_spec.record_keys all))}) (n : {n : t | n = 1Z + below g (Rule_spec.sorted (Rule_spec.record_keys all))})
    (q : t) (ys : {ys : line list | are_records l q ys}) (know : (k : t list) -> {u : unit | is_part (Rule_spec.record_keys ys) (Rule_spec.record_keys all) k}) (i : t) (cs : {c : figure list | cells_stand l i c && count c = how_many ys}) :
    {u : unit | let f = members g (Rule_spec.record_keys ys) cs in let m = how_many ys in
      count f = brought_in l n 1Z q i m && knowns f = brought_in l n 2Z q i m && sum f = brought_in l n 3Z q i m && first_missing f = first_unknown l n q i m} =
  let ks = Rule_spec.record_keys all in let gs = Rule_spec.sorted ks in let s = Rule_spec.record_keys ys in let m = how_many ys in let f = members g s cs in record_first l q ys; cell_first l i cs; members_def g s cs;
  brought_in_def l n 1Z q i m; brought_in_def l n 2Z q i m; brought_in_def l n 3Z q i m; first_unknown_def l n q i m; count_def f; knowns_def f; sum_def f; first_missing_def f;
  match ys with
  | [] -> ()
  | y :: r ->
    let k = record_key y in let t = Rule_spec.record_keys r in know k; is_part_def s ks k; has_def k s; one_of k k; one_of k g; one_of g k; group_is l all q y; same_place g k gs;
    brings_in_def l n 1Z q i; brings_in_def l n 2Z q i; brings_in_def l n 3Z q i; worth_def l i;
    (match cs with [] -> () | c :: cs -> one_if_def (c.why = 0Z); members_are l all g n (behind_line l q 0Z 2Z) r (fun h -> know h; is_part_def s ks h; is_part_def t ks h; has_def h s) (i + 2Z) cs)

let[@def] are_homes (l : word list) (all : line list) (cs : figure list) : bool @ ghost = ghost_ (all_records l all && cells_stand l (cells_at l) cs && count cs = how_many all)
let (home_told @ total) (l : word list) (all : line list) (cs : {c : figure list | are_homes l all c}) (g : {g : t list | has g (Rule_spec.sorted (Rule_spec.record_keys all))}) (n : {n : t | n = 1Z + below g (Rule_spec.sorted (Rule_spec.record_keys all))})
    (a : t list) (o : t) (rest : {r : t list | let ks = Rule_spec.record_keys all in is_tail a o (group_answer (number_at l 2Z) (Rule_spec.place_in g 1Z ks) (members g ks cs) r)}) : {u : unit | home_says l n a o && is_tail a (o + 5Z) rest} =
  let ks = Rule_spec.record_keys all in let gaps = number_at l 2Z in let first = Rule_spec.place_in g 1Z ks in let f = members g ks cs in are_homes_def l all cs; all_records_def l all; group_answer_def gaps first f rest; home_says_def l n a o;
  first_is l all g n 8Z all (fun k -> is_part_def ks ks k) 1Z; members_are l all g n 8Z all (fun k -> is_part_def ks ks k) (cells_at l) cs; let t = total gaps f in total_is gaps f;
  let r3 = knowns f :: rest in let r2 = put t r3 in one_told a o first (count f :: r2); one_told a (o + 1Z) (count f) r2;
  figure_told a (o + 2Z) t r3 t.why (sum f); one_told a (o + 4Z) (knowns f) rest

(* {1 All groups} *)

let rec (homes_all @ total) (l : word list) (all : line list) (cs : {c : figure list | are_homes l all c}) (n : t) (part : {part : keys | rising part}) (know : (k : t list) -> {u : unit | is_behind part (Rule_spec.sorted (Rule_spec.record_keys all)) n k})
    (last : {last : t | last = n - 1Z + Rule_spec.tally part}) (a : t list) (o : {o : t | is_tail a o (all_answers (number_at l 2Z) (Rule_spec.record_keys all) cs part)}) : {u : unit | homes_say l n last a o} =
  let ks = Rule_spec.record_keys all in let gs = Rule_spec.sorted ks in let gaps = number_at l 2Z in all_answers_def gaps ks cs part; Rule_spec.tally_def part; homes_say_def l n last a o; is_tail_def a o []; rising_def part;
  match part with
  | [] -> ()
  | g :: r ->
    Sort.size_up r; know g; is_behind_def part gs n g; has_def g part; one_of g g; below_def g part; one_if_def (order g g = -1Z); none_below g r; are_homes_def l all cs; all_records_def l all;
    home_told l all cs g n a o (all_answers gaps ks cs r);
    homes_all l all cs (n + 1Z) r (fun k -> know k; is_behind_def part gs n k; is_behind_def r gs (n + 1Z) k; has_def k part; below_def k part; one_if_def (order g k = -1Z); before_def g k; if has k r then least g r k else ()) last a (o + 5Z)
let (homes_right @ total) (l : word list) (all : line list) (cs : {c : figure list | are_homes l all c}) (a : t list) (o : {o : t | o = 1Z && is_tail a o (settlements_of (number_at l 2Z) (Rule_spec.record_keys all) cs)}) : {u : unit | homes_says l a} =
  let ks = Rule_spec.record_keys all in let gs = Rule_spec.sorted ks in settlements_of_def (number_at l 2Z) ks cs; homes_says_def l a; are_homes_def l all cs; all_records_def l all; all_are l 8Z all; Sort.sorted_rises ks;
  homes_all l all cs 1Z gs (fun k -> is_behind_def gs gs 1Z k) (Rule_spec.tally gs) a 1Z

(* {1 The question} *)

let rec (households_are @ total) (l : word list) (p : t) (ys : {ys : line list | lines_stand l p 2Z 0Z ys}) : {u : unit | cells_stand l p (households ys) && count (households ys) = how_many ys} =
  first_line l p 2Z 0Z ys; households_def ys; let cs = households ys in cells_stand_def l p cs; count_def cs;
  match ys with [] -> () | y :: r -> line_stands_def l p 2Z 0Z y; field_at l p y.nums 0Z; field_at l p y.nums 1Z; households_are l (p + 2Z) r
let (args_are @ total) (l : word list) : {u : unit | arg l 2Z = number_at l 2Z && is_odd_arg l 2Z === odd_at l 2Z && arg l 3Z = number_at l 3Z && arg l 4Z = number_at l 4Z && arg l 5Z = number_at l 5Z
    && odd_args l 3Z 6Z === (odd_at l 3Z || odd_at l 4Z || odd_at l 5Z)} =
  arg_is l 2Z; arg_is l 3Z; arg_is l 4Z; arg_is l 5Z; odd_args_are l 3Z 6Z; some_odd_def l 3Z 6Z; some_odd_def l 4Z 6Z; some_odd_def l 5Z 6Z; some_odd_def l 6Z 6Z
let (homes_told @ total) (l : word list) : {u : unit | let a = homes_reply l in settled (homes_question l) (homes_argument l) (homes_size l) (homes_range l) (homes_says l a) a} =
  let a = homes_reply l in homes_reply_def l; homes_question_def l; args_are l; cells_at_def l;
  let h = behind_table l 6Z 0Z 2Z in let last = [ { g = 2Z; h = 0Z } ] in let shapes = { g = 0Z; h = 2Z } :: last in all_shapes_def shapes; all_shapes_def last; all_shapes_def []; tables_told l 6Z shapes; tables_fit_def l 6Z shapes;
  tables_fit_def l h last; tables_fit_def l (behind_table l h 2Z 0Z) [];
  let none () : {u : unit | settled false (homes_argument l) (homes_size l) (homes_range l) (homes_says l a) [ 2Z ]} = no_question (homes_argument l) (homes_size l) (homes_range l) (homes_says l a) in
  match tables_behind 6Z shapes l with
  | No_tables -> none ()
  | Tables ts ->
    table_first l 6Z shapes ts;
    (match ts with
     | [] -> ()
     | x :: more ->
       table_first l h last more; lines_there l 6Z 0Z 2Z x;
       (match more with
        | [] -> ()
        | y :: more ->
          table_first l (behind_table l h 2Z 0Z) [] more; lines_there l h 2Z 0Z y;
          (match more with
           | _ :: _ -> ()
           | [] ->
             match x, y with
             | Lines xs, Lines ys ->
               lines_in_def x; lines_in_def y; texts_are l 8Z 0Z 2Z xs; homes_formed_def l xs ys;
               if not (homes_formed l xs ys) then none ()
               else begin
                 let argument = homes_arguments l in let size_ = homes_sizes xs in let range = homes_ranges ys in
                 homes_arguments_def l; homes_argument_def l; choice_is (number_at l 2Z); homes_sizes_def xs; homes_size_def l; long_is l 8Z 0Z 2Z xs 1_000Z;
                 let cs = households ys in households_are l (h + 2Z) ys; homes_ranges_def ys; homes_range_def l; odd_lines l (h + 2Z) 2Z 0Z ys; wrong_cells l (h + 2Z) cs 0Z 10_000_000Z;
                 let body = settlements_of (arg l 2Z) (Rule_spec.record_keys xs) cs in are_records_def l 8Z xs; all_records_def l xs; are_homes_def l xs cs; behind_zero body;
                 let why = reason argument size_ range in reason_def argument size_ range; (if why = 0Z then homes_right l xs cs a 1Z else ());
                 settled_so argument size_ range body (homes_says l a)
               end
             | _ -> none ())))
