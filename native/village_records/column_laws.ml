(* Section 5: the answers of the definition are right by plain.ml. *)
open Bigint
open Cell_spec
open Column_spec
open Question_spec
open Plain
open Place_laws
open Name_laws
open Refusal_laws
open Cell_laws

(* {1 Numbers} *)

let rec (faults_are @ total) (l : {l : word list | (number_at l 1Z <> 1Z || number_at l 3Z <> 1Z || number_at l 2Z <= number_at l 4Z)}) (i : t) (xs : {xs : line list | lines_stand l i 1Z xs && all_entries 51Z xs}) (k : t) :
    {u : unit | let f = faults (number_at l 1Z) (number_at l 2Z) (number_at l 3Z) (number_at l 4Z) xs in let stop = i + 2Z * how_many xs in
      how_often 1Z f = such l 0Z i stop && how_often 2Z f = such l 2Z i stop && how_often 3Z f = such l 3Z i stop && how_often 4Z f = such l 4Z i stop && first_from 2Z k f = first_wrong l i stop k
      && 0Z <= how_often 2Z f && 0Z <= how_often 3Z f && 0Z <= how_often 4Z f && (k <= 0Z || (first_from 2Z k f = 0Z || k <= first_from 2Z k f) && (first_from 2Z k f = 0Z) === (how_often 2Z f = 0Z && how_often 3Z f = 0Z && how_often 4Z f = 0Z))} =
  let a = number_at l 1Z in let b = number_at l 2Z in let c = number_at l 3Z in let d = number_at l 4Z in let f = faults a b c d xs in let stop = i + 2Z * how_many xs in
  lines_stand_def l i 1Z xs; how_many_def xs; many_up xs; all_entries_def 51Z xs; faults_def a b c d xs; how_often_def 1Z f; how_often_def 2Z f; how_often_def 3Z f; how_often_def 4Z f; first_from_def 2Z k f;
  such_def l 0Z i stop; such_def l 2Z i stop; such_def l 3Z i stop; such_def l 4Z i stop; first_wrong_def l i stop k;
  match xs with
  | [] -> ()
  | x :: r ->
    many_up r; line_stands_def l i 1Z x; first_field_def i 1Z; field_at l (i + 1Z) x.fields 0Z; is_entry_def 51Z x; let v = fault a b c d x in fault_def a b c d x;
    is_such_def l 0Z i; is_such_def l 2Z i; is_such_def l 3Z i; is_such_def l 4Z i; is_wrong_def l i; too_low_def l i; too_high_def l i; one_if_def (v = 1Z); one_if_def (v = 2Z); one_if_def (v = 3Z); one_if_def (v = 4Z);
    faults_are l (i + 2Z) r (k + 1Z)
let (numbers_told @ total) (l : {l : word list | (number_at l 1Z <> 1Z || number_at l 3Z <> 1Z || number_at l 2Z <= number_at l 4Z)}) (column : {x : layer | layer_stands l 5Z 1Z x && is_column 51Z x}) (a : t list)
    (o : {o : t | o = 1Z && is_tail a o (checked_numbers (number_at l 1Z) (number_at l 2Z) (number_at l 3Z) (number_at l 4Z) column)}) : {u : unit | numbers_say l a} =
  let low = number_at l 2Z in let high = number_at l 4Z in let has_low = number_at l 1Z in let has_high = number_at l 3Z in
  layer_stands_def l 5Z 1Z column; is_column_def 51Z column; checked_numbers_def has_low low has_high high column; numbers_say_def l a; missing_def 1Z;
  match column with
  | Absent -> figure_told a 1Z (missing 1Z) [] 1Z 0Z; is_tail_def a 3Z []
  | Lines xs ->
    faults_are l 7Z xs 1Z; let f = faults has_low low has_high high xs in let first = first_from 2Z 1Z f in let ok = one_if (first = 0Z) in one_if_def (first = 0Z); known_def ok;
    let r1 = [ how_often 4Z f; first ] in let r2 = how_often 2Z f :: how_often 3Z f :: r1 in
    figure_told a 1Z (known ok) (how_often 1Z f :: r2) 0Z ok; is_figure_def a 1Z 0Z ok; one_told a 3Z (how_often 1Z f) r2; one_told a 4Z (how_often 2Z f) (how_often 3Z f :: r1); one_told a 5Z (how_often 3Z f) r1;
    one_told a 6Z (how_often 4Z f) [ first ]; one_told a 7Z first []; is_tail_def a 8Z []; is_figure_def a 1Z 0Z (if out a 4Z = 0Z && out a 5Z = 0Z && out a 6Z = 0Z then 1Z else 0Z)

(* {1 Names} *)

let[@def] is_missing (t : t list) : bool = match t with [] -> true | _ -> false
let rec (named_is @ total) (l : word list) (q : t) (y : {y : line | entry_at l q y}) (p : t) (xs : {xs : line list | entries_at l p xs}) :
    {u : unit | (is_missing (called y) || named (called y) (all_called xs) = how_named l q p (how_many xs)) && named [] (all_called xs) = how_nameless l p (how_many xs)} =
  let c = all_called xs in is_missing_def (called y); entries_step l p xs; how_many_def xs; all_called_def xs; named_def (called y) c; named_def [] c; how_named_def l q p (how_many xs); how_nameless_def l p (how_many xs);
  match xs with
  | [] -> ()
  | x :: r -> nameless_is l p x; same_name_is l p x q y; same_is (called x) (called y); same_is (called x) []; one_if_def (same_text (called x) (called y)); one_if_def (same_text (called x) []); named_is l q y (behind_line l p (-1Z)) r
let rec (strays_are @ total) (l : word list) (names : {ns : line list | entries_at l 7Z ns}) (p : t) (xs : {xs : line list | entries_at l p xs}) (k : t) :
    {u : unit | let ns = all_called names in let c = all_called xs in let n = how_many names in let m = how_many xs in
      others ns c = strays l n p m && first_other ns k c = first_stray l n p m k && 0Z <= others ns c && (k <= 0Z || ((first_other ns k c = 0Z) === (others ns c = 0Z)))} =
  let ns = all_called names in let c = all_called xs in let n = how_many names in let m = how_many xs in
  entries_step l p xs; how_many_def xs; all_called_def xs; others_def ns c; first_other_def ns k c; strays_def l n p m; first_stray_def l n p m k;
  match xs with
  | [] -> ()
  | x :: r ->
    nameless_is l p x; is_stray_def l n p; let t = called x in is_other_def ns t; one_if_def (is_other ns t); (match t with [] -> () | _ -> among_is l p x 7Z names); strays_are l names (behind_line l p (-1Z)) r (k + 1Z)
let rec (each_told @ total) (l : word list) (q : t) (ns : {ns : line list | entries_at l q ns && names_right (all_called ns)}) (p : {p : t | p = second l + 2Z}) (xs : {xs : line list | entries_at l p xs && line_count l (second l) = how_many xs})
    (rest : t list) (a : t list) (o : {o : t | is_tail a o (each_named (all_called ns) (all_called xs) rest)}) : {u : unit | each_name_says l q (how_many ns) a o && is_tail a (o + how_many ns) rest} =
  let c = all_called xs in entries_step l q ns; how_many_def ns; all_called_def ns; names_right_def (all_called ns); each_named_def (all_called ns) c rest; each_name_says_def l q (how_many ns) a o;
  match ns with
  | [] -> ()
  | y :: r -> is_missing_def (called y); named_is l q y p xs; one_told a o (named (called y) c) (each_named (all_called r) c rest); each_told l (behind_line l q (-1Z)) r p xs rest a (o + 1Z)
let (last_three @ total) (a : t list) (o : t) (x : t) (y : t) (z : {z : t | is_tail a o [ x; y; z ]}) : {u : unit | out a o = x && out a (o + 1Z) = y && out a (o + 2Z) = z && size a = o + 3Z} =
  one_told a o x [ y; z ]; one_told a (o + 1Z) y [ z ]; one_told a (o + 2Z) z []; is_tail_def a (o + 3Z) []
let (lines_told @ total) (l : word list) (names : {ns : line list | entries_at l 7Z ns && names_right (all_called ns) && 1Z <= how_many ns}) (xs : {xs : line list | entries_at l (second l + 2Z) xs && line_count l (second l) = how_many xs})
    (a : t list) (o : {o : t | o = 1Z && is_tail a o (checked_names names (Lines xs))}) :
    {u : unit | let e = second l in let n = how_many names in let m = how_many xs in
      size a = 6Z + n && each_name_says l 7Z n a 3Z && out a (3Z + n) = how_nameless l (e + 2Z) m && out a (4Z + n) = strays l n (e + 2Z) m && out a (5Z + n) = first_stray l n (e + 2Z) m 1Z
      && is_figure a 1Z 0Z (if out a (4Z + n) = 0Z then 1Z else 0Z)} =
  let p = second l + 2Z in let n = how_many names in let ns = all_called names in let c = all_called xs in let first = first_other ns 1Z c in let ok = one_if (first = 0Z) in let rest = [ named [] c; others ns c; first ] in
  checked_names_def names (Lines xs); one_if_def (first = 0Z); known_def ok; strays_are l names p xs 1Z; entries_step l 7Z names; how_many_def names; (match names with [] -> () | y :: _ -> named_is l 7Z y p xs);
  figure_told a 1Z (known ok) (each_named ns c rest) 0Z ok; each_told l 7Z names p xs rest a 3Z; last_three a (3Z + n) (named [] c) (others ns c) first
let (names_told @ total) (l : word list) (names : {ns : line list | entries_at l 7Z ns && names_right (all_called ns) && how_many ns = number_at l 6Z && 1Z <= how_many ns}) (column : {x : layer | layer_stands l (second l) (-1Z) x && is_column 52Z x})
    (a : t list) (o : {o : t | o = 1Z && is_tail a o (checked_names names column)}) : {u : unit | names_say l a} =
  let e = second l in layer_stands_def l e (-1Z) column; is_column_def 52Z column; names_say_def l a; line_count_def l e;
  match column with
  | Absent -> checked_names_def names column; missing_def 1Z; figure_told a 1Z (missing 1Z) [] 1Z 0Z; is_tail_def a 3Z []
  | Lines xs -> entries_at_def l (e + 2Z) xs; lines_told l names xs a o
