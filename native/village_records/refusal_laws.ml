(* A question is refused for the reasons of [is_refused] of plain.ml, and for no other. *)
open Bigint
open Cell_spec
open Column_spec
open Question_spec
open Plain
open Place_laws
open Name_laws

(* {1 Where lines and tables end} *)

let rec (even_lines @ total) (l : word list) (p : t) (f : {f : t | 0Z <= f}) (xs : {xs : line list | lines_stand l p f xs}) : {u : unit | behind_lines l p f (how_many xs) = p + (1Z + f) * how_many xs} =
  lines_stand_def l p f xs; how_many_def xs; behind_lines_def l p f (how_many xs); match xs with [] -> () | x :: r -> many_up r; line_stands_def l p f x; first_field_def p f; even_lines l (behind_line l p f) f r
let (stands_is @ total) (l : word list) (q : {q : question | stands l q}) :
    {u : unit | let k = number_at l 0Z in
      7Z <= amount l && is_kind k && q.kind = k && q.a = number_at l 1Z && q.b = number_at l 2Z && q.c = number_at l 3Z && q.d = number_at l 4Z && q.odd_ === some_odd_word l 1Z 5Z
      && layer_stands l 5Z (first_shape k) q.one && layer_stands l (second l) (second_shape k) q.two && is_formed q
      && line_count l 5Z = how_many (lines_in q.one) && line_count l (second l) = how_many (lines_in q.two)
      && lines_stand l 7Z (first_shape k) (lines_in q.one) && lines_stand l (second l + 2Z) (second_shape k) (lines_in q.two)
      && (first_shape k < 0Z || not (is_there q.one) || second l = 7Z + (1Z + first_shape k) * how_many (lines_in q.one))} =
  let k = number_at l 0Z in let e = second l in
  stands_def l q; line_count_def l 5Z; line_count_def l e; lines_in_def q.one; lines_in_def q.two; how_many_def []; is_there_def q.one;
  layer_stands_def l 5Z (first_shape k) q.one; layer_stands_def l e (second_shape k) q.two; lines_stand_def l 7Z (first_shape k) []; lines_stand_def l (e + 2Z) (second_shape k) [];
  many_up (lines_in q.one); second_def l; behind_table_def l 5Z (first_shape k); odd_gone l 5Z; odd_gone l 6Z;
  (match q.one with Absent -> () | Lines xs -> if first_shape k < 0Z then () else even_lines l 7Z (first_shape k) xs)

(* {1 Runs of numbers} *)

let rec (outside_is @ total) (l : word list) (i : t) (low : t) (high : t) (a : {a : t list | nums l i a}) : {u : unit | some_outside l i (i + length a) low high === not (all_from_to low high a)} =
  nums_def l i a; length_def a; length_up a; some_outside_def l i (i + length a) low high; all_from_to_def low high a; match a with [] -> () | v :: r -> length_up r; from_to_def low v high; outside_is l (i + 1Z) low high r
let rec (keys_are @ total) (l : word list) (p : t) (xs : {xs : line list | lines_stand l p 0Z xs}) : {u : unit | nums l p (keys_of xs) && length (keys_of xs) = how_many xs} =
  lines_stand_def l p 0Z xs; how_many_def xs; keys_of_def xs; nums_def l p (keys_of xs); length_def (keys_of xs);
  match xs with [] -> () | x :: r -> line_stands_def l p 0Z x; first_field_def p 0Z; keys_are l (behind_line l p 0Z) r

(* {1 Names} *)

(* The entry [x] of a column of names, or an allowed name, stands at place [p]. *)
let[@def] entry_at (l : word list) (p : t) (x : line) : bool @ ghost = ghost_ (line_stands l p (-1Z) x && is_entry 52Z x)
let (no_data_is @ total) (u : unit) : {u : unit | no_data () === no_data_ ()} = no_data_def (); no_data__def ()
let (nameless_is @ total) (l : word list) (p : t) (x : {x : line | entry_at l p x}) : {u : unit | nameless l p === (called x === []) && (called x === [] || called x === left 0Z x.fields)} =
  entry_at_def l p x; line_stands_def l p (-1Z) x; is_entry_def 52Z x; first_field_def p (-1Z); nameless_def l p; called_def x; let stop = behind_line l p (-1Z) in
  says_nothing_def l (p + 2Z) stop; reads_is l (p + 2Z) x.fields [] 0Z; reads_is l (p + 2Z) x.fields (no_data_ ()) 0Z; no_data_is (); tidy_is x.fields; same_is (tidy x.fields) (no_data ()); no_data__def (); length_def x.fields; left_def 0Z x.fields; length_up x.fields
let (same_name_is @ total) (l : word list) (p : t) (x : {x : line | entry_at l p x}) (q : t) (y : {y : line | entry_at l q y}) :
    {u : unit | called x === [] || (same_name l p q === (called x === called y) && same_text (called y) (called x) === (called x === called y))} =
  nameless_is l p x; nameless_is l q y; same_is (called y) (called x); same_name_def l p q; entry_at_def l p x; line_stands_def l p (-1Z) x; first_field_def p (-1Z); entry_at_def l q y; line_stands_def l q (-1Z) y; first_field_def q (-1Z);
  alike_is l (p + 2Z) x.fields (q + 2Z) y.fields false; called_def x; called_def y; is_entry_def 52Z y; tidy_is x.fields; tidy_is y.fields; same_is (tidy x.fields) (no_data ()); same_is (tidy y.fields) (no_data ()); left_def 0Z y.fields; length_def y.fields;
  match y.fields with [] -> () | _ :: r -> length_up r
let[@def] entries_at (l : word list) (p : t) (xs : line list) : bool @ ghost = ghost_ (lines_stand l p (-1Z) xs && all_entries 52Z xs)
let (entries_step @ total) (l : word list) (p : t) (xs : {xs : line list | entries_at l p xs}) : {u : unit | match xs with [] -> true | x :: r -> entry_at l p x && entries_at l (behind_line l p (-1Z)) r && how_many xs = 1Z + how_many r && 0Z <= how_many r} =
  entries_at_def l p xs; lines_stand_def l p (-1Z) xs; all_entries_def 52Z xs; how_many_def xs; match xs with [] -> () | x :: r -> entry_at_def l p x; entries_at_def l (behind_line l p (-1Z)) r; many_up r
let rec (among_is @ total) (l : word list) (p : t) (x : {x : line | entry_at l p x && not (called x === [])}) (q : t) (ys : {ys : line list | entries_at l q ys}) :
    {u : unit | name_among l p q (how_many ys) === is_among (called x) (all_called ys)} =
  entries_step l q ys; how_many_def ys; name_among_def l p q (how_many ys); all_called_def ys; is_among_def (called x) (all_called ys);
  match ys with [] -> () | y :: r -> same_name_is l p x q y; among_is l p x (behind_line l q (-1Z)) r
let rec (names_are @ total) (l : word list) (p : t) (xs : {xs : line list | entries_at l p xs}) : {u : unit | bad_names l p (how_many xs) === not (none_odd xs && names_right (all_called xs))} =
  entries_step l p xs; how_many_def xs; bad_names_def l p (how_many xs); all_called_def xs; names_right_def (all_called xs); none_odd_def xs;
  match xs with
  | [] -> ()
  | x :: r -> entry_at_def l p x; line_stands_def l p (-1Z) x; nameless_is l p x; let next = behind_line l p (-1Z) in names_are l next r; (match called x with [] -> () | _ :: _ -> among_is l p x next r)

(* {1 The three reasons} *)

let (choice_is @ total) (v : t) : {u : unit | not_named v === not (choice v)} = choice_def v; not_named_def v
let (limit_is @ total) (has : t) (v : t) : {u : unit | bad_limit has v === not (limit_right has v)} =
  let e = 1_000_000_000_000_000_000Z in limit_right_def has v; bad_limit_def has v; from_to_def (- e) v e
let (simple_argument @ total) (l : word list) (q : {q : question | stands l q && not (q.kind = 4Z || q.kind = 52Z)}) : {u : unit | bad_argument l === not (arguments_right q)} =
  stands_is l q; bad_argument_def l; arguments_right_def q; let k = number_at l 0Z in is_kind_def k; let a = number_at l 1Z in let b = number_at l 2Z in let c = number_at l 3Z in let d = number_at l 4Z in
  choice_is a; choice_is b; choice_is c; limit_is a b; limit_is c d; limit_right_def a b; limit_right_def c d;
  from_to_def 0Z a 1_000Z; from_to_def 1Z a 100_000Z; from_to_def 0Z b 3Z; from_to_def 0Z c 100_000_000_000_000Z
let (asked_argument @ total) (l : word list) (q : {q : question | stands l q && q.kind = 4Z}) : {u : unit | bad_argument l === not (arguments_right q)} =
  stands_is l q; bad_argument_def l; arguments_right_def q; first_shape_def 4Z; is_formed_def q; choice_is (number_at l 1Z);
  let one = lines_in q.one in keys_are l 7Z one; outside_is l 7Z 1Z 1_000_000_000Z (keys_of one)
let (names_argument @ total) (l : word list) (q : {q : question | stands l q && q.kind = 52Z}) : {u : unit | bad_argument l === not (arguments_right q)} =
  stands_is l q; bad_argument_def l; arguments_right_def q; first_shape_def 52Z; is_formed_def q; is_there_def q.one; lines_in_def q.one; line_count_def l 5Z; layer_stands_def l 5Z (-1Z) q.one;
  let one = lines_in q.one in names_fine_def one; from_to_def 1Z (how_many one) 100Z; is_column_def 52Z q.one; entries_at_def l 7Z one; names_are l 7Z one
let (argument_is @ total) (l : word list) (q : {q : question | stands l q}) : {u : unit | bad_argument l === not (arguments_right q)} =
  if q.kind = 4Z then asked_argument l q else if q.kind = 52Z then names_argument l q else simple_argument l q

let rec (uneven_is @ total) (l : word list) (p : t) (xs : {xs : line list | lines_stand l p (-1Z) xs}) (n : t) (short : bool) :
    {u : unit | some_uneven l p (how_many xs) (if short then 0Z else n) (if short then 1_000Z else n) === not (if short then all_short xs else all_with n xs)} =
  lines_stand_def l p (-1Z) xs; how_many_def xs; some_uneven_def l p (how_many xs) (if short then 0Z else n) (if short then 1_000Z else n); all_short_def xs; all_with_def n xs;
  match xs with [] -> () | x :: r -> many_up r; line_stands_def l p (-1Z) x; length_up x.fields; uneven_is l (behind_line l p (-1Z)) r n short
let (size_is @ total) (l : word list) (q : {q : question | stands l q}) : {u : unit | bad_size l === not (sizes_right q)} =
  stands_is l q; bad_size_def l; sizes_right_def q; let k = number_at l 0Z in is_kind_def k; first_shape_def k; second_shape_def k; let one = lines_in q.one in let two = lines_in q.two in
  many_up one; many_up two; most_of_first_def k; few_def (most_of_first k) q.one; few_def 10_000_000Z q.two; let e = second l in
  layer_stands_def l 5Z (first_shape k) q.one; lines_in_def q.one; is_formed_def q; is_there_def q.one;
  if k = 3Z then uneven_is l (e + 2Z) two q.a false else if k = 52Z then begin uneven_is l 7Z one 0Z true; uneven_is l (e + 2Z) two 0Z true end else ()

let[@def transparent] which (is_second : bool) : t = if is_second then 2Z else 1Z
let (key_is @ total) (k : {k : t | is_kind k}) (s : bool) (v : t) : {u : unit | key_fits k s v === fits (key_span k (which s)) v} =
  is_kind_def k; key_fits_def k s v; key_span_def k (which s); fits_def (key_span k (which s)) v; from_to_def 1Z v 1_000_000_000Z; from_to_def (-1_000_000_000Z) v 1_000_000_000Z; from_to_def (-100_000Z) v 1_000_000Z
let (field_is @ total) (k : {k : t | is_kind k}) (s : bool) (j : t) (v : t) : {u : unit | field_fits k s j v === fits (field_span k (which s) j) v} =
  is_kind_def k; field_fits_def k s j v; field_span_def k (which s) j; fits_def (field_span k (which s) j) v; let e = 1_000_000_000_000_000_000Z in from_to_def (- e) v e; from_to_def 0Z v 10_000_000Z; from_to_def 1Z v 1_000_000_000Z;
  from_to_def 0Z v 1_000_000Z; from_to_def 0Z v 100_000_000Z; from_to_def 1Z v 3Z; from_to_def 0Z v 3Z; from_to_def 0Z v 100_000_000_000_000Z
let rec (misfit_is @ total) (l : word list) (i : t) (a : {a : t list | nums l i a}) (k : {k : t | is_kind k}) (s : bool) (j : t) : {u : unit | some_misfit l i (i + length a) k s j === not (fields_right k (which s) j a)} =
  nums_def l i a; length_def a; length_up a; some_misfit_def l i (i + length a) k s j; fields_right_def k (which s) j a; match a with [] -> () | v :: r -> length_up r; field_is k s j v; misfit_is l (i + 1Z) r k s (j + 1Z)
let rec (lines_bad @ total) (l : word list) (p : t) (f : t) (xs : {xs : line list | lines_stand l p f xs}) (k : {k : t | is_kind k}) (s : bool) : {u : unit | bad_lines l p f (how_many xs) k s === not (lines_right k (which s) xs)} =
  lines_stand_def l p f xs; how_many_def xs; bad_lines_def l p f (how_many xs) k s; lines_right_def k (which s) xs;
  match xs with [] -> () | x :: r -> many_up r; line_stands_def l p f x; key_is k s x.key; misfit_is l (first_field p f) x.fields k s 0Z; lines_bad l (behind_line l p f) f r k s
let (range_is @ total) (l : word list) (q : {q : question | stands l q}) : {u : unit | bad_range l === not (lines_right q.kind 1Z (lines_in q.one) && lines_right q.kind 2Z (lines_in q.two))} =
  stands_is l q; bad_range_def l; let k = number_at l 0Z in lines_bad l 7Z (first_shape k) (lines_in q.one) k false; lines_bad l (second l + 2Z) (second_shape k) (lines_in q.two) k true

let (refused_told @ total) (l : word list) (q : {q : question | stands l q}) : {u : unit | let why = refusal q in if why = 0Z then is_accepted l else is_refused l why && not (is_accepted l)} =
  refusal_def q; argument_is l q; size_is l q; range_is l q; is_accepted_def l; is_refused_def l (refusal q); stands_def l q
