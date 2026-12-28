(* The reason that is given for a refusal is the first one that holds by plain.ml, and none is given exactly when none holds. *)
open Bigint
open Cell_spec
open Question_spec
open Plain
open Place_laws

let rec (how_many_up @ total) (l : line list) : {u : unit | 0Z <= how_many l} = how_many_def l; match l with [] -> () | _ :: r -> how_many_up r
let rec (length_up @ total) (l : t list) : {u : unit | 0Z <= length l} = length_def l; match l with [] -> () | _ :: r -> length_up r
let rec (many_up @ total) (l : value list) : {u : unit | 0Z <= many l} = many_def l; match l with [] -> () | _ :: r -> many_up r

(* {1 Lists of numbers} *)

let rec (outside_is @ total) (l : word list) (i : t) (low : t) (high : t) (a : {a : t list | nums l i a}) : {u : unit | some_outside l i (i + length a) low high === not (all_from_to low high a)} =
  nums_def l i a; length_def a; length_up a; some_outside_def l i (i + length a) low high; all_from_to_def low high a;
  match a with [] -> () | v :: r -> length_up r; from_to_def low v high; outside_is l (i + 1Z) low high r
let rec (gone_is @ total) (l : word list) (i : t) (a : {a : t list | nums l i a}) : {u : unit | some_gone l i (i + length a) === is_in (gone ()) a} =
  nums_def l i a; length_def a; length_up a; some_gone_def l i (i + length a); is_in_def (gone ()) a; match a with [] -> () | _ :: r -> length_up r; gone_is l (i + 1Z) r
let rec (in_is @ total) (l : word list) (y : t) (i : t) (a : {a : t list | nums l i a && not (some_odd_word l i (i + length a))}) : {u : unit | stands_in l y i (i + length a) === is_in y a} =
  nums_def l i a; length_def a; length_up a; stands_in_def l y i (i + length a); is_in_def y a; some_odd_word_def l i (i + length a); match a with [] -> () | _ :: r -> length_up r; in_is l y (i + 1Z) r

let rec (has_is @ total) (l : word list) (y : t) (i : t) (a : {a : word list | stand l i a}) : {u : unit | has y a === stands_in l y i (i + words a)} =
  stand_def l i a; words_def a; amount_up a; has_def y a; stands_in_def l y i (i + words a); match a with [] -> () | w :: r -> amount_up r; is_odd_def w; number_def w; has_is l y (i + 1Z) r
let rec (twice_is @ total) (l : word list) (i : t) (a : {a : word list | stand l i a}) : {u : unit | twice a === some_twice l i (i + words a)} =
  stand_def l i a; words_def a; amount_up a; twice_def a; some_twice_def l i (i + words a);
  match a with [] -> () | w :: r -> amount_up r; is_odd_def w; number_def w; (match w with Some v -> has_is l v (i + 1Z) r | None -> ()); twice_is l (i + 1Z) r

(* {1 Size} *)

let rec (numbers_short @ total) (kind : t) (l : word list) (i : t) (a : {a : value list | vals l i a}) : {u : unit | values_short kind a} =
  vals_def l i a; values_short_def kind a; match a with [] -> () | v :: r -> value_short_def kind v; numbers_short kind l (i + 1Z) r
let rec (long_is @ total) (kind : t) (l : word list) (p : t) (f : t) (xs : {xs : line list | lines_stand l p f xs}) : {u : unit | not (lines_short kind xs) === (f < 0Z && some_long l p f (how_many xs) (longest kind))} =
  lines_stand_def l p f xs; lines_short_def kind xs; how_many_def xs; some_long_def l p f (how_many xs) (longest kind); longest_def kind;
  match xs with
  | [] -> ()
  | x :: rest ->
    how_many_up rest; line_stands_def l p f x; long_is kind l (behind_line l p f) f rest;
    if f < 0Z then (match x.fields with [ v ] -> values_short_def kind x.fields; values_short_def kind []; value_short_def kind v | _ -> ()) else numbers_short kind l (p + 1Z) x.fields
let (large_is @ total) (kind : t) (l : word list) (p : t) (f : t) (layer : {x : layer | layer_stands l p f x}) : {u : unit | too_large l p f (longest kind) === not (layer_small kind layer)} =
  layer_stands_def l p f layer; too_large_def l p f (longest kind); layer_small_def kind layer; match layer with Absent -> () | Lines xs -> long_is kind l (p + 2Z) f xs

(* {1 Range} *)

let[@def transparent] which (is_second : bool) : t = if is_second then 2Z else 1Z
let (highest_is @ total) (kind : {k : t | is_section k}) (is_second : bool) (j : {j : t | 0Z <= j}) : {u : unit | largest kind (which is_second) j = highest kind is_second j} =
  is_section_def kind; largest_def kind (which is_second) j; highest_def kind is_second j
let rec (bad_is @ total) (kind : {k : t | is_section k}) (is_second : bool) (l : word list) (i : t) (j : {j : t | 0Z <= j}) (a : {a : value list | vals l i a}) :
    {u : unit | some_bad l i (i + many a) kind is_second j === (some_odd_word l i (i + many a) || not (values_right kind (which is_second) j a))} =
  let stop = i + many a in vals_def l i a; many_def a; many_up a; some_bad_def l i stop kind is_second j; some_odd_word_def l i stop; values_right_def kind (which is_second) j a;
  match a with [] -> () | v :: r ->
    many_up r; let h = highest kind is_second j in highest_is kind is_second j; bad_value_def l i h; value_right_def h v; number_right_def h (number_at l i); from_to_def 0Z (number_at l i) h; bad_is kind is_second l (i + 1Z) (j + 1Z) r
let rec (bad_entries @ total) (high : t) (l : word list) (i : t) (a : {a : t list | nums l i a}) :
    {u : unit | some_bad_entry l i (i + length a) high === (some_odd_word l i (i + length a) || not (entries_right high a))} =
  let stop = i + length a in nums_def l i a; length_def a; length_up a; some_bad_entry_def l i stop high; some_odd_word_def l i stop; entries_right_def high a;
  match a with [] -> () | v :: r -> length_up r; bad_value_def l i high; number_right_def high v; from_to_def 0Z v high; bad_entries high l (i + 1Z) r
let rec (odd_gone @ total) (l : word list) (i : t) : {u : unit | not (odd_at l i) || number_at l i = gone ()} =
  odd_at_def l i; number_at_def l i; match l with [] -> () | _ :: r -> if i <= 0Z then () else odd_gone r (i - 1Z)
let rec (bad_lines @ total) (kind : {k : t | is_section k}) (is_second : bool) (l : word list) (p : {p : t | 0Z <= p}) (f : t) (xs : {xs : line list | lines_stand l p f xs}) :
    {u : unit | some_bad_line l p f (how_many xs) kind is_second === not (lines_right kind (which is_second) xs)} =
  lines_stand_def l p f xs; lines_right_def kind (which is_second) xs; how_many_def xs; some_bad_line_def l p f (how_many xs) kind is_second;
  match xs with
  | [] -> ()
  | x :: rest ->
    let next = behind_line l p f in
    how_many_up rest; line_stands_def l p f x; behind_line_def l p f; bad_lines kind is_second l next f rest;
    some_odd_word_def l p next; some_odd_word_def l (p + 1Z) next; odd_gone l p;
    if f < 0Z then begin
      let h = highest kind is_second 0Z in highest_is kind is_second 0Z;
      match x.fields with
      | [ v ] ->
        values_right_def kind (which is_second) 0Z x.fields; values_right_def kind (which is_second) 1Z []; value_right_def h v;
        (match v with Entries e -> bad_entries h l (p + 2Z) e | _ -> some_bad_entry_def l (p + 2Z) next h; some_odd_word_def l (p + 2Z) next)
      | _ -> ()
    end else bad_is kind is_second l (p + 1Z) 0Z x.fields
let (bad_layer_is @ total) (kind : {k : t | is_section k}) (is_second : bool) (l : word list) (p : t) (f : t) (layer : {x : layer | layer_stands l p f x}) :
    {u : unit | bad_layer l p f kind is_second === not (layer_right kind (which is_second) layer)} =
  layer_stands_def l p f layer; bad_layer_def l p f kind is_second; layer_right_def kind (which is_second) layer; match layer with Absent -> () | Lines xs -> bad_lines kind is_second l (p + 2Z) f xs

(* {1 All reasons} *)

let (first_reason @ total) (l : word list) (why : {w : t | w = 0Z || (11Z <= w && w <= 14Z)})
    (t : {u : unit | (why = 0Z || wrong l why) && (why = 11Z || not (wrong l 11Z)) && (why = 11Z || why = 12Z || not (wrong l 12Z)) && (why = 11Z || why = 12Z || why = 13Z || not (wrong l 13Z)) && (why <> 0Z || not (wrong l 14Z))}) :
    {u : unit | if why = 0Z then is_accepted l else is_refused l why && not (is_accepted l)} =
  let last = if why = 0Z then 14Z else why - 1Z in
  is_refused_def l why; is_accepted_def l; none_holds_def l 11Z last; none_holds_def l 12Z last; none_holds_def l 13Z last; none_holds_def l 14Z last; none_holds_def l 15Z last;
  none_holds_def l 11Z 14Z; none_holds_def l 12Z 14Z; none_holds_def l 13Z 14Z; none_holds_def l 14Z 14Z; none_holds_def l 15Z 14Z

let (section_refused @ total) (l : word list) (s : {s : section | stands l (Section s)}) :
    {u : unit | let why = refusal (Section s) in (why = 11Z) === wrong l 11Z && (why = 11Z || (why = 12Z) === wrong l 12Z) && (why = 11Z || why = 12Z || (why = 13Z) === wrong l 13Z) && not (wrong l 14Z)} =
  let k = number_at l 0Z in let q = number_at l 4Z in
  stands_def l (Section s); refusal_def (Section s); wrong_def l 11Z; wrong_def l 12Z; wrong_def l 13Z; wrong_def l 14Z; shapes k s.n; is_section_def k;
  first_right_def k s.a; second_right_def k s.b; bad_first_def k s.a; bad_second_def k s.b; arguments_def k; from_to_def 0Z s.a 100Z; from_to_def 0Z s.b 100_000_000_000_000Z; from_to_def 0Z s.b 1_000_000_000Z; from_to_def 2000Z s.b 2100Z;
  outside_is l 6Z 1Z s.w s.asked;
  let one = first_layer l in let two = second_layer l in let f = first_shape k s.n in let g = second_shape k in
  first_layer_def l; longest_def k; large_is k l one f s.one; twice_is l (6Z + q) s.ys;
  stand_is l (6Z + q) s.ys; outside_is l (6Z + q) 2000Z 2100Z (numbers s.ys); (match s.ys with [] -> () | _ :: r -> amount_up r); words_def s.ys; twice_def s.ys; numbers_def s.ys; all_from_to_def 2000Z 2100Z (numbers s.ys);
  bad_layer_is k false l one f s.one;
  if has_second k then begin large_is k l two g s.two; bad_layer_is k true l two g s.two end else begin layer_small_def k s.two; layer_right_def k 2Z s.two end

let (refused_told @ total) (l : word list) (q : {q : question | stands l q}) : {u : unit | let why = refusal q in if why = 0Z then is_accepted l else is_refused l why && not (is_accepted l)} =
  let why = refusal q in refusal_def q;
  (match q with
   | Section s -> section_refused l s
   | Name (table, _, _) -> stands_def l q; wrong_def l 11Z; wrong_def l 12Z; wrong_def l 13Z; wrong_def l 14Z; from_to_def 1Z table 4Z
   | Landform _ -> stands_def l q; wrong_def l 11Z; wrong_def l 12Z; wrong_def l 13Z; wrong_def l 14Z
   | Reads (marks, _, _) -> stands_def l q; wrong_def l 11Z; wrong_def l 12Z; wrong_def l 13Z; wrong_def l 14Z; gone_is l 2Z marks
   | Writes (_, mark, xs, odd) -> stands_def l q; wrong_def l 11Z; wrong_def l 12Z; wrong_def l 13Z; wrong_def l 14Z; if odd then () else in_is l mark 4Z xs);
  first_reason l why ()
