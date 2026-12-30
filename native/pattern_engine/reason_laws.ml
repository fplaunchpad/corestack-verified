(* Why a figure is missing, in the words of reason_plain.ml. *)
open Bigint
open Word_spec
open Cell_spec
open Rows_spec
open Grid_spec
open Marked_spec
open Pattern_spec
open Layers_spec
open Reduce_spec
open Figure_plain
open Reason_plain
open Value_laws

(* {1 Rows} *)

let rec (row_gap @ total) (l : cell list) : {u : unit | first_gap_of (single l) = first_gap_in l && first_missing l = first_gap_in l} =
  let e = single l in single_def l; first_gap_of_def e; first_gap_in_def l; first_missing_def l; match l with [] -> () | c :: more -> row_gap more; gap_of_def { x = c; y = known 1Z }; known_def 1Z; is_known_def c
let rec (gap_before @ total) (a : cell list) (b : cell list) : {u : unit | first_gap_in (before a b) = (if first_gap_in a <> 0Z then first_gap_in a else first_gap_in b)} =
  before_def a b; first_gap_in_def a; first_gap_in_def (before a b); match a with [] -> () | c :: more -> gap_before more b; is_known_def c
let rec (joined_gap @ total) (l : cell list list) : {u : unit | first_gap_in (joined l) = first_gap_among l} =
  joined_def l; first_gap_among_def l; match l with [] -> first_gap_in_def [] | r :: more -> joined_gap more; gap_before r (joined more)
let rec (beside_gap @ total) (a : cell list) (b : cell list) : {u : unit | first_gap_of (beside a b) = first_gap_beside a b} =
  let e = beside a b in beside_def a b; first_gap_of_def e; first_gap_beside_def a b; match a, b with x :: a, y :: b -> beside_gap a b; gap_of_def { x; y }; is_known_def x; is_known_def y | _ -> ()
let (pairs_gap @ total) (gaps : t) (e : pair list) : {u : unit | let r = why_pairs gaps e in r = 0Z || r = or_no_answer (first_gap_of e)} = why_pairs_def gaps e; or_no_answer_def (first_gap_of e); first_gap_of_def e; match e with [] -> () | _ :: _ -> ()

(* {1 Years over several columns} *)

let rec (one_year_gap @ total) (n : {n : t | 1Z <= n}) (l : {l : cell list list | each_has n l}) : {u : unit | first_missing (one_year l) = first_gap_of_year 1Z l && (first_gap_of_year 1Z l = 0Z) === year_known 1Z l} =
  let y = one_year l in one_year_def l; each_has_def n l; first_missing_def y; first_gap_of_year_def 1Z l; year_known_def 1Z l; match l with [] -> () | r :: more -> one_year_gap n more; many_def r; cell_number_def 1Z r; is_known_def (cell_number 1Z r)
let rec (later_year_gap @ total) (n : {n : t | 1Z <= n}) (j : {j : t | 1Z <= j}) (l : {l : cell list list | each_has n l}) : {u : unit | first_gap_of_year j (later_years l) = first_gap_of_year (j + 1Z) l} =
  let m = later_years l in later_years_def l; each_has_def n l; first_gap_of_year_def j m; first_gap_of_year_def (j + 1Z) l; match l with [] -> () | r :: more -> later_year_gap n j more; many_def r; cell_number_def (j + 1Z) r
let rec (later_years_gap @ total) (n : {n : t | 1Z <= n}) (j : {j : t | 1Z <= j}) (last : t) (l : {l : cell list list | each_has n l}) : {u : unit | first_gap_of_years (later_years l) j last = first_gap_of_years l (j + 1Z) (last + 1Z)} =
  first_gap_of_years_def (later_years l) j last; first_gap_of_years_def l (j + 1Z) (last + 1Z); if last < j then () else begin later_is n j l; later_year_gap n j l; later_years_gap n (j + 1Z) last l end
[@@decreases if last < j then 0Z else last - j + 1Z]
let rec (tests_gap @ total) (limit : t) (n : {n : t | 0Z <= n}) (l : {l : cell list list | each_has n l && not (l === [])}) : {u : unit | first_gap_in (year_tests limit n l) = first_gap_of_years l 1Z n} =
  let y = year_tests limit n l in year_tests_def limit n l; first_gap_in_def y; first_gap_of_years_def l 1Z n;
  if n <= 0Z then () else begin
    one_year_is n l; one_year_gap n l; later_years_gap n 1Z (n - 1Z) l; tests_gap limit (n - 1Z) (later_years l); let a = one_year l in sums_told a; let e = single a in let t = total_of 0Z e in total_of_def 0Z e; why_pairs_def 0Z e; answered_def (why_pairs 0Z e) true (product_sum e) 1Z;
    as_cell_def t; over_def t.lack t.top; missing_def t.lack; known_def t.top; let s = as_cell t in let b = one_if (limit <= num s) in over_def s.why b; missing_def s.why; known_def b; is_known_def (over s.why b) end
[@@decreases if n <= 0Z then 0Z else n]

(* {1 A figure of the kinds 1 to 7} *)

let (reason_given @ total) (e : exact) (r : {r : t | e.lack = 0Z || e.lack = r}) : {u : unit | has_reason (One (as_value e)) r} = as_value_def e; has_reason_def (One (as_value e)) r
let (figure_reason @ total) (q : given) (own : own) (f : {f : wanted | 1Z <= number f.kind && number f.kind <= 7Z && 0Z <= number f.gaps && number f.gaps <= 1Z && is_even own f}) : {u : unit | has_reason (figure_of q own f) (why_missing q own f)} =
  let kind = number f.kind in let gaps = number f.gaps in let k = f.columns in figure_of_def q own f; let e = single_figure q own f in single_figure_def q own f; why_missing_def q own f; is_even_def own f; Fit_laws.columns_are k;
  Fit_laws.row_in_is own.rows (first_of k); let row = row_in own.rows (column_number 1Z k) in let rows = rows_in own.rows k in Fit_laws.rows_in_is own.rows k; let r = why_missing q own f in let s = single row in
  if kind = 1Z then begin row_gap row; pairs_gap gaps s; mean_told gaps row; gaps_told gaps row; mean_of_def gaps s; answered_def (why_pairs gaps s) (0Z < y_sum s) (product_sum s) (y_sum s); reason_given e r end
  else if kind = 2Z then begin row_gap row; pairs_gap gaps s; gaps_told gaps row; trend_of_def 1Z gaps q.crit s; let v = values s in answered_def (why_pairs gaps s) (5Z <= length v) (trend_sign q.crit v) 1Z; reason_given e r end
  else if kind = 3Z then begin
    Fit_laws.row_in_is own.rows (second_of k); let b = row_in own.rows (column_number 2Z k) in let s = beside row b in beside_gap row b; pairs_gap gaps s; Fit_laws.beside_told row b; why_pairs_def gaps s; is_given_def gaps (known_beside row b) (many_beside row b);
    ratios_of_def gaps s; let q = quotients s in answered_def (why_pairs gaps s) (0Z < q.m) q.above (q.m * q.below); reason_given e r end
  else if kind = 4Z then begin let a = joined rows in let s = single a in joined_gap rows; row_gap a; pairs_gap gaps s; total_of_def gaps s; answered_def (why_pairs gaps s) true (product_sum s) 1Z; reason_given e r end
  else if kind = 5Z then begin
    Fit_laws.count_is_many row; cells_up row; rows_in_def own.rows k; let a = year_tests (number f.extra) (many row) rows in let s = single a in tests_gap (number f.extra) (many row) rows; row_gap a; pairs_gap gaps s; total_of_def gaps s; answered_def (why_pairs gaps s) true (product_sum s) 1Z; reason_given e r end
  else if kind = 6Z then (match row with [] -> () | c :: _ -> there_told c; reason_given e r)
  else begin
    Fit_laws.name_in_is own.names (first_of k); let table = number f.extra in let n = name_in own.names (column_number 1Z k) in let c = Names_spec.code_of table n in Names_spec.code_of_def table n; rated_def q.unrated table c; exactly_def (rated q.unrated table c); missing_def 4Z; is_known_def c;
    (match n with Names_spec.Unnamed w -> missing_def (number w); num_def c | Names_spec.Text _ -> ()); reason_given e r end

(* {1 The lines of a layer} *)

let rec (amounts_blank @ total) (k : t) (l : value_line list) : {u : unit | (amounts_at k l === []) === not (has_line k l) && all_same_words (Word None) (amounts_at k l) === each_blank k l} =
  amounts_at_def k l; has_line_def k l; each_blank_def k l; let none : word = Word None in all_same_words_def none (amounts_at k l);
  match l with [] -> () | x :: more -> amounts_blank k more; is_key_def k x.village; is_for_def k x.village; same_word_def none x.amount; all_same_words_def none (x.amount :: amounts_at k more)
(* A village without an amount has none for this reason. *)
let (amount_reason @ total) (values : values) (k : t) : {u : unit | let r = (amount_of values k).why in r = 0Z || r = why_no_amount values k} =
  amount_of_def values k; why_no_amount_def values k; missing_def 1Z; missing_def 2Z; missing_def 3Z; missing_def 4Z;
  match values with
  | No_layer -> ()
  | Layer l -> amounts_blank k l; let none : word = Word None in all_same_words_def none (amounts_at k l); (match amounts_at k l with [] -> () | w :: rest -> same_word_def none w; known_def (number w); (match w with Word None -> () | Word (Some _) | Odd -> ()))
let rec (bags_blank @ total) (k : t) (l : list_line list) : {u : unit | (bags_at k l === []) === not (has_list k l) && all_same_bags Blank (bags_at k l) === each_blank_list k l} =
  bags_at_def k l; has_list_def k l; each_blank_list_def k l; all_same_bags_def Blank (bags_at k l);
  match l with [] -> () | x :: more -> bags_blank k more; is_key_def k x.watershed; is_for_def k x.watershed; same_bag_def Blank x.bag; all_same_bags_def Blank (x.bag :: bags_at k more)
(* And so has a watershed without a list. *)
let (list_reason @ total) (lists : lists) (k : t) : {u : unit | match list_at lists k with Listed _ -> true | Unlisted r -> r = why_no_list lists k} =
  list_at_def lists k; why_no_list_def lists k;
  match lists with No_lists -> () | Lists l -> bags_blank k l; all_same_bags_def Blank (bags_at k l); (match bags_at k l with [] -> () | b :: _ -> same_bag_def Blank b; (match b with Blank -> () | Full _ -> ()))

(* {1 The villages of a list} *)

(* What was seen in front is known, so that a village that comes again is no first one. *)
let rec (seen_known @ total) (values : values) (v : t) (l : {l : t list | seen_in v l && not (seen_silent values l)}) : {u : unit | (amount_of values v).why = 0Z} =
  seen_in_def v l; seen_silent_def values l; match l with [] -> () | w :: more -> if v = w then () else seen_known values v more
let rec (villages_gap @ total) (values : values) (seen : {s : t list | not (seen_silent values s)}) (l : word list) : {u : unit | reason_among (amounts_of values (different seen l)) = first_village_gap values l} =
  let d = different seen l in different_def seen l; amounts_of_def values d; reason_among_def (amounts_of values d); first_village_gap_def values l;
  match l with
  | [] -> ()
  | w :: more ->
    let v = number w in number_def w; village_silent_def values w;
    if v < 1Z then villages_gap values seen more
    else if seen_in v seen then begin seen_known values v seen; villages_gap values seen more end
    else begin
      let a = amount_of values v in amount_reason values v; let e = exactly a in exactly_def a; as_value_def e; no_value_def (as_value e); seen_silent_def values (v :: seen);
      if a.why = 0Z then villages_gap values (v :: seen) more else () end
(* Without a list the figure has the reason of the list. With one, a condition that is undecided has that of the first village of the list whose amount is not known. *)
let (villages_reason @ total) (values : values) (lists : lists) (k : t) : {u : unit | match list_at lists k, village_figure values (list_at lists k) with
    | Unlisted _, Absent r -> r = why_no_list lists k | Listed e, Any v -> reason_among v = first_village_gap values e | _ -> false} =
  let x = list_at lists k in village_figure_def values x; list_reason lists k; seen_silent_def values []; match x with Unlisted _ -> () | Listed e -> villages_gap values [] e

(* {1 In a line} *)

(* Figure [f] of watershed [i] of an answered line, for the kinds 1 to 7. *)
let (reasons_told @ total) (l : word list) (a : {a : t option list | Close_laws.is_answered l a}) (x : {x : asked | is_asked l x}) (i : {i : t | 0Z <= i && i < x.w}) (f : {f : t | 1Z <= f && f <= Plain.number_at l 9Z}) :
    {u : unit | let g = wanted_number f x.q.Engine_spec.wanted_ in number g.kind = 8Z || has_reason (figure_asked x i f) (why_missing (given_of x) (own_of_it x i) g)} =
  Close_laws.one_figure l a x i f; let g = wanted_number f x.q.Engine_spec.wanted_ in if number g.kind = 8Z then () else figure_reason (given_of x) (own_of_it x i) g
let (village_reasons_told @ total) (l : word list) (a : {a : t option list | Close_laws.is_answered l a}) (x : {x : asked | is_asked l x}) (i : {i : t | 0Z <= i && i < x.w}) (f : {f : t | 1Z <= f && f <= Plain.number_at l 9Z}) :
    {u : unit | let g = wanted_number f x.q.Engine_spec.wanted_ in number g.kind <> 8Z || (let values = values_at x.q.Engine_spec.values_ (first_of g.columns) in let lists = x.q.Engine_spec.lists_ in match list_at lists (1Z + i), figure_asked x i f with
      | Unlisted _, Absent r -> r = why_no_list lists (1Z + i) | Listed e, Any v -> reason_among v = first_village_gap values e | _ -> false)} =
  Close_laws.one_figure l a x i f; own_of_it_def x i; given_of_def x; let g = wanted_number f x.q.Engine_spec.wanted_ in figure_of_def (given_of x) (own_of_it x i) g; villages_reason (values_at x.q.Engine_spec.values_ (first_of g.columns)) x.q.Engine_spec.lists_ (1Z + i)

(* {1 What no line says} *)

(* A layer of the definition is the layer of that number. *)
let rec (layer_told @ total) (l : values list) (i : t) : {u : unit | values_at l i === layer_in l i} = values_at_def l i; layer_in_def l i; match l with [] -> () | _ :: more -> layer_told more (i - 1Z)
let (first_told @ total) (l : word list) : {u : unit | first_of l = column_number 1Z l} = first_of_def l; column_number_def 1Z l
(* An amount that is known is that of each line, and there is one. One that is not known has the reason of the lines. So no layer, no line, a blank and lines that differ never count as a number. *)
let (amount_whole @ total) (values : {v : values | match v with No_layer -> true | Layer l -> no_odd l}) (k : t) :
    {u : unit | let a = amount_of values k in if a.why = 0Z then (match values with No_layer -> false | Layer l -> has_line k l && each_line k (num a) l) else a.why = why_no_amount values k} =
  amount_reason values k; amount_of_def values k; let a = amount_of values k in num_def a; missing_def 1Z; missing_def 2Z; missing_def 3Z; missing_def 4Z;
  match values with
  | No_layer -> ()
  | Layer l -> amount_told l k (num a); known_def (num a); none_of_odd k l; (match amounts_at k l with [] -> () | w :: _ -> number_def w; known_def (number w))
let (list_whole @ total) (lists : lists) (k : t) :
    {u : unit | match list_at lists k with Listed e -> (match lists with No_lists -> false | Lists l -> has_list k l && each_list k e l) | Unlisted r -> r = why_no_list lists k} =
  list_reason lists k; list_at_def lists k; match lists with No_lists -> () | Lists l -> (match list_at lists k with Listed e -> Fit_laws.list_told l k e | Unlisted _ -> ())

(* {1 The codes of names} *)

let rec (letters_same @ total) (a : t list) (b : t list) : {u : unit | Names_spec.same_letters a b === (a === b)} = Names_spec.same_letters_def a b; match a, b with _ :: a, _ :: b -> letters_same a b | _ -> ()
let (letter_same @ total) (c : t) : {u : unit | Names_spec.folded c = small_letter c} = Names_spec.folded_def c; small_letter_def c
(* The definition goes from the left with a place, and [spaced_once] from the right. *)
let rec (tidy_told @ total) (l : word list) :
    {u : unit | Names_spec.tidy 1Z l === spaced_once l && Names_spec.tidy 0Z l === made_plain l && Names_spec.tidy 2Z l === (match spaced_once l with [] -> [] | c :: more -> if c = 32Z then c :: more else 32Z :: c :: more)} =
  Names_spec.tidy_def 0Z l; Names_spec.tidy_def 1Z l; Names_spec.tidy_def 2Z l; spaced_once_def l; made_plain_def l;
  match l with [] -> () | w :: more -> tidy_told more; made_plain_def more; letter_same (number w)
let (code_told @ total) (table : t) (l : word list) : {u : unit | has_code table (made_plain l) (Names_spec.code_of table (Names_spec.Text l))} =
  let text = made_plain l in let c = Names_spec.code_of table (Names_spec.Text l) in tidy_told l; Names_spec.code_of_def table (Names_spec.Text l); has_code_def table text c; Names_spec.no_data_def (); letters_same text []; letters_same text [ 110Z; 111Z; 32Z; 100Z; 97Z; 116Z; 97Z ]; missing_def 4Z; missing_def 5Z; known_def 0Z; known_def 1Z; known_def 2Z; known_def 3Z; known_def 4Z;
  if table = 0Z then begin Names_spec.aquifers_def ();
    let t0 : Names_spec.named list = [] in Names_spec.looked_up_def text t0;
    let n0 = [ 97Z; 108Z; 108Z; 117Z; 118Z; 105Z; 97Z; 108Z ] in letters_same text n0; let t1 = { Names_spec.letters = n0; code = 1Z } :: t0 in Names_spec.looked_up_def text t1;
    let n1 = [ 97Z; 108Z; 108Z; 117Z; 118Z; 105Z; 117Z; 109Z ] in letters_same text n1; let t2 = { Names_spec.letters = n1; code = 1Z } :: t1 in Names_spec.looked_up_def text t2;
    let n2 = [ 104Z; 97Z; 114Z; 100Z; 32Z; 114Z; 111Z; 99Z; 107Z ] in letters_same text n2; let t3 = { Names_spec.letters = n2; code = 0Z } :: t2 in Names_spec.looked_up_def text t3;
    () end
  else begin Names_spec.classes_def ();
    let t0 : Names_spec.named list = [] in Names_spec.looked_up_def text t0;
    let n0 = [ 110Z; 111Z; 116Z; 32Z; 97Z; 99Z; 99Z; 101Z; 115Z; 115Z; 101Z; 100Z ] in letters_same text n0; let t1 = { Names_spec.letters = n0; code = 4Z } :: t0 in Names_spec.looked_up_def text t1;
    let n1 = [ 110Z; 111Z; 116Z; 32Z; 97Z; 115Z; 115Z; 101Z; 115Z; 115Z; 101Z; 100Z ] in letters_same text n1; let t2 = { Names_spec.letters = n1; code = 4Z } :: t1 in Names_spec.looked_up_def text t2;
    let n2 = [ 111Z; 118Z; 101Z; 114Z; 32Z; 101Z; 120Z; 112Z; 108Z; 111Z; 105Z; 116Z; 101Z; 100Z ] in letters_same text n2; let t3 = { Names_spec.letters = n2; code = 3Z } :: t2 in Names_spec.looked_up_def text t3;
    let n3 = [ 99Z; 114Z; 105Z; 116Z; 105Z; 99Z; 97Z; 108Z ] in letters_same text n3; let t4 = { Names_spec.letters = n3; code = 2Z } :: t3 in Names_spec.looked_up_def text t4;
    let n4 = [ 115Z; 101Z; 109Z; 105Z; 32Z; 99Z; 114Z; 105Z; 116Z; 105Z; 99Z; 97Z; 108Z ] in letters_same text n4; let t5 = { Names_spec.letters = n4; code = 1Z } :: t4 in Names_spec.looked_up_def text t5;
    let n5 = [ 115Z; 97Z; 102Z; 101Z ] in letters_same text n5; let t6 = { Names_spec.letters = n5; code = 0Z } :: t5 in Names_spec.looked_up_def text t6;
    () end
