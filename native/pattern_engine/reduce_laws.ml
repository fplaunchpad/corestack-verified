(* The figures of a watershed of one number: reduce_spec.ml works out of its rows and names what patterns_plain.ml says of places. *)
open Bigint
open Word_spec
open Cell_spec
open Rows_spec
open Grid_spec
open Marked_spec
open Layers_spec
open Reduce_spec
open Plain
open Rows_plain
open Names_plain
open Pattern_plain
open Lines_plain
open Patterns_plain
open Place_laws
open Rows_laws
open Grid_laws
open Names_laws
open Stand_laws

(* {1 What a watershed has}  A row in each column from place [p] on, and a name in each column of names. *)

let[@def] rec own_rows (l : word list) (w : t) (p : t) (x : cell list list) : bool @ ghost = ghost_ (match x with
  | [] -> true
  | r :: more -> stand l (p + 1Z + 2Z * (number_at l p * (w - 1Z))) r && count r = number_at l p && own_rows l w (column_end l p) more)
let[@def] rec how_many_own (x : cell list list) : t = match x with [] -> 0Z | _ :: more -> 1Z + how_many_own more
let[@def] rec own_names (l : word list) (w : t) (p : t) (x : Names_spec.name list) : bool @ ghost = ghost_ (match x with
  | [] -> true
  | n :: more -> name_here l (names_end l p (w - 1Z)) n && not (some_bad_name l (names_end l p (w - 1Z)) 1Z) && own_names l w (names_end l p (number_at l 2Z)) more)
let rec (own_row_at @ total) (l : word list) (w : t) (p : t) (x : {x : cell list list | own_rows l w p x}) (c : {c : t | 1Z <= c && c <= how_many_own x}) :
    {u : unit | let q = columns_end l p (c - 1Z) in let r = row_at x c in stand l (q + 1Z + 2Z * (number_at l q * (w - 1Z))) r && count r = number_at l q} =
  own_rows_def l w p x; how_many_own_def x; row_at_def x c; columns_end_def l p (c - 1Z); match x with [] -> () | _ :: more -> if c = 1Z then () else own_row_at l w (column_end l p) more (c - 1Z)
let rec (own_name_at @ total) (l : {l : word list | 1Z <= number_at l 2Z}) (w : {w : t | 1Z <= w}) (p : t) (x : {x : Names_spec.name list | own_names l w p x}) (c : {c : t | 1Z <= c && c <= how_many_names x}) :
    {u : unit | let q = names_end l p ((c - 1Z) * number_at l 2Z + (w - 1Z)) in 0Z <= (c - 1Z) * number_at l 2Z && name_here l q (name_at x c) && not (some_bad_name l q 1Z)} =
  let all = number_at l 2Z in own_names_def l w p x; how_many_names_def x; name_at_def x c; not_less (c - 1Z) all;
  match x with
  | [] -> ()
  | _ :: more ->
    if c = 1Z then () else begin own_name_at l w (names_end l p all) more (c - 1Z); let _ : {u : unit | (c - 1Z) * all = all + (c - 1Z - 1Z) * all} = () in not_less (c - 2Z) all; names_behind l p all ((c - 2Z) * all + (w - 1Z)) end

type here = { l : word list; w : t; rows_ : cell list list; names_ : Names_spec.name list }
let[@def] is_here (h : here) : bool @ ghost = ghost_ (
  1Z <= h.w && h.w <= number_at h.l 2Z && own_rows h.l h.w 11Z h.rows_ && how_many_own h.rows_ = number_at h.l 6Z && own_names h.l h.w (names_at h.l) h.names_ && how_many_names h.names_ = number_at h.l 7Z)
let (row_is_here @ total) (h : {h : here | is_here h}) (c : {c : t | 1Z <= c && c <= number_at h.l 6Z}) : {u : unit | let r = row_at h.rows_ c in stand h.l (row_place h.l c h.w) r && count r = years_in h.l c} =
  is_here_def h; own_row_at h.l h.w 11Z h.rows_ c; row_place_def h.l c h.w; years_in_def h.l c; column_at_def h.l c
let (name_is_here @ total) (h : {h : here | is_here h}) (c : {c : t | 1Z <= c && c <= number_at h.l 7Z}) : {u : unit | let q = name_place h.l c h.w in name_here h.l q (name_at h.names_ c) && not (some_bad_name h.l q 1Z)} =
  is_here_def h; own_name_at h.l h.w (names_at h.l) h.names_ c; name_place_def h.l c h.w

(* {1 One row, and one beside another} *)

let rec (unweighted @ total) (l : word list) (r : {r : row | r.y < 0Z}) (j : t) : {u : unit | products l r j = worths l r j && weights l r j = used_from l r j} =
  products_def l r j; worths_def l r j; weights_def l r j; used_from_def l r j; weight_def l r j; if r.n < j then () else unweighted l r (j + 1Z)
[@@decreases if r.n < j then 0Z else r.n - j + 1Z]
let (row_stands @ total) (h : {h : here | is_here h}) (c : {c : t | 1Z <= c && c <= number_at h.l 6Z}) : {u : unit | stands h.l (alone_ h.l c h.w) 1Z (single (row_at h.rows_ c)) && (alone_ h.l c h.w).y < 0Z && (alone_ h.l c h.w).n = years_in h.l c} =
  row_is_here h c; let r = alone_ h.l c h.w in alone__def h.l c h.w; x_at_def r 1Z; single_are h.l r 1Z (row_at h.rows_ c)
let rec (in_step @ total) (l : word list) (p : t) (c : {c : cell list | stand l p c}) : {u : unit | in_column l p 2Z (count c) c} =
  stand_def l p c; count_def c; in_column_def l p 2Z (count c) c; match c with [] -> () | _ :: more -> count_up more; in_step l (p + 2Z) more
(* A place in a line of a column that is read is not in front of the line. *)
let (pair_stands @ total) (h : {h : here | is_here h}) (c : {c : t | 1Z <= c && c <= number_at h.l 6Z}) (d : {d : t | 1Z <= d && d <= number_at h.l 6Z && years_in h.l d = years_in h.l c && 0Z <= row_place h.l d h.w}) :
    {u : unit | stands h.l (against h.l c d h.w) 1Z (beside (row_at h.rows_ c) (row_at h.rows_ d))} =
  row_is_here h c; row_is_here h d; let r = against h.l c d h.w in against_def h.l c d h.w; x_at_def r 1Z; y_at_def r 1Z; in_step h.l (row_place h.l c h.w) (row_at h.rows_ c); in_step h.l (row_place h.l d h.w) (row_at h.rows_ d);
  beside_is h.l r 1Z (row_at h.rows_ c) (row_at h.rows_ d)

(* {1 Sums over several columns} *)

let rec (both_sums @ total) (a : cell list) (b : cell list) :
    {u : unit | let e = single (before a b) in let x = single a in let y = single b in used_pairs e = used_pairs x + used_pairs y && first_gap_of e = or_else (first_gap_of x) (first_gap_of y) && product_sum e = product_sum x + product_sum y && 0Z <= used_pairs x} =
  before_def a b; single_def a; single_def (before a b); let x = single a in let e = single (before a b) in used_pairs_def x; used_pairs_def e; first_gap_of_def x; first_gap_of_def e; product_sum_def x; product_sum_def e; or_else_def (first_gap_of x) (first_gap_of (single b));
  one_if_def true; one_if_def false; match a with [] -> () | _ :: more -> both_sums more b; or_else_def (first_gap_of (single more)) (first_gap_of (single b))
let rec (columns_sum @ total) (h : {h : here | is_here h}) (i : t) (k : {k : word list | Latest_laws.words_stand h.l i k && Engine_spec.all_among (number_at h.l 6Z) k}) :
    {u : unit | let e = single (joined (rows_at h.rows_ k)) in let stop = i + words k in used_pairs e = known_in h.l h.w i stop && first_gap_of e = lack_in h.l h.w i stop && product_sum e = sum_in h.l h.w i stop && 0Z <= used_pairs e} =
  let stop = i + words k in Latest_laws.words_stand_def h.l i k; words_def k; Engine_spec.all_among_def (number_at h.l 6Z) k; rows_at_def h.rows_ k; let x = rows_at h.rows_ k in joined_def x; known_in_def h.l h.w i stop; lack_in_def h.l h.w i stop; sum_in_def h.l h.w i stop;
  match k with
  | [] -> single_def []; used_pairs_def []; first_gap_of_def []; product_sum_def []
  | _ :: more ->
    amount_up more; argument_is h.l i 1Z (number_at h.l 6Z); let c = number_at h.l i in row_stands h c; let r = alone_ h.l c h.w in let e = single (row_at h.rows_ c) in sums_are h.l r 1Z e; unweighted h.l r 1Z;
    columns_sum h (i + 1Z) more; both_sums (row_at h.rows_ c) (joined (rows_at h.rows_ more))
(* Why a sum is missing, when there is an entry. *)
let rec (used_up @ total) (x : pair list) : {u : unit | 0Z <= used_pairs x} = used_pairs_def x; one_if_def true; one_if_def false; match x with [] -> () | _ :: more -> used_up more
let (gaps_say @ total) (gaps : t) (e : {e : pair list | not (e === [])}) : {u : unit | why_pairs gaps e = skipping gaps (used_pairs e) (first_gap_of e) && 0Z <= used_pairs e} =
  why_pairs_def gaps e; skipping_def gaps (used_pairs e) (first_gap_of e); used_up e
let (total_says @ total) (gaps : t) (e : {e : pair list | not (e === [])}) : {u : unit | let f = total_of gaps e in f.lack = skipping gaps (used_pairs e) (first_gap_of e) && f.top = product_sum e && f.under = 1Z} =
  gaps_say gaps e; total_of_def gaps e; let why = why_pairs gaps e in answered_is why true (product_sum e) 1Z; no_answer_if_def (not true); or_else_def why 0Z

(* {1 Years over several columns}  The rows [x] of the columns [k] from year [j] on. *)

let[@def] rec from_year (h : here) (j : t) (last : t) (k : word list) (x : cell list list) : bool @ ghost = ghost_ (match k, x with
  | [], [] -> true
  | c :: k, r :: x -> stand h.l (row_place h.l (number c) h.w + 2Z * (j - 1Z)) r && count r = last - j + 1Z && from_year h j last k x
  | _ -> false)
let rec (first_year @ total) (h : {h : here | is_here h}) (last : t) (i : t) (k : {k : word list | Latest_laws.words_stand h.l i k && Engine_spec.all_among (number_at h.l 6Z) k && not (uneven h.l last i (i + words k))}) : {u : unit | from_year h 1Z last k (rows_at h.rows_ k)} =
  Latest_laws.words_stand_def h.l i k; words_def k; Engine_spec.all_among_def (number_at h.l 6Z) k; rows_at_def h.rows_ k; from_year_def h 1Z last k (rows_at h.rows_ k); uneven_def h.l last i (i + words k);
  match k with [] -> () | _ :: more -> amount_up more; argument_is h.l i 1Z (number_at h.l 6Z); row_is_here h (number_at h.l i); first_year h last (i + 1Z) more
let rec (year_is @ total) (h : here) (j : t) (last : {last : t | j <= last}) (i : t) (k : {k : word list | Latest_laws.words_stand h.l i k}) (x : {x : cell list list | from_year h j last k x}) :
    {u : unit | let c = one_year x in let stop = i + words k in first_missing c = year_lack h.l h.w j i stop && (first_missing c <> 0Z || sum c = year_sum h.l h.w j i stop) && from_year h (j + 1Z) last k (later_years x)} =
  let c = one_year x in let stop = i + words k in Latest_laws.words_stand_def h.l i k; words_def k; from_year_def h j last k x; one_year_def x; later_years_def x; from_year_def h (j + 1Z) last k (later_years x); year_lack_def h.l h.w j i stop; year_sum_def h.l h.w j i stop; first_missing_def c; sum_def c;
  match k, x with
  | _ :: more, r :: rest ->
    amount_up more; argument_is h.l i 1Z 1Z; let p = row_place h.l (number_at h.l i) h.w + 2Z * (j - 1Z) in stand_def h.l p r; count_def r; year_is h j last (i + 1Z) more rest; or_else_def (why h.l p) (year_lack h.l h.w j (i + 1Z) stop);
    (match r with [] -> () | y :: _ -> num_is h.l p y)
  | _ -> ()
let rec (one_sums @ total) (l : cell list) : {u : unit | let e = single l in first_gap_of e = first_missing l && (first_missing l <> 0Z || product_sum e = sum l)} =
  single_def l; let e = single l in first_gap_of_def e; product_sum_def e; first_missing_def l; sum_def l; match l with [] -> () | c :: rest -> one_sums rest; gap_of_def { x = c; y = known 1Z }; known_def 1Z; num_def (known 1Z)
let rec (tests_are @ total) (h : here) (limit : t) (j : t) (last : t) (i : t) (k : {k : word list | Latest_laws.words_stand h.l i k && not (k === [])}) (x : {x : cell list list | from_year h j last k x}) :
    {u : unit | let e = single (year_tests limit (last - j + 1Z) x) in let stop = i + words k in
      used_pairs e = years_known h.l h.w i stop j last && first_gap_of e = years_lack h.l h.w i stop j last && product_sum e = years_reaching h.l h.w limit i stop j last && (last < j || not (e === []))} =
  let n = last - j + 1Z in let stop = i + words k in year_tests_def limit n x; let c = year_tests limit n x in single_def c; let e = single c in used_pairs_def e; first_gap_of_def e; product_sum_def e;
  years_known_def h.l h.w i stop j last; years_lack_def h.l h.w i stop j last; years_reaching_def h.l h.w limit i stop j last;
  if last < j then () else begin
    year_is h j last i k x; let y = one_year x in one_sums y; let s = single y in single_def y; from_year_def h j last k x; one_year_def x; (match k, x with _ :: _, r :: _ -> count_def r | _ -> ());
    tests_are h limit (j + 1Z) last i k (later_years x);
    total_of_def 0Z s; why_pairs_def 0Z s; let why = why_pairs 0Z s in answered_is why true (product_sum s) 1Z; no_answer_if_def (not true); or_else_def why 0Z; as_cell_def (total_of 0Z s); let v = as_cell (total_of 0Z s) in over_def why (product_sum s); missing_def why; known_def (product_sum s); num_def v;
    let b = limit <= num v in one_if_def b; let test = over v.why (one_if b) in over_def v.why (one_if b); missing_def v.why; known_def (one_if b); num_def test; known_def 1Z; num_def (known 1Z); gap_of_def { x = test; y = known 1Z }; one_if_def true; one_if_def false;
    let lack = year_lack h.l h.w j i stop in flag_def (lack = 0Z); flag_def (lack = 0Z && limit <= year_sum h.l h.w j i stop); or_else_def lack (years_lack h.l h.w i stop (j + 1Z) last) end
[@@decreases if last < j then 0Z else last - j + 1Z]
