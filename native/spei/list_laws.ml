(* The three lists have each entry at its place, and no other list of values is right. *)
open Bigint
open Asked_spec
open Curve_of_spec
open Index_spec
open Plain
open Plain_range
open Plain_curve
open Plain_month
open Plain_index
open Pair_laws
open Sum_laws
open Index_laws

(* {1 The lists entry by entry} *)

(* The entry of the definition for the sum of [k] months that ends with month [i]. *)
let[@def] made (q : question) (k : t) (i : t) : entry = entry_of q (edges_of q) (curve_of q (i mod 12Z) (sums_of k [] q.balance)) (sum_at q.balance k i)
(* [n] of them, for the months [start + step j] from [j] on, and then [rest]. *)
let[@def] rec row (q : question) (k : t) (start : t) (step : t) (j : t) (n : t) (rest : t option list) : t option list =
  if n <= 0Z then rest else put_entry (made q k (start + step * j)) (row q k start step (j + 1Z) (n - 1Z) rest)
[@@decreases if n <= 0Z then 0Z else n]

let rec (curves_are @ total) (q : question) (k : t) (sums : t option list) (c : {c : t | 0Z <= c && c <= 12Z}) (j : {j : t | 0Z <= j && c + j < 12Z && is_needed k (c + j)}) :
    {u : unit | curve_at (curves_of q k sums c) j === curve_of q (c + j) sums} =
  curves_of_def q k sums c; curve_at_def (curves_of q k sums c) j; if j = 0Z then () else curves_are q k sums (c + 1Z) (j - 1Z)
[@@decreases j]
(* What the definition has for a month that is shown. *)
let (made_is @ total) (q : question) (k : {k : t | is_span k}) (n : t) (i : {i : t | 0Z <= i && is_shown k n i}) :
    {u : unit | entry_of q (edges_of q) (curve_at (curves_of q k (sums_of k [] q.balance) 0Z) (i mod 12Z)) (sum_at q.balance k i) === made q k i} =
  is_span_def k; is_shown_def k n i; is_needed_def k (i mod 12Z); made_def q k i; let _ : {u : unit | (i mod 12Z) mod 3Z = i mod 3Z} = () in curves_are q k (sums_of k [] q.balance) 0Z (i mod 12Z)

(* The first entry that is not before month [i], and how many there are in all. *)
let[@def] entry_from (k : t) (i : t) : t = if k = 1Z then i else if k = 3Z then i / 3Z else if i < 6Z then 0Z else (i - 6Z) / 12Z
let[@def] entries (k : t) (y : t) : t = if k = 1Z then 12Z * y else if k = 3Z then 4Z * y else y
let[@def] start_of (k : t) : t = if k = 1Z then 0Z else if k = 3Z then 2Z else 17Z
let[@def] step_of (k : t) : t = if k = 1Z then 1Z else if k = 3Z then 3Z else 12Z
let (entry_moves @ total) (k : {k : t | is_span k}) (y : {y : t | 1Z <= y}) (i : {i : t | 0Z <= i && i < 12Z * y + 6Z}) :
    {u : unit | if is_shown k (12Z * y + 6Z) i then start_of k + step_of k * entry_from k i = i && entry_from k (i + 1Z) = entry_from k i + 1Z && entry_from k i < entries k y
      else entry_from k (i + 1Z) = entry_from k i || (entries k y <= entry_from k i && entry_from k i <= entry_from k (i + 1Z))} =
  is_span_def k; is_shown_def k (12Z * y + 6Z) i; start_of_def k; step_of_def k; entry_from_def k i; entry_from_def k (i + 1Z); entries_def k y;
  if k = 1Z then () else if k = 3Z then (let _ : {u : unit | i = 3Z * (i / 3Z) + i mod 3Z && 0Z <= i mod 3Z && i mod 3Z < 3Z} = () in ())
  else let _ : {u : unit | i = 12Z * (i / 12Z) + i mod 12Z && 0Z <= i mod 12Z && i mod 12Z < 12Z} = () in ()
let rec (row_is @ total) (q : question) (k : {k : t | is_span k}) (y : {y : t | 1Z <= y && amount_of q.balance = 12Z * y + 6Z}) (i : {i : t | 0Z <= i && i <= 12Z * y + 6Z})
    (s : {s : t option list | sums_told q.balance k i s}) (rest : t option list) :
    {u : unit | entries_of q (edges_of q) (curves_of q k (sums_of k [] q.balance) 0Z) k (12Z * y + 6Z) i s rest === row q k (start_of k) (step_of k) (entry_from k i) (entries k y - entry_from k i) rest} =
  let j = entry_from k i in let n = entries k y in
  entries_of_def q (edges_of q) (curves_of q k (sums_of k [] q.balance) 0Z) k (12Z * y + 6Z) i s rest; sums_told_def q.balance k i s; row_def q k (start_of k) (step_of k) j (n - j) rest;
  match s with
  | [] -> is_span_def k; entry_from_def k i; entries_def k y
  | v :: r ->
    entry_moves k y i; row_is q k y (i + 1Z) r rest; same_is v (sum_at q.balance k i); row_def q k (start_of k) (step_of k) (entry_from k (i + 1Z)) (n - entry_from k (i + 1Z)) rest;
    if is_shown k (12Z * y + 6Z) i then made_is q k (12Z * y + 6Z) i else ()
let (list_is @ total) (q : question) (k : {k : t | is_span k}) (y : {y : t | 1Z <= y && amount_of q.balance = 12Z * y + 6Z}) (rest : t option list) :
    {u : unit | list_of q (edges_of q) k rest === row q k (start_of k) (step_of k) 0Z (entries k y) rest} =
  list_of_def q (edges_of q) k rest; all_sums_are q.balance k; many_is q.balance; row_is q k y 0Z (sums_of k [] q.balance) rest; is_span_def k; entry_from_def k 0Z

(* {1 Places} *)

let rec (values_up @ total) (a : t option list) : {u : unit | 0Z <= size a} = size_def a; match a with [] -> () | _ :: r -> values_up r
let (four_places @ total) (e : entry) (rest : t option list) (p : {p : t | 0Z <= p}) :
    {u : unit | let a = put_entry e rest in out a 0Z === e.index && out a 1Z === Some e.why && out a 2Z === Some e.cut && out a 3Z === Some e.known && out a (p + 4Z) === out rest p && size a = size rest + 4Z} =
  let d = [ Some e.known ] in let _ = d in
  put_entry_def e rest; let a3 = Some e.known :: rest in let a2 = Some e.cut :: a3 in let a1 = Some e.why :: a2 in let a = e.index :: a1 in
  size_def a; size_def a1; size_def a2; size_def a3; out_def a 0Z; out_def a 1Z; out_def a1 0Z; out_def a 2Z; out_def a1 1Z; out_def a2 0Z; out_def a 3Z; out_def a1 2Z; out_def a2 1Z; out_def a3 0Z;
  out_def a (p + 4Z); out_def a1 (p + 3Z); out_def a2 (p + 2Z); out_def a3 (p + 1Z)
let rec (row_places @ total) (q : question) (k : t) (start : t) (step : t) (j : t) (n : {n : t | 0Z <= n}) (rest : t option list) (p : {p : t | 0Z <= p}) :
    {u : unit | out (row q k start step j n rest) (4Z * n + p) === out rest p && size (row q k start step j n rest) = 4Z * n + size rest} =
  row_def q k start step j n rest; if n = 0Z then () else begin row_places q k start step (j + 1Z) (n - 1Z) rest p; four_places (made q k (start + step * j)) (row q k start step (j + 1Z) (n - 1Z) rest) (4Z * (n - 1Z) + p) end
[@@decreases n]
let rec (row_entry @ total) (q : question) (k : t) (start : t) (step : t) (j : t) (n : t) (rest : t option list) (h : {h : t | 0Z <= h && h < n}) :
    {u : unit | let a = row q k start step j n rest in let e = made q k (start + step * (j + h)) in out a (4Z * h) === e.index && out a (4Z * h + 1Z) === Some e.why && out a (4Z * h + 2Z) === Some e.cut && out a (4Z * h + 3Z) === Some e.known} =
  row_def q k start step j n rest; let e = made q k (start + step * j) in let r = row q k start step (j + 1Z) (n - 1Z) rest in
  if h = 0Z then four_places e r 0Z
  else begin row_entry q k start step (j + 1Z) (n - 1Z) rest (h - 1Z); four_places e r (4Z * (h - 1Z)); four_places e r (4Z * (h - 1Z) + 1Z); four_places e r (4Z * (h - 1Z) + 2Z); four_places e r (4Z * (h - 1Z) + 3Z) end
[@@decreases n]

(* An answer [a] that has a row from place [o] on has the right entries there. *)
let rec (row_right @ total) (q : {q : question | is_sound q}) (k : {k : t | is_span k}) (start : {s : t | 0Z <= s}) (step : {s : t | 0Z <= s}) (n : t) (rest : t option list) (a : t option list) (o : t)
    (there : (p : {p : t | 0Z <= p}) -> {u : unit | out a (o + p) === out (row q k start step 0Z n rest) p}) (h : {h : t | h <= n}) : {u : unit | all_entries q a o k start step h} =
  all_entries_def q a o k start step h;
  if h <= 0Z then () else begin
    row_right q k start step n rest a o there (h - 1Z);
    let g = h - 1Z in let i = start + step * g in let e = made q k i in let p = o + 4Z * g in
    row_entry q k start step 0Z n rest g; there (4Z * g); there (4Z * g + 1Z); there (4Z * g + 2Z); there (4Z * g + 3Z);
    made_def q k i; curve_is q k (i mod 12Z); entry_is q k i (curve_of q (i mod 12Z) (sums_of k [] q.balance)); entry_right_def q k i e; (match e.index with Some z -> indexed_def q k i z e.cut | None -> ());
    is_entry_def q a p k i; gives_def a (p + 1Z) (reason q k i); gives_def a (p + 3Z) (amount_of (reference q k (i mod 12Z))); gives_def a (p + 2Z) 0Z; is_none_def a p; is_none_def a (p + 2Z); value_def a p; value_def a (p + 2Z) end
[@@decreases if h < 0Z then 0Z else h]

let (figures_right @ total) (q : {q : question | is_sound q}) : {u : unit | says q (Some 0Z :: figures q)} =
  let y = years q in let a = Some 0Z :: figures q in
  is_sound_def q; figures_def q; says_def q a; is_span_def 1Z; is_span_def 3Z; is_span_def 12Z; list_is q 12Z y []; let last = list_of q (edges_of q) 12Z [] in list_is q 3Z y last; let rest = list_of q (edges_of q) 3Z last in list_is q 1Z y rest;
  start_of_def 1Z; start_of_def 3Z; start_of_def 12Z; step_of_def 1Z; step_of_def 3Z; step_of_def 12Z; entries_def 1Z y; entries_def 3Z y; entries_def 12Z y;
  row_places q 1Z 0Z 1Z 0Z (12Z * y) rest 0Z; row_places q 3Z 2Z 3Z 0Z (4Z * y) last 0Z; row_places q 12Z 17Z 12Z 0Z y [] 0Z; size_def a; size_def ([] : t option list);
  row_right q 1Z 0Z 1Z (12Z * y) rest a 1Z (fun p -> out_def a (1Z + p)) (12Z * y);
  row_right q 3Z 2Z 3Z (4Z * y) last a (1Z + 48Z * y) (fun p -> out_def a (1Z + 48Z * y + p); row_places q 1Z 0Z 1Z 0Z (12Z * y) rest p) (4Z * y);
  row_right q 12Z 17Z 12Z y [] a (1Z + 64Z * y) (fun p -> out_def a (1Z + 64Z * y + p); row_places q 1Z 0Z 1Z 0Z (12Z * y) rest (16Z * y + p); row_places q 3Z 2Z 3Z 0Z (4Z * y) last p) y

(* {1 One answer} *)

let (entry_one @ total) (q : {q : question | is_sound q}) (k : t) (i : t) (o : t) (a : {a : t option list | is_entry q a o k i}) (b : {b : t option list | is_entry q b o k i}) (h : {h : t | 0Z <= h && h < 4Z}) : {u : unit | out a (o + h) === out b (o + h)} =
  let why = reason q k i in let m = amount_of (reference q k (i mod 12Z)) in
  is_sound_def q; is_entry_def q a o k i; is_entry_def q b o k i; gives_def a (o + 1Z) why; gives_def b (o + 1Z) why; gives_def a (o + 3Z) m; gives_def b (o + 3Z) m; gives_def a (o + 2Z) 0Z; gives_def b (o + 2Z) 0Z;
  is_none_def a o; is_none_def b o; is_none_def a (o + 2Z); is_none_def b (o + 2Z); value_def a o; value_def b o; value_def a (o + 2Z); value_def b (o + 2Z);
  (if why = 0Z then index_one q.scale.a q.scale.b q.far (reference q k (i mod 12Z)) (run q.balance i k) (value a o) (value a (o + 2Z)) (value b o) (value b (o + 2Z)) else ());
  if h = 0Z then () else if h = 1Z then () else if h = 2Z then () else ()
let rec (entry_at @ total) (q : question) (a : t option list) (o : t) (k : t) (start : t) (step : t) (n : {n : t | all_entries q a o k start step n}) (j : {j : t | 0Z <= j && j < n}) : {u : unit | is_entry q a (o + 4Z * j) k (start + step * j)} =
  all_entries_def q a o k start step n; if j = n - 1Z then () else entry_at q a o k start step (n - 1Z) j
[@@decreases n]
let (row_one @ total) (q : {q : question | is_sound q}) (o : t) (k : t) (start : t) (step : t) (n : t) (a : {a : t option list | all_entries q a o k start step n}) (b : {b : t option list | all_entries q b o k start step n})
    (p : {p : t | o <= p && p < o + 4Z * n}) : {u : unit | out a p === out b p} =
  let j = (p - o) / 4Z in let h = (p - o) mod 4Z in let _ : {u : unit | p - o = 4Z * j + h && 0Z <= h && h < 4Z} = () in
  entry_at q a o k start step n j; entry_at q b o k start step n j; entry_one q k (start + step * j) (o + 4Z * j) a b h
let rec (same_values @ total) (a : t option list) (b : {b : t option list | size a = size b}) (there : (p : {p : t | 0Z <= p && p < size a}) -> {u : unit | out a p === out b p}) : {u : unit | a === b} =
  size_def a; size_def b;
  match a with
  | [] -> (match b with [] -> () | _ :: s -> values_up s)
  | v :: r -> values_up r; (match b with [] -> () | w :: s -> there 0Z; out_def a 0Z; out_def b 0Z; same_values r s (fun p -> there (p + 1Z); out_def a (p + 1Z); out_def b (p + 1Z)))
let (figures_one @ total) (q : {q : question | is_sound q}) (a : {a : t option list | gives a 0Z 0Z && says q a}) (b : {b : t option list | gives b 0Z 0Z && says q b}) : {u : unit | a === b} =
  let y = years q in is_sound_def q; says_def q a; says_def q b; gives_def a 0Z 0Z; gives_def b 0Z 0Z;
  same_values a b (fun p ->
    if p = 0Z then () else if p < 1Z + 48Z * y then row_one q 1Z 1Z 0Z 1Z (12Z * y) a b p else if p < 1Z + 64Z * y then row_one q (1Z + 48Z * y) 3Z 2Z 3Z (4Z * y) a b p else row_one q (1Z + 64Z * y) 12Z 17Z 12Z y a b p)
