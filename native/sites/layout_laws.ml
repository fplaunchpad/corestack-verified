(* Which numbers are read, where each map stands, and which pixels count: the definition and the second statement agree. *)
open Number_spec
open Pixel_spec
open Names_spec
open Question_spec
open Question_code
open Plain
open Number_laws

(* {1 The choices} *)

let (asks_told @ total) (b : bytes) (n : {n : int | 0 <= n && n <= 9 && 1 <= count b}) : {u : unit | asks b (Bigint.of_int n) = (number b 0 = n)} = asks_def b (Bigint.of_int n); number_is b 0
(* A file with this question at its front, and with all sizes. *)
let[@def] headed (b : bytes) (q : question) : bool @ ghost = ghost_ (question_of b === Some q && head q + maps q <= count b)
let (shape_told @ total) (b : bytes) (q : {q : question | headed b q}) :
    {u : unit | 1 <= count b && 1 + choices b = head q && how_many b = maps q && has_weights b = weighted q && 1 <= head q && head q <= 4 && 1 <= maps q && maps q <= 22
      && asks b 1Z = (number b 0 = 1) && asks b 2Z = (number b 0 = 2) && asks b 3Z = (number b 0 = 3) && asks b 4Z = (number b 0 = 4) && asks b 5Z = (number b 0 = 5)
      && (match q with Figures (_, _) -> number b 0 = 1 | Frequent (_, _, _) -> number b 0 = 2 | Soil (_, _) -> number b 0 = 3 | Nutrients -> number b 0 = 4 | Site _ -> number b 0 = 5)} =
  headed_def b q; question_of_def b; head_def q; maps_def q; weighted_def q; choices_def b; how_many_def b; has_weights_def b;
  asks_told b 1; asks_told b 2; asks_told b 3; asks_told b 4; asks_told b 5
(* The choices of the question, as whole numbers. *)
let (choices_told @ total) (b : bytes) (q : {q : question | headed b q}) :
    {u : unit | match q with
      | Figures (z, p) -> (whole b 1 = 0Z) = not z && p = number b 2
      | Frequent (z, t, w) -> (whole b 1 = 0Z) = not z && as_int (whole b 2) = t && 1 <= t && t <= 6 && (whole b 3 = 0Z) = w
      | Soil (d, w) -> as_int (whole b 1) = d - 4 && (whole b 1 = 0Z) = (d = 4) && 4 <= d && d <= 6 && (whole b 2 = 0Z) = w
      | Nutrients -> true
      | Site d -> as_int (whole b 1) = d - 4 && (whole b 1 = 0Z) = (d = 4) && 4 <= d && d <= 6} =
  shape_told b q; headed_def b q; question_of_def b; head_def q; maps_def q; choice_def (number b 1) 1; choice_def (number b 1) 2; choice_def (number b 2) 1; choice_def (number b 3) 1;
  if 1 < count b then number_is b 1 else (); if 2 < count b then number_is b 2 else (); if 3 < count b then number_is b 3 else ()

(* {1 Sizes and places} *)

let (size_is @ total) (b : bytes) (q : {q : question | headed b q}) (k : {k : int | 0 <= k && k < maps q}) :
    {u : unit | let n = size b q k in let v = size_at b k in (0 <= n) = Bigint.( <= ) 0Z v && (n <= 1_000_000_000) = Bigint.( <= ) v 1_000_000_000Z && (not (0 <= n && n <= 1_000_000_000) || (v = Bigint.of_int n && pixels b k = n))} =
  headed_def b q; shape_told b q; size_def b q k; size_at_def b k; pixels_def b k; number_is b (head q + k)
let (accepted_headed @ total) (b : bytes) (q : {q : question | accepted b q}) : {u : unit | headed b q} = accepted_def b q; some_question b; headed_def b q

(* The maps before [k] and those from [k] on are all of them. The sizes are known to be right. *)
let[@def] sized (b : bytes) (q : question) : bool @ ghost = ghost_ (headed b q && sizes_whole b q 0 && maps_right b q Sizes 0)
let rec (start_range @ total) (b : bytes) (q : {q : question | sized b q}) (k : {k : int | 0 <= k && k <= maps q}) : {u : unit | 1 <= start b q k && start b q k <= 26 + 2_000_000_000 * k} =
  sized_def b q; shape_told b q; start_def b q k; if 0 < k then begin start_range b q (k - 1); size_told b q (k - 1) 0 end else ()
[@@decreases let k : int = k in if 0 < k then k else 0]
let rec (behind_told @ total) (b : bytes) (q : {q : question | sized b q}) (k : {k : int | 0 <= k && k <= maps q}) :
    {u : unit | Bigint.add (Bigint.of_int (start b q k)) (behind b k) = Bigint.of_int (start b q (maps q)) && Bigint.( <= ) 0Z (behind b k)} =
  sized_def b q; shape_told b q; behind_def b k;
  if k < maps q then begin start_range b q k; start_range b q (k + 1); start_def b q (k + 1); size_told b q k 0; size_is b q k; behind_told b q (k + 1) end else ()
[@@decreases let k : int = k in let n : int = maps q in if 0 <= k && k < n then n - k else 0]
let (begins_told @ total) (b : bytes) (q : {q : question | accepted b q}) (k : {k : int | 0 <= k && k < maps q}) :
    {u : unit | let m = map_of b q k in begins b k = m.values && pixels b k = m.n && 0 <= m.n && m.n <= 1_000_000_000 && 1 <= m.values && m.values + m.n <= count b && has_weights b = (0 <= m.weights)
      && (m.weights < 0 || (m.weights = m.values + m.n && m.weights + m.n <= count b)) && sized b q && m.values <= 50_000_000_000} =
  accepted_told b q; accepted_headed b q; sized_def b q; shape_told b q;
  let e = start b q (maps q) in let at = start b q k in let next = start b q (k + 1) in
  start_range b q (maps q); start_range b q k; start_range b q (k + 1); behind_told b q k; behind_told b q (k + 1); count_def b;
  let _ : {u : unit | count b = e && next <= e} = () in
  size_told b q k 0; size_is b q k; start_def b q (k + 1); map_of_def b q k; begins_def b k;
  let v = Bigint.sub (Bigint.of_int (count b)) (behind b k) in as_int_def v; let _ : {u : unit | v = Bigint.of_int at} = () in ()

(* {1 Weights and values are in their ranges} *)

let rec (map_checked @ total) (b : bytes) (q : question) (what : check) (k : {k : int | 0 <= k && k < maps q}) (j : {j : int | 0 <= j && j <= k && maps_right b q what j}) : {u : unit | map_right b q what k} =
  maps_right_def b q what j; if j = k then () else map_checked b q what k (j + 1)
[@@decreases let k : int = k in let j : int = j in if 0 <= j && j <= k then k - j else 0]
let rec (each_weight @ total) (b : bytes) (at : int) (n : {n : int | weights_right b at n}) (i : {i : int | 0 <= i && i < n}) : {u : unit | 1 <= number b (at + i) && number b (at + i) <= 1_000_000_000_000} =
  weights_right_def b at n; if i = n - 1 then () else each_weight b at (n - 1) i
[@@decreases let n : int = n in if 0 < n then n else 0]
let rec (each_value @ total) (b : bytes) (f : figure) (at : int) (n : {n : int | values_right b f at n}) (i : {i : int | 0 <= i && i < n}) : {u : unit | value_right f (number b (at + i))} =
  values_right_def b f at n; if i = n - 1 then () else each_value b f at (n - 1) i
[@@decreases let n : int = n in if 0 < n then n else 0]

(* {1 Tables and limits} *)

let (codes_told @ total) (t : {t : int | 1 <= t && t <= 7}) (c : int) : {u : unit | in_table t c = Names_plain.has_code t (Bigint.of_int c) && in_table t c = (first_code t <= c && c <= last_code t) && 0 <= first_code t && last_code t <= 13} =
  in_table_def t c; first_code_def t; last_code_def t; Names_plain.has_code_def t (Bigint.of_int c)
(* Which table and which limits map [k] has. *)
let[@def] limits_agree (b : bytes) (q : question) (k : int) : bool =
  let c = column q k in let t = table_at b k in
  c.void = not (zero_counts b k)
  && (if t = 0 then c.low = -10_000_000_000_000 && c.high = 10_000_000_000_000 && not (coded_figure c.figure)
      else 1 <= t && t <= 7 && coded_figure c.figure && (if only_listed b then c.low = first_code t && c.high = last_code t else c.low = -1_000_000 && c.high = 1_000_000 && t <> 7))
  && (match c.figure with
      | Five p -> asks b 1Z && p = number b 2
      | Code u -> asks b 2Z && t = u && u <= 6
      | Fourteen -> asks b 4Z
      | Mean -> asks b 3Z && t = 0
      | Mean_and_share -> asks b 5Z && t = 0 && k <= 18
      | Distance -> asks b 5Z && t = 0 && 18 < k
      | Way -> asks b 5Z && t = 7
      | Water -> (asks b 3Z || asks b 5Z) && t = 3
      | Class u -> (asks b 3Z || asks b 5Z) && t = u && u <> 3 && u <= 6)
let (soil_limits @ total) (j : {j : int | 0 <= j && j <= 3}) (d : {d : int | 4 <= d && d <= 6}) (w : bool) :
    {u : unit | let c = soil_class j d w in let t = if j = 3 then d else j + 1 in c.void = (j < 3 || d <> 4) && coded_figure c.figure && c.figure === (if j = 2 then Water else Class t)
      && (if w then c.low = first_code t && c.high = last_code t else c.low = -1_000_000 && c.high = 1_000_000)} =
  soil_class_def j d w; let t = if j = 3 then d else j + 1 in let f = if j = 2 then Water else Class t in let z = j < 3 || d <> 4 in
  classes_def f z t w; any_code_def f z; coded_figure_def f
let (limits_told @ total) (b : bytes) (q : {q : question | headed b q}) (k : {k : int | 0 <= k && k < maps q}) : {u : unit | limits_agree b q k} =
  shape_told b q; choices_told b q; maps_def q; let c = column q k in
  limits_agree_def b q k; column_def q k; table_at_def b k; zero_counts_def b k; only_listed_def b; coded_figure_def c.figure;
  match q with
  | Figures (z, p) -> any_value_def (Five p) z
  | Frequent (z, t, w) -> classes_def (Code t) z t w; any_code_def (Code t) z
  | Soil (d, w) -> any_value_def Mean true; if 8 <= k then soil_limits (k - 8) d w else ()
  | Nutrients -> any_value_def Fourteen false
  | Site d ->
    any_value_def Mean_and_share false; any_value_def Mean_and_share true; any_value_def Distance false; first_code_def 7; last_code_def 7;
    if k = 14 then soil_limits 0 d true else if k = 15 then soil_limits 1 d true else if k = 16 then soil_limits 3 d true else if k = 17 then soil_limits 2 d true else ()

(* {1 A pixel} *)

let (right_told @ total) (f : figure) (n : {n : int | value_right f n}) :
    {u : unit | n = missing || (n = flat && f === Way) || ((if coded_figure f then -1_000_000 else -10_000_000_000_000) <= n && n <= (if coded_figure f then 1_000_000 else 10_000_000_000_000))} = value_right_def f n; coded_figure_def f

let (raw_value @ total) (b : bytes) (q : {q : question | accepted b q}) (k : {k : int | 0 <= k && k < maps q}) (i : {i : int | 0 <= i && i < (map_of b q k).n}) :
    {u : unit | let n = number b ((map_of b q k).values + i) in value_at b k i = Bigint.of_int n && value_right (column q k).figure n} =
  accepted_told b q; begins_told b q k; let m = map_of b q k in let c = column q k in map_of_def b q k; let p = m.values + i in let n = number b p in
  map_checked b q Values k 0; map_right_def b q Values k; each_value b c.figure m.values m.n i; right_told c.figure n; number_is b p; value_at_def b k i
let (raw_weight @ total) (b : bytes) (q : {q : question | accepted b q}) (k : {k : int | 0 <= k && k < maps q}) (i : {i : int | 0 <= i && i < (map_of b q k).n}) :
    {u : unit | let w = weight b (map_of b q k) i in weight_at b k i = Bigint.of_int w && 1 <= w && w <= 1_000_000_000_000} =
  accepted_told b q; begins_told b q k; let m = map_of b q k in map_of_def b q k; weight_at_def b k i; weight_def b m i;
  if 0 <= m.weights then begin map_checked b q Weights k 0; map_right_def b q Weights k; each_weight b m.weights m.n i; number_is b (m.weights + i) end else ()
let[@def] pixel_is (b : bytes) (q : question) (k : int) (i : int) : bool =
  let m = map_of b q k in let v = seen b m i in let n = number b (m.values + i) in let w = weight b m i in
  counts b k i = (v <> missing) && (v = missing || (v = n && value_at b k i = Bigint.of_int v && -10_000_000_000_000 <= v && v <= 10_000_000_000_000)) && Bigint.equal (value_at b k i) (flat_mark ()) = (n = flat)
  && value_at b k i = Bigint.of_int n && weight_at b k i = Bigint.of_int w && 1 <= w && w <= 1_000_000_000_000 && value_right (column q k).figure n
(* What a value [n] of map [k] says, when it is in the range of the refusals. *)
let[@def] taken (c : column) (n : int) : bool = not (n = missing || (c.void && n = 0) || n < c.low || c.high < n)
let (taken_told @ total) (b : bytes) (q : {q : question | headed b q}) (k : {k : int | 0 <= k && k < maps q}) (n : {n : int | value_right (column q k).figure n}) :
    {u : unit | let t = table_at b k in 0 <= t && t <= 7 && taken (column q k) n = (n <> missing && (zero_counts b k || n <> 0) && (t = 0 || not (only_listed b) || (1 <= t && t <= 7 && in_table t n)))
      && (not (taken (column q k) n) || (-10_000_000_000_000 <= n && n <= 10_000_000_000_000))} =
  limits_told b q k; let c = column q k in let t = table_at b k in limits_agree_def b q k; taken_def c n; right_told c.figure n; coded_figure_def c.figure; if 1 <= t && t <= 7 then codes_told t n else ()
let (pixel_told @ total) (b : bytes) (q : {q : question | accepted b q}) (k : {k : int | 0 <= k && k < maps q}) (i : {i : int | 0 <= i && i < (map_of b q k).n}) : {u : unit | pixel_is b q k i} =
  accepted_headed b q; raw_value b q k i; raw_weight b q k i; let m = map_of b q k in map_of_def b q k; let c = column q k in let n = number b (m.values + i) in let t = table_at b k in
  taken_told b q k n; right_told c.figure n; taken_def c n; seen_def b m i; counts_def b k i; no_value_def (); flat_mark_def (); if 1 <= t && t <= 7 then codes_told t n else (); pixel_is_def b q k i;
  let _ : {u : unit | Bigint.equal (value_at b k i) (flat_mark ()) = (n = flat)} = () in ()
