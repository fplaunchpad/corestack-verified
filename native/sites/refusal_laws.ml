(* The reason for a refusal is the same in both statements. *)
open Number_spec
open Pixel_spec
open Question_spec
open Question_code
open Plain
open Number_laws
open Layout_laws

(* {1 Form} *)

let rec (negative_told @ total) (b : bytes) (q : {q : question | headed b q}) (k : {k : int | 0 <= k && k <= maps q}) : {u : unit | some_negative b (maps q) = (some_negative b k || not (sizes_whole b q k))} =
  sizes_whole_def b q k; some_negative_def b (k + 1); if k < maps q then begin negative_told b q (k + 1); size_is b q k end else ()
[@@decreases let k : int = k in let n : int = maps q in if 0 <= k && k < n then n - k else 0]
(* A choice behind the end of the file is 0. In the file it is the same number in both statements when it is small. *)
let (choice_told @ total) (b : bytes) (k : {k : int | 1 <= k && k <= 3}) : {u : unit | if k < count b then
      within 0Z (whole b k) 1Z = choice (number b k) 1 && within 0Z (whole b k) 2Z = choice (number b k) 2 && within 1Z (whole b k) 6Z = (1 <= number b k && number b k <= 6) else number b k = 0} =
  choice_def (number b k) 1; choice_def (number b k) 2; if k < count b then number_is b k else number_def b k
(* The file has all sizes, when its first number is that of a question. *)
let (form_told @ total) (b : bytes) : {u : unit | (count b < 1 || not (within 1Z (whole b 0) 5Z) || count b < 1 + choices b + how_many b || bad_choice b) = (match question_of b with None -> true | Some q -> count b < head q + maps q)} =
  question_of_def b; choices_def b; how_many_def b; bad_choice_def b; choice_told b 1; choice_told b 2; choice_told b 3;
  if count b < 1 then begin (match question_of b with None -> () | Some q -> head_def q; maps_def q) end
  else begin
    number_is b 0; asks_told b 1; asks_told b 2; asks_told b 3; asks_told b 4; asks_told b 5;
    let _ : {u : unit | within 1Z (whole b 0) 5Z = (1 <= number b 0 && number b 0 <= 5)} = () in
    match question_of b with None -> () | Some q -> head_def q; maps_def q end
let (unread_told @ total) (b : bytes) : {u : unit | unread b = (match read b with None -> true | Some _ -> false)} =
  read_def b; unread_def b; form_told b;
  match question_of b with None -> () | Some q -> headed_def b q; if head q + maps q <= count b then begin shape_told b q; negative_told b q 0; some_negative_def b 0 end else ()

(* {1 Sizes and length} *)

let rec (large_told @ total) (b : bytes) (q : {q : question | headed b q}) (k : {k : int | 0 <= k && k <= maps q}) : {u : unit | some_large b (maps q) = (some_large b k || not (maps_right b q Sizes k))} =
  maps_right_def b q Sizes k; some_large_def b (k + 1); if k < maps q then begin large_told b q (k + 1); size_is b q k; map_right_def b q Sizes k; map_of_def b q k end else ()
[@@decreases let k : int = k in let n : int = maps q in if 0 <= k && k < n then n - k else 0]
let (length_told @ total) (b : bytes) (q : {q : question | sized b q}) :
    {u : unit | Bigint.equal (Bigint.of_int (Iarray.length b)) (Bigint.mul 8Z (Bigint.add (Bigint.of_int (1 + choices b + how_many b)) (behind b 0))) = (Iarray.length b = 8 * start b q (maps q))} =
  sized_def b q; shape_told b q; behind_told b q 0; start_def b q 0; start_range b q (maps q)

(* {1 Weights and values}  The file has the length of its maps. *)

let[@def] fitting (b : bytes) (q : question) : bool @ ghost = ghost_ (sized b q && Iarray.length b = 8 * start b q (maps q))
let (place_told @ total) (b : bytes) (q : {q : question | fitting b q}) (k : {k : int | 0 <= k && k < maps q}) :
    {u : unit | let m = map_of b q k in begins b k = m.values && pixels b k = m.n && 0 <= m.n && 1 <= m.values && m.values + m.n <= count b && has_weights b = (0 <= m.weights) && has_weights b = weighted q
      && (m.weights < 0 || (m.weights = m.values + m.n && m.weights + m.n <= count b)) && m.values <= 50_000_000_000 && m.n <= 1_000_000_000} =
  fitting_def b q; sized_def b q; shape_told b q;
  let e = start b q (maps q) in let at = start b q k in let next = start b q (k + 1) in
  start_range b q (maps q); start_range b q k; start_range b q (k + 1); behind_told b q k; behind_told b q (k + 1); count_def b;
  let _ : {u : unit | count b = e && next <= e} = () in
  size_told b q k 0; size_is b q k; start_def b q (k + 1); map_of_def b q k; begins_def b k;
  let v = Bigint.sub (Bigint.of_int (count b)) (behind b k) in as_int_def v; let _ : {u : unit | v = Bigint.of_int at} = () in ()
let rec (weights_told @ total) (b : bytes) (q : {q : question | fitting b q}) (k : {k : int | 0 <= k && k < maps q}) (i : {i : int | 0 <= i && i <= (map_of b q k).n}) :
    {u : unit | some_wrong b k true i = not ((map_of b q k).weights < 0 || weights_right b (map_of b q k).weights i)} =
  place_told b q k; let m = map_of b q k in some_wrong_def b k true i; weights_right_def b m.weights i;
  if 0 < i then begin let j = i - 1 in weights_told b q k j; weight_at_def b k j; if 0 <= m.weights then number_is b (m.weights + j) else () end else ()
[@@decreases let i : int = i in if 0 < i then i else 0]
let (near_told @ total) (b : bytes) (p : {p : int | 0 <= p && p < count b}) :
    {u : unit | let n = number b p in let v = whole b p in Bigint.equal v (no_value ()) = (n = missing) && within (-10_000_000_000_000Z) v 10_000_000_000_000Z = (-10_000_000_000_000 <= n && n <= 10_000_000_000_000)
      && within 0Z v 7Z = (0 <= n && n <= 7) && Bigint.equal v (flat_mark ()) = (n = flat) && within (-1_000_000Z) v 1_000_000Z = (-1_000_000 <= n && n <= 1_000_000)} =
  no_value_def (); flat_mark_def (); number_is b p; let _ : {u : unit | missing = -1_000_000_000_000_000_000 && flat = 1_000_000_000_000_000_000} = () in ()
let (kind_told @ total) (b : bytes) (q : {q : question | headed b q}) (k : {k : int | 0 <= k && k < maps q}) :
    {u : unit | let f = (column q k).figure in let t = table_at b k in (t = 0) = not (coded_figure f) && (t = 7) = (match f with Way -> true | _ -> false)} =
  let f = (column q k).figure in coded_figure_def f; limits_told b q k; limits_agree_def b q k; match f with Way -> () | _ -> ()
let (value_wrong @ total) (b : bytes) (q : {q : question | headed b q}) (k : {k : int | 0 <= k && k < maps q}) (p : {p : int | 0 <= p && p < count b}) : {u : unit | bad_value b k (whole b p) = not (value_right (column q k).figure (number b p))} =
  let f = (column q k).figure in kind_told b q k; near_told b p; value_right_def f (number b p); coded_figure_def f; bad_value_def b k (whole b p)
let rec (values_told @ total) (b : bytes) (q : {q : question | fitting b q}) (k : {k : int | 0 <= k && k < maps q}) (i : {i : int | 0 <= i && i <= (map_of b q k).n}) :
    {u : unit | some_wrong b k false i = not (values_right b (column q k).figure (map_of b q k).values i)} =
  place_told b q k; fitting_def b q; sized_def b q; let m = map_of b q k in some_wrong_def b k false i; values_right_def b (column q k).figure m.values i;
  if 0 < i then begin let j = i - 1 in values_told b q k j; value_at_def b k j; value_wrong b q k (m.values + j) end else ()
[@@decreases let i : int = i in if 0 < i then i else 0]
let rec (wrong_told @ total) (b : bytes) (q : {q : question | fitting b q}) (weights : bool) (k : {k : int | 0 <= k && k <= maps q}) :
    {u : unit | some_map b weights (maps q) = (some_map b weights k || not (maps_right b q (if weights then Weights else Values) k))} =
  let what = if weights then Weights else Values in maps_right_def b q what k; some_map_def b weights (k + 1);
  if k < maps q then begin wrong_told b q weights (k + 1); map_right_def b q what k; place_told b q k; let n = (map_of b q k).n in if weights then weights_told b q k n else values_told b q k n end else ()
[@@decreases let k : int = k in let n : int = maps q in if 0 <= k && k < n then n - k else 0]
let (percent_wrong @ total) (b : bytes) (q : {q : question | headed b q}) : {u : unit | (asks b 1Z && not (is_percent (whole b 2))) = not (percent_right q)} =
  shape_told b q; percent_right_def q; is_percent_def (whole b 2); headed_def b q; head_def q; maps_def q; choices_told b q; number_is b 2

(* {1 The reason} *)

let (reason_told @ total) (b : bytes) : {u : unit | reason b = (match read b with None -> 1Z | Some q -> Bigint.of_int (refusal b q))} =
  reason_def b; unread_told b;
  match read b with
  | None -> ()
  | Some q ->
    some_question b; headed_def b q; shape_told b q; refusal_def b q; large_told b q 0; some_large_def b 0;
    if maps_right b q Sizes 0 then begin
      sized_def b q; length_told b q; if Iarray.length b = 8 * start b q (maps q) then begin fitting_def b q; wrong_told b q true 0; wrong_told b q false 0; some_map_def b true 0; some_map_def b false 0; percent_wrong b q end else () end
    else ()
let (pixels_told @ total) (b : bytes) : {u : unit | pixels_say b (Answer_spec.pixel_fields b)} =
  let a = Answer_spec.pixel_fields b in Answer_spec.pixel_fields_def b; pixels_say_def b a; reason_told b;
  match a with
  | [] -> ()
  | f :: _ -> is_number_def f (reason b); (match read b with None -> () | Some q -> if refusal b q = 0 then begin accepted_def b q; maps_def q; Pixel_laws.maps_told b q 0 end else ())
