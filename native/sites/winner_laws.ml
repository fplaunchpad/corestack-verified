(* The most frequent class, its name, and the direction of a site: the two statements agree. *)
open Number_spec
open Pixel_spec
open Names_spec
open Question_spec
open Question_code
open Plain
open Layout_laws
open Sum_laws
open Rank_laws

(* {1 Names} *)

let rec (same_self @ total) (w : int list) : {u : unit | Names_plain.same_text w w} = Names_plain.same_text_def w w; match w with [] -> () | _ :: w -> same_self w
let (top_named @ total) (c : {c : int | 1 <= c && c <= 3}) : {u : unit | class_name 1 c === Names_plain.code_name 1 (Bigint.of_int c)} =
  class_name_def 1 c; label_def 1 (c - 1); topsoil_def (c - 1); Names_plain.code_name_def 1 (Bigint.of_int c); Names_plain.coarse_to_fine_def (Bigint.of_int c)
let (sub_named @ total) (c : {c : int | 1 <= c && c <= 13}) : {u : unit | class_name 2 c === Names_plain.code_name 2 (Bigint.of_int c)} =
  class_name_def 2 c; label_def 2 (c - 1); subsoil_def (c - 1); Names_plain.code_name_def 2 (Bigint.of_int c); Names_plain.clay_to_sand_def (Bigint.of_int c)
let (dry_named @ total) (t : {t : int | 4 <= t && t <= 6}) (c : {c : int | if t = 4 then 0 <= c && c <= 6 else 1 <= c && c <= 7}) : {u : unit | class_name t c === Names_plain.code_name t (Bigint.of_int c)} =
  class_name_def t c; let j = if t = 6 then 7 - c else if t = 4 then c else c - 1 in label_def t j; drainage_def j; let v = Bigint.of_int c in Names_plain.code_name_def t v;
  Names_plain.dry_to_wet_def (Bigint.of_int (j + 1))
let (water_told @ total) (c : {c : int | 1 <= c && c <= 7}) : {u : unit | millimetres c = Names_plain.water_of (Bigint.of_int c)} = millimetres_def c; Names_plain.water_of_def (Bigint.of_int c)

(* {1 The winner} *)

(* A pixel of a map of codes that counts has a code in the range. *)
let[@def] codes_only (b : bytes) (q : question) (k : int) : bool @ ghost = ghost_ (accepted b q && 0 <= k && k < maps q && Class_code.coded (map_of b q k))
let (code_in @ total) (b : bytes) (q : question) (k : {k : int | codes_only b q k}) (i : {i : int | 0 <= i && i < (map_of b q k).n}) :
    {u : unit | pixel_is b q k i && (seen b (map_of b q k) i = missing || (-1_000_000 <= seen b (map_of b q k) i && seen b (map_of b q k) i <= 1_000_000))} =
  codes_only_def b q k; pixel_told b q k i; let m = map_of b q k in Class_code.coded_def m; seen_def b m i
(* A code with some weight is met. *)
let rec (met_weight @ total) (b : bytes) (q : question) (k : {k : int | codes_only b q k}) (c : {c : int | c <> missing}) (i : {i : int | 0 <= i && i <= (map_of b q k).n}) :
    {u : unit | Bigint.( <= ) 0Z (total b k (With (Bigint.of_int c)) i) && met b k (Bigint.of_int c) i = Bigint.( < ) 0Z (total b k (With (Bigint.of_int c)) i)} =
  let p = With (Bigint.of_int c) in total_def b k p i; met_def b k (Bigint.of_int c) i; if 0 < i then begin code_in b q k (i - 1); pixel_is_def b q k (i - 1); adds_def b k p (i - 1); met_weight b q k c (i - 1) end else ()
[@@decreases let i : int = i in if 0 < i then i else 0]
let (weight_is @ total) (b : bytes) (q : question) (k : {k : int | codes_only b q k}) (c : {c : int | c <> missing}) : {u : unit | of_map b k (With (Bigint.of_int c)) = sum b (map_of b q k) (Of_code c) 0} =
  codes_only_def b q k; same_part_def (Of_code c) (With (Bigint.of_int c)); whole_sum b q k (Of_code c) (With (Bigint.of_int c))
let[@def] top_code (b : bytes) (q : question) (k : int) : int = heaviest b (map_of b q k) 1_000_000
let rec (leading_told @ total) (b : bytes) (q : question) (k : {k : int | codes_only b q k}) (i : {i : int | 0 <= i && i <= (map_of b q k).n}) :
    {u : unit | let c = top_code b q k in match leading b k i with None -> total b k Tally i = 0Z && not (met b k (Bigint.of_int c) i)
      | Some v -> Bigint.( < ) 0Z (total b k Tally i) && Bigint.( <= ) (-1_000_000Z) v && Bigint.( <= ) v 1_000_000Z && (not (met b k (Bigint.of_int c) i) || v = Bigint.of_int c)} =
  let m = map_of b q k in let c = top_code b q k in top_code_def b q k; leading_def b k i; total_def b k Tally i; met_def b k (Bigint.of_int c) i; codes_only_def b q k;
  if 0 < i then begin
    let j = i - 1 in leading_told b q k j; code_in b q k j; pixel_is_def b q k j; adds_def b k Tally j; grows b q k j; let w = seen b m j in
    if w = missing then () else match leading b k j with
      | None -> ()
      | Some v ->
        (match Bigint.to_int_opt v with None -> () | Some v -> 
        Class_code.heaviest_wins b m 1_000_000 v; Class_code.heaviest_wins b m 1_000_000 w; weight_is b q k c; weight_is b q k v; weight_is b q k w;
        Class_code.beats_def (sum b m (Of_code c) 0) c (sum b m (Of_code v) 0) v; Class_code.beats_def (sum b m (Of_code c) 0) c (sum b m (Of_code w) 0) w) end
  else ()
[@@decreases let i : int = i in if 0 < i then i else 0]
(* When some pixel counts, the code with the most weight is met. *)
let rec (top_met @ total) (b : bytes) (q : question) (k : {k : int | codes_only b q k}) (i : {i : int | 0 <= i && i <= (map_of b q k).n && Bigint.( < ) 0Z (total b k Tally i)}) : {u : unit | met b k (Bigint.of_int (top_code b q k)) (map_of b q k).n} =
  codes_only_def b q k; total_def b k Tally i;
  if 0 < i then begin
    let j = i - 1 in let m = map_of b q k in code_in b q k j; pixel_is_def b q k j; adds_def b k Tally j; let v = seen b m j in
    if v = missing then top_met b q k j
    else begin
      let c = top_code b q k in top_code_def b q k; let p = Bigint.of_int v in met_def b k p i; met_later b k p i m.n; begins_told b q k;
      met_weight b q k v m.n; Class_code.heaviest_wins b m 1_000_000 v; met_weight b q k c m.n; weight_is b q k v; weight_is b q k c; of_map_def b k (With p); of_map_def b k (With (Bigint.of_int c));
      Class_code.beats_def (sum b m (Of_code c) 0) c (sum b m (Of_code v) 0) v end end
  else ()
[@@decreases let i : int = i in if 0 < i then i else 0]
let (winner_told @ total) (b : bytes) (q : question) (k : {k : int | codes_only b q k}) :
    {u : unit | let c = winner b (map_of b q k) in if c = missing then leading b k (pixels b k) === None else -1_000_000 <= c && c <= 1_000_000 && leading b k (pixels b k) === Some (Bigint.of_int c)} =
  let m = map_of b q k in codes_only_def b q k; begins_told b q k; tally_told b q k; winner_def b m; leading_told b q k m.n; of_map_def b k Tally; top_code_def b q k; Class_code.heaviest_wins b m 1_000_000 0;
  if Bigint.equal (known b m) 0Z then () else begin
    top_met b q k m.n end

(* {1 The field of a class} *)

let (class_told @ total) (b : bytes) (q : question) (k : {k : int | codes_only b q k}) (f : {f : figure | (column q k).figure === f && match f with Code _ -> true | Class _ -> true | Water -> true | _ -> false}) :
    {u : unit | class_says b k (match f with Code _ -> As_code | Water -> As_water | _ -> As_name) (class_field f (winner b (map_of b q k)))} =
  codes_only_def b q k; accepted_headed b q; limits_told b q k; limits_agree_def b q k; winner_told b q k; let c = winner b (map_of b q k) in let r = class_field f c in class_field_def f c;
  class_says_def b k (match f with Code _ -> As_code | Water -> As_water | _ -> As_name) r; is_nothing_def r; let t = table_at b k in coded_figure_def f;
  if c = missing then () else begin
    codes_told t c; first_code_def t; last_code_def t;
    if in_table t c then match f with
      | Code _ -> is_number_def r (Bigint.of_int c)
      | Water -> water_told c; is_number_def r (Names_plain.water_of (Bigint.of_int c))
      | _ -> same_self (class_name t c); if t = 1 then top_named c else if t = 2 then sub_named c else dry_named t c
    else () end

(* {1 The direction} *)

let[@def] flat_map (m : map) : map = { m with low = flat; high = flat }
(* A zero is a value on the map of directions. *)
let (zero_flies @ total) (b : bytes) (q : {q : question | accepted b q}) (k : {k : int | 0 <= k && k < maps q && (column q k).figure === Way}) : {u : unit | not (map_of b q k).void} =
  accepted_headed b q; map_of_def b q k; limits_told b q k; limits_agree_def b q k; zero_counts_def b k; table_at_def b k; shape_told b q; choices_told b q
let (flat_term @ total) (b : bytes) (m : {m : map | not m.void}) (i : int) : {u : unit | term_of b (flat_map m) Pixels i = (if number b (m.values + i) = flat then 1Z else 0Z) && (flat_map m).n = m.n} =
  let z = flat_map m in flat_map_def m; term_of_def b z Pixels i; seen_def b z i; let _ : {u : unit | flat <> missing} = () in ()
let (one_flat @ total) (b : bytes) (q : {q : question | accepted b q}) (k : {k : int | 0 <= k && k < maps q && (column q k).figure === Way}) (i : {i : int | 0 <= i && i < (map_of b q k).n}) :
    {u : unit | term_of b (flat_map (map_of b q k)) Pixels i = (if Bigint.equal (value_at b k i) (flat_mark ()) then 1Z else 0Z) && (flat_map (map_of b q k)).n = (map_of b q k).n} =
  let m = map_of b q k in zero_flies b q k; flat_term b m i; pixel_told b q k i; pixel_is_def b q k i
let rec (flat_told @ total) (b : bytes) (q : question) (k : {k : int | codes_only b q k && (column q k).figure === Way}) (i : {i : int | 0 <= i && i <= (map_of b q k).n}) :
    {u : unit | let s = sum b (flat_map (map_of b q k)) Pixels i in Bigint.( <= ) 0Z s && some_flat b k (map_of b q k).n = (some_flat b k i || Bigint.( < ) 0Z s)} =
  let m = map_of b q k in let z = flat_map m in flat_map_def m; sum_def b z Pixels i; codes_only_def b q k;
  if i < m.n then begin flat_told b q k (i + 1); some_flat_def b k (i + 1); one_flat b q k i end else ()
[@@decreases let i : int = i in let n : int = (map_of b q k).n in if 0 <= i && i <= n then n - i else 0]
let (way_told @ total) (b : bytes) (q : question) (k : {k : int | codes_only b q k && (column q k).figure === Way}) : {u : unit | way_says b k (way b (map_of b q k))} =
  let m = map_of b q k in codes_only_def b q k; begins_told b q k; let f = way b m in way_def b m; way_says_def b k f; is_nothing_def f; winner_told b q k; flat_told b q k 0; some_flat_def b k 0; flat_map_def m; known_def b (flat_map m);
  let c = winner b m in is_number_def f (Bigint.of_int c); flat_word_def (); Names_plain.flat_word_def (); same_self (flat_word ())
