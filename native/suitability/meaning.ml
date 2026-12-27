(* The definition in other words.

   Code that agrees with a wrong definition is proved all the same. So each part of the
   definition is described here a second time, in a way that does not repeat it: a label by
   the two limits around the value, a class as the nearest whole number of the score, a
   score by what each variable adds to it, the pixels of a site counted by columns, a name of
   a direction by its middle. The laws hold for every accepted input. *)
open Values
open Spec
open Laws

let constants : {u : unit | no_value = -2_000_000_000 && no_code = -1 && absent = -1 && unlisted = -1 && rain = 0 && temperature = 1 &&
    aridity = 2 && evapotranspiration = 3 && topsoil_ph = 4 && topsoil_carbon = 5 && topsoil_cec = 6 &&
    topsoil_density = 7 && subsoil_ph = 8 && subsoil_carbon = 9 && subsoil_cec = 10 && subsoil_density = 11 &&
    elevation = 12 && slope = 13 && aspect = 14 && ndvi = 15 && road = 16 && stream = 17 && settlement = 18 &&
    topsoil_texture = 0 && subsoil_texture = 1 && drainage = 2 && water = 3 && land_cover = 4 && nowhere =
    4_000_000_000_000} =
  let _no_value = no_value in let _no_code = no_code in let _absent = absent in let _unlisted = unlisted in let
  _rain = rain in let _temperature = temperature in let _aridity = aridity in let _evapotranspiration =
  evapotranspiration in let _topsoil_ph = topsoil_ph in let _topsoil_carbon = topsoil_carbon in let _topsoil_cec
  = topsoil_cec in let _topsoil_density = topsoil_density in let _subsoil_ph = subsoil_ph in let _subsoil_carbon
  = subsoil_carbon in let _subsoil_cec = subsoil_cec in let _subsoil_density = subsoil_density in let _elevation
  = elevation in let _slope = slope in let _aspect = aspect in let _ndvi = ndvi in let _road = road in let
  _stream = stream in let _settlement = settlement in let _topsoil_texture = topsoil_texture in let
  _subsoil_texture = subsoil_texture in let _drainage = drainage in let _water = water in let _land_cover =
  land_cover in let _nowhere = nowhere in ()

(* {1 A table: the piece between two limits} *)

module Limit = struct
  open Bigint
  (* [n] squared pixels of [a] cm2 against a limit in ten-thousandths of a metre. *)
  let[@def] short (n : int) (a : int) (limit : int) = of_int 10_000 * of_int n * of_int a < of_int limit * of_int limit
  let[@def] exactly (n : int) (a : int) (limit : int) = of_int 10_000 * of_int n * of_int a = of_int limit * of_int limit
end

(* The value lies before a limit, or on it when it belongs to the piece before. *)
let[@def] before (q : quantity) (limit : int) (included : bool) =
  match q with
  | Value v -> if included then v <= limit else v < limit
  | Distance (n, a) -> Limit.short n a limit || (included && Limit.exactly n a limit)
  | Nowhere -> false

let (holds_before @ total) (s : test) (far : {f : bool | limit_ok f s.limit})
    (q : {q : quantity | far || (match q with Value _ -> true | Distance (_, _) -> false | Nowhere -> true)}) :
    {u : unit | holds s q = before q s.limit s.included} =
  holds_def s q; before_def q s.limit s.included; below_def q s.limit; equal_to_def q s.limit;
  limit_ok_def far s.limit;
  match q with
  | Value _ -> () | Nowhere -> ()
  | Distance (n, a) ->
    let c = metres s.limit in
    metres_def s.limit; Exact.nearer_def n a c; Exact.equally_def n a c;
    Limit.short_def n a s.limit; Limit.exactly_def n a s.limit

(* A value before one limit is before each later one. *)
let (later @ total) (q : quantity) (a : int) (b : {b : int | a < b && (0 <= a || (match q with Value _ -> true | Distance (_, _) -> false | Nowhere -> true))})
    (i : bool) (j : bool) : {u : unit | not (before q a i) || before q b j} =
  before_def q a i; before_def q b j;
  match q with
  | Value _ -> () | Nowhere -> ()
  | Distance (n, r) ->
    Limit.short_def n r a; Limit.exactly_def n r a; Limit.short_def n r b; Limit.exactly_def n r b

(* The kind of quantity goes with the kind of table. *)
let[@def transparent] fits (far : bool) (q : quantity) =
  match q with Value _ -> not far | Distance (_, _) -> far | Nowhere -> far

(* Test [k] holds, and the one before it does not: its label is the one. [k] is the number of
   tests when none holds. The limits grow, so there is one such place. *)
let rec (piece @ total) (t : table) (far : bool) (q : {q : quantity | fits far q})
    (k : {k : int | 0 <= k && k <= Iarray.length t.tests
      && (match Vox_iarray.at t.tests k with Some s -> before q s.limit s.included | None -> true)
      && (match Vox_iarray.at t.tests (k - 1) with Some s -> not (before q s.limit s.included) | None -> true)})
    (n : {n : int | 0 <= n && n <= k && tests_ok t.tests far n}) :
    {u : unit | first_label t q n = (match Vox_iarray.at t.tests k with Some s -> s.label | None -> t.otherwise)
      && (n = k || (match Vox_iarray.at t.tests n with Some s -> not (before q s.limit s.included) | None -> true))} =
  first_label_def t q n; tests_ok_def t.tests far n;
  Vox_iarray.at_outside t.tests k; Vox_iarray.at_outside t.tests n;
  if n < Iarray.length t.tests then begin
    let s = Iarray.Refined.get t.tests n in
    Vox_iarray.at_get t.tests n; holds_before s far q; limit_ok_def far s.limit;
    if n = k then ()
    else begin
      piece t far q k (n + 1);
      if n + 1 = k then ()
      else begin
        let m = Iarray.Refined.get t.tests (n + 1) in
        Vox_iarray.at_get t.tests (n + 1); later q s.limit m.limit s.included m.included
      end
    end
  end else ()
[@@decreases let n : int = n in let k : int = k in k - n]

(* {2 The worst label}  None is larger, and one is as large. *)

let rec (worst_is_worst @ total) (t : table) (j : {j : int | 0 <= j && j < Iarray.length t.tests}) (n : {n : int | 0 <= n && n <= j}) :
    {u : unit | match Vox_iarray.at t.tests j with Some s -> s.label <= worst_test t n | None -> false} =
  worst_test_def t n; let s = Iarray.Refined.get t.tests n in
  larger_def s.label (worst_test t (n + 1)); Vox_iarray.at_get t.tests j;
  if n = j then () else worst_is_worst t j (n + 1)
[@@decreases let n : int = n in let j : int = j in j - n]

let rec (worst_place @ total) (t : table) (n : {n : int | 0 <= n && n <= Iarray.length t.tests}) :
    {j : int | t.otherwise <= worst_test t n && (match Vox_iarray.at t.tests j with
      | Some s -> s.label = worst_test t n | None -> t.otherwise = worst_test t n)} =
  worst_test_def t n;
  if n = Iarray.length t.tests then begin Vox_iarray.at_outside t.tests n; n end
  else begin
    let s = Iarray.Refined.get t.tests n in
    larger_def s.label (worst_test t (n + 1)); Vox_iarray.at_get t.tests n;
    let j = worst_place t (n + 1) in
    if s.label < worst_test t (n + 1) then j else n
  end
[@@decreases let n : int = n in Iarray.length t.tests - n]

let rec (worst_line_is_worst @ total) (t : line iarray) (j : {j : int | 0 <= j && j < Iarray.length t}) (n : {n : int | 0 <= n && n <= j}) :
    {u : unit | match Vox_iarray.at t j with Some l -> l.gives <= worst_line t n | None -> false} =
  worst_line_def t n; let l = Iarray.Refined.get t n in
  larger_def l.gives (worst_line t (n + 1)); Vox_iarray.at_get t j;
  if n = j then () else worst_line_is_worst t j (n + 1)
[@@decreases let n : int = n in let j : int = j in j - n]

let rec (worst_line_place @ total) (t : line iarray) (n : {n : int | 0 <= n && n < Iarray.length t && lines_ok t n}) :
    {j : int | match Vox_iarray.at t j with Some l -> l.gives = worst_line t n | None -> false} =
  worst_line_def t n; lines_ok_def t n; let l = Iarray.Refined.get t n in
  larger_def l.gives (worst_line t (n + 1)); Vox_iarray.at_get t n; label_ok_def l.gives;
  if n + 1 = Iarray.length t then begin worst_line_def t (n + 1); n end
  else begin
    let j = worst_line_place t (n + 1) in
    if l.gives < worst_line t (n + 1) then j else n
  end
[@@decreases let n : int = n in Iarray.length t - n]

(* {1 The label of a quantity} *)

(* What a choice gives where a table has no label. *)
let[@def transparent] stands_for (how : stand_in) (worst : int) (l : int) =
  match how with Best -> l = 1 | Worst -> l = worst | No_label -> l = -1

(* A missing value. *)
let (label_missing @ total) (p : {p : profile | profile_ok p}) (c : choices) (k : {k : int | 0 <= k && k < 19}) :
    {u : unit | match Faults.nth_table p k with
      | Some t -> stands_for c.missing (worst_test t 0) (label p c k (Value (-2_000_000_000)))
      | None -> stands_for c.missing 0 (label p c k (Value (-2_000_000_000)))} =
  let q = Value (-2_000_000_000) in
  profile_ok_def p; label_def p c k q; is_missing_def q; Faults.nth_table_def p k;
  match p with
  | Default d -> Vox_iarray.at_get d.tables k; settled_def c.missing (worst_test (Iarray.Refined.get d.tables k) 0)
  | Own _ -> settled_def c.missing 0

let[@def transparent] there (q : quantity) = match q with Value v -> v <> -2_000_000_000 | Distance (_, _) -> true | Nowhere -> true

(* The default profile: the label of the piece that the value lies in, and a choice when that
   piece has none. *)
let (label_piece @ total) (p : {p : profile | profile_ok p}) (c : choices) (k : {k : int | 0 <= k && k < 19})
    (q : {q : quantity | there q && fits (16 <= k) q})
    (t : {t : table | match Faults.nth_table p k with Some a -> a === t | None -> false})
    (j : {j : int | 0 <= j && j <= Iarray.length t.tests
      && (match Vox_iarray.at t.tests j with Some s -> before q s.limit s.included | None -> true)
      && (match Vox_iarray.at t.tests (j - 1) with Some s -> not (before q s.limit s.included) | None -> true)}) :
    {u : unit | let l = (match Vox_iarray.at t.tests j with Some s -> s.label | None -> t.otherwise) in
      if l = -1 then stands_for c.unknown (worst_test t 0) (label p c k q) else label p c k q = l} =
  Faults.table_right p k; table_ok_def t (16 <= k);
  piece t (16 <= k) q j 0;
  profile_ok_def p; label_def p c k q; is_missing_def q; Faults.nth_table_def p k;
  match p with
  | Default d -> Vox_iarray.at_get d.tables k; settled_def c.unknown (worst_test t 0)
  | Own _ -> ()

(* {2 An own profile} *)

let[@def] wants (q : quantity) (r : range) =
  match r with
  | From_to (a, b) -> not (before q a false) && before q b false
  | Below b -> before q b false
  | Above a -> not (before q a false)

let (below_before @ total) (q : quantity) (far : {f : bool | fits f q}) (limit : {l : int | limit_ok far l}) :
    {u : unit | below q limit = before q limit false} =
  let s = { limit; included = false; label = 1 } in
  holds_before s far q; holds_def s q

let (wants_right @ total) (q : quantity) (far : {f : bool | fits f q}) (r : {r : range | range_ok r far}) :
    {u : unit | in_range q r = wants q r} =
  in_range_def q r; wants_def q r; range_ok_def r far;
  match r with
  | From_to (a, b) -> below_before q far a; below_before q far b
  | Below b -> below_before q far b
  | Above a -> below_before q far a

let rec (ranges_have @ total) (r : range iarray) (q : quantity) (far : {f : bool | fits f q})
    (j : {j : int | 0 <= j && j < Iarray.length r && (match Vox_iarray.at r j with Some one -> wants q one | None -> false)})
    (n : {n : int | 0 <= n && n <= j && ranges_ok r far n}) : {u : unit | in_ranges r q n} =
  in_ranges_def r q n; ranges_ok_def r far n; let one = Iarray.Refined.get r n in
  Vox_iarray.at_get r j; wants_right q far one;
  if n = j then () else ranges_have r q far j (n + 1)
[@@decreases let n : int = n in let j : int = j in j - n]

let rec (ranges_place @ total) (r : range iarray) (q : quantity) (far : {f : bool | fits f q})
    (n : {n : int | 0 <= n && ranges_ok r far n && in_ranges r q n}) :
    {j : int | match Vox_iarray.at r j with Some one -> wants q one | None -> false} =
  in_ranges_def r q n; ranges_ok_def r far n; let one = Iarray.Refined.get r n in
  Vox_iarray.at_get r n; wants_right q far one;
  if wants q one then n else ranges_place r q far (n + 1)
[@@decreases let n : int = n in if n < Iarray.length r then Iarray.length r - n else 0]

(* 1 when the value is in a wanted range [j]. *)
let (label_wanted @ total) (p : {p : profile | profile_ok p}) (c : choices) (k : {k : int | 0 <= k && k < 19})
    (q : {q : quantity | there q && fits (16 <= k) q})
    (j : {j : int | match Faults.nth_ranges p k with
      | Some r -> (match Vox_iarray.at r j with Some one -> wants q one | None -> false) | None -> false}) :
    {u : unit | label p c k q = 1} =
  Faults.ranges_right p k; label_def p c k q; is_missing_def q; Faults.nth_ranges_def p k;
  match p with
  | Default _ -> ()
  | Own o -> profile_ok_def p; Vox_iarray.at_get o.ranges k;
    let r = Iarray.Refined.get o.ranges k in
    Vox_iarray.at_outside r j; ranges_have r q (16 <= k) j 0

(* And only then: otherwise it is 0. *)
let (label_unwanted @ total) (p : {p : profile | profile_ok p}) (c : choices) (k : {k : int | 0 <= k && k < 19})
    (q : {q : quantity | there q && fits (16 <= k) q && (match p with Own _ -> true | Default _ -> false) && label p c k q <> 0}) :
    {j : int | match Faults.nth_ranges p k with
      | Some r -> (match Vox_iarray.at r j with Some one -> wants q one | None -> false) | None -> false} =
  Faults.ranges_right p k; label_def p c k q; is_missing_def q; Faults.nth_ranges_def p k;
  match p with
  | Default _ -> 0
  | Own o -> profile_ok_def p; Vox_iarray.at_get o.ranges k;
    ranges_place (Iarray.Refined.get o.ranges k) q (16 <= k) 0

(* {1 The label of a code} *)

let (code_missing @ total) (p : {p : profile | profile_ok p}) (c : choices) (k : {k : int | 0 <= k && k < 5}) :
    {u : unit | match Faults.nth_lines p k with
      | Some t -> stands_for c.missing (worst_line t 0) (label_of_code p c k (-1))
      | None -> stands_for c.missing 0 (label_of_code p c k (-1))} =
  profile_ok_def p; label_of_code_def p c k (-1); Faults.nth_lines_def p k;
  match p with
  | Default d -> Vox_iarray.at_get d.lines k; settled_def c.missing (worst_line (Iarray.Refined.get d.lines k) 0)
  | Own _ -> settled_def c.missing 0

(* Any line with the code gives the label. *)
let rec (line_gives @ total) (t : line iarray) (c : int)
    (j : {j : int | 0 <= j && j < Iarray.length t && (match Vox_iarray.at t j with Some l -> l.code = c | None -> false)})
    (n : {n : int | 0 <= n && n <= j && lines_ok t n}) :
    {u : unit | match Vox_iarray.at t j with Some l -> code_label t c n = l.gives | None -> false} =
  code_label_def t c n; lines_ok_def t n; let l = Iarray.Refined.get t n in
  Vox_iarray.at_get t j;
  if n = j then () else begin
    line_gives t c j (n + 1);
    if l.code = c then Faults.code_at t c j (n + 1) else ()
  end
[@@decreases let n : int = n in let j : int = j in j - n]

let (code_line @ total) (p : {p : profile | profile_ok p}) (c : choices) (k : {k : int | 0 <= k && k < 5}) (v : {v : int | v <> -1})
    (j : {j : int | match Faults.nth_lines p k with
      | Some t -> (match Vox_iarray.at t j with Some l -> l.code = v | None -> false) | None -> false}) :
    {u : unit | match Faults.nth_lines p k with
      | Some t -> (match Vox_iarray.at t j with Some l -> label_of_code p c k v = l.gives | None -> false) | None -> false} =
  Faults.lines_right p k; label_of_code_def p c k v; Faults.nth_lines_def p k;
  match p with
  | Own _ -> ()
  | Default d -> profile_ok_def p; Vox_iarray.at_get d.lines k;
    let t = Iarray.Refined.get d.lines k in
    Vox_iarray.at_outside t j; line_gives t v j 0; Faults.code_at t v j 0

(* No line has the code: a choice. Otherwise here is the line. *)
let (code_unlisted @ total) (p : {p : profile | profile_ok p}) (c : choices) (k : {k : int | 0 <= k && k < 5}) (v : {v : int | v <> -1})
    (t : {t : line iarray | match Faults.nth_lines p k with Some a -> a === t | None -> false}) :
    {j : int | match Vox_iarray.at t j with
      | Some l -> l.code = v | None -> stands_for c.unknown (worst_line t 0) (label_of_code p c k v)} =
  label_of_code_def p c k v; Faults.nth_lines_def p k; settled_def c.unknown (worst_line t 0);
  match p with
  | Own _ -> 0
  | Default d -> profile_ok_def p; Vox_iarray.at_get d.lines k; Vox_iarray.at_outside t (-1);
    if code_label t v 0 = -1 then -1 else Faults.code_place t v 0

(* An own profile: 1 for a wanted code, 0 for another of the list, and a choice for the rest. *)
let (code_wanted @ total) (p : {p : profile | profile_ok p}) (c : choices) (k : {k : int | 0 <= k && k < 5}) (v : {v : int | v <> -1})
    (w : {w : int iarray | match Faults.nth_wanted p k with Some a -> a === w | None -> false}) :
    {j : int | match Vox_iarray.at w j with
      | Some a -> a = v && label_of_code p c k v = 1
      | None -> if v < Faults.first_code k || Faults.last_code k < v then stands_for c.unknown 0 (label_of_code p c k v)
        else label_of_code p c k v = 0} =
  label_of_code_def p c k v; Faults.nth_wanted_def p k; settled_def c.unknown 0; Faults.code_agrees k v;
  match p with
  | Default _ -> 0
  | Own o -> profile_ok_def p; Vox_iarray.at_get o.wanted k; Vox_iarray.at_outside w (-1);
    if among w v 0 then begin let j = Faults.among_place w v 0 in Vox_iarray.at_get w j; item_def w j; j end else -1

let (code_is_wanted @ total) (p : {p : profile | profile_ok p}) (c : choices) (k : {k : int | 0 <= k && k < 5}) (v : {v : int | v <> -1})
    (j : {j : int | match Faults.nth_wanted p k with
      | Some w -> (match Vox_iarray.at w j with Some a -> a = v | None -> false) | None -> false}) :
    {u : unit | label_of_code p c k v = 1} =
  label_of_code_def p c k v; Faults.nth_wanted_def p k;
  match p with
  | Default _ -> ()
  | Own o -> profile_ok_def p; Vox_iarray.at_get o.wanted k;
    let w = Iarray.Refined.get o.wanted k in
    Vox_iarray.at_outside w j; Vox_iarray.at_get w j; item_def w j; Faults.among_at w v j 0

(* {1 The class of three years}  A year counts when it is from 1 to 13. *)

let[@def transparent] one (b : bool) = if b then 1 else 0

(* The class of two years is the class. *)
let (two_years @ total) (tie : tie) (a : int) (b : int) (c : int)
    (v : {v : int | 1 <= v && v <= 13 && 2 <= one (a = v) + one (b = v) + one (c = v)}) : {u : unit | usual tie a b c = v} =
  usual_def tie a b c; votes_def a; votes_def b; votes_def c

let[@def transparent] counting (v : int) = 0 < v && v < 14

(* Without such a class: nothing for no year, the class of a single year, and for more the
   lowest, the latest or none. *)
let (no_two_years @ total) (tie : tie) (a : int)
    (b : {b : int | not (counting b && a = b)}) (c : {c : int | not (counting c && (c = a || c = b))}) :
    {u : unit | let k = usual tie a b c in let n = one (counting a) + one (counting b) + one (counting c) in
      if n = 0 then k = 0
      else if n = 1 then (k = a && counting a) || (k = b && counting b) || (k = c && counting c)
      else match tie with
        | Lowest -> ((k = a && counting a) || (k = b && counting b) || (k = c && counting c))
          && (not (counting a) || k <= a) && (not (counting b) || k <= b) && (not (counting c) || k <= c)
        | Latest -> if counting c then k = c else k = b
        | No_class -> k = 0} =
  usual_def tie a b c; votes_def a; votes_def b; votes_def c;
  lower_def a b; lower_def (lower a b) c; votes_def (lower a b)

(* {1 There is a piece for every value} *)

let rec (piece_of @ total) (t : table) (q : quantity)
    (n : {n : int | 0 <= n && n <= Iarray.length t.tests
      && (match Vox_iarray.at t.tests (n - 1) with Some s -> not (before q s.limit s.included) | None -> true)}) :
    {j : int | 0 <= j && j <= Iarray.length t.tests
      && (match Vox_iarray.at t.tests j with Some s -> before q s.limit s.included | None -> true)
      && (match Vox_iarray.at t.tests (j - 1) with Some s -> not (before q s.limit s.included) | None -> true)} =
  Vox_iarray.at_outside t.tests n;
  if n = Iarray.length t.tests then n
  else begin
    let s = Iarray.Refined.get t.tests n in
    Vox_iarray.at_get t.tests n;
    if before q s.limit s.included then n else piece_of t q (n + 1)
  end
[@@decreases let n : int = n in Iarray.length t.tests - n]

(* {1 The class of a score} *)

(* With [five] the class is the score in labels, rounded to the nearest whole number, a half
   up, and no less than 1 and no more than 5. *)
let (class_is_nearest @ total) (f : {f : int | 0 <= f && f <= 500_000_000}) :
    {u : unit | let c = class_of Five f in 1 <= c && c <= 5
      && (c = 1 || 1_000_000 * c - 500_000 <= f) && (c = 5 || f < 1_000_000 * c + 500_000)} =
  class_of_def Five f

(* The two others say 1 for a score on the good side of 3 labels, and of half a label. *)
let (class_is_half @ total) (f : {f : int | 0 <= f && f <= 500_000_000}) :
    {u : unit | class_of Two f = one (f + 1 <= 3 * 1_000_000) && class_of Wanted f = one (1_000_000 < f + f)} =
  class_of_def Two f; class_of_def Wanted f

(* {1 Reading the maps}  In a row and then in a map, both from 0. *)

let[@def] number_at (g : grid) (x : int) (y : int) =
  match Vox_iarray.at g y with Some r -> Vox_iarray.at r x | None -> None

let (cell_reads @ total) (g : grid) (x : int) (y : int) :
    {u : unit | cell g x y = (match number_at g x y with Some v -> v | None -> 0)} =
  cell_def g x y; number_at_def g x y; Vox_iarray.at_outside g y;
  if 0 <= y && y < Iarray.length g then begin
    let r = Iarray.Refined.get g y in
    Vox_iarray.at_get g y; item_def r x; Vox_iarray.at_outside r x;
    if 0 <= x && x < Iarray.length r then Vox_iarray.at_get r x else ()
  end else ()

let (layer_reads @ total) (g : grid iarray) (k : int) (x : int) (y : int) :
    {u : unit | layer_cell g k x y = (match Vox_iarray.at g k with
      | Some m -> (match number_at m x y with Some v -> v | None -> 0) | None -> 0)} =
  layer_cell_def g k x y; Vox_iarray.at_outside g k;
  if 0 <= k && k < Iarray.length g then begin Vox_iarray.at_get g k; cell_reads (Iarray.Refined.get g k) x y end else ()


(* {1 A label is absent only by choice} *)

let[@def transparent] none_given (how : stand_in) = match how with Best -> false | Worst -> false | No_label -> true

let (label_there @ total) (p : {p : profile | profile_ok p}) (c : choices) (k : {k : int | 0 <= k && k < 19}) (q : quantity) :
    {u : unit | label p c k q <> -1 || none_given c.missing || none_given c.unknown} =
  profile_ok_def p; label_def p c k q; Faults.table_right p k; Faults.nth_table_def p k;
  settled_def c.missing 0;
  match p with
  | Own _ -> ()
  | Default d ->
    let t = Iarray.Refined.get d.tables k in
    Vox_iarray.at_get d.tables k; table_ok_def t (16 <= k);
    settled_def c.missing (worst_test t 0); settled_def c.unknown (worst_test t 0)

let (code_there @ total) (p : {p : profile | profile_ok p}) (c : choices) (k : {k : int | 0 <= k && k < 5}) (v : int) :
    {u : unit | label_of_code p c k v <> -1 || none_given c.missing || none_given c.unknown} =
  profile_ok_def p; label_of_code_def p c k v; Faults.lines_right p k; Faults.nth_lines_def p k;
  settled_def c.missing 0; settled_def c.unknown 0;
  match p with
  | Own _ -> ()
  | Default d ->
    let t = Iarray.Refined.get d.lines k in
    Vox_iarray.at_get d.lines k; settled_def c.missing (worst_line t 0); settled_def c.unknown (worst_line t 0);
    let j = worst_line_place t 0 in
    Vox_iarray.at_outside t j;
    if 0 <= j && j < Iarray.length t then begin
      Faults.lines_at t j 0; Vox_iarray.at_get t j; label_ok_def (Iarray.Refined.get t j).gives end else ()
