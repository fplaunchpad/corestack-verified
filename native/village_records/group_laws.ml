(* Section 6: the answer of the definition is right by plain.ml. The rows [xs] stand from place [i] on, and [records] is the second table. *)
open Bigint
open Cell_spec
open Rule_spec
open Question_spec
open Plain
open Place_laws
open Refusal_laws
open Cell_laws

(* {1 The places of a group} *)

(* What the records have for each row from place [i] on that is a place of group [g], of [m] rows. *)
let[@def] rec places (l : word list) (g : t) (records : layer) (i : t) (m : t) : look list =
  if m <= 0Z then [] else if is_place l g i then look records 4Z (number_at l i) :: places l g records (i + 2Z) (m - 1Z) else places l g records (i + 2Z) (m - 1Z)
[@@decreases if m < 0Z then 0Z else m]
let (row_is @ total) (l : word list) (i : t) (x : line) (r : {r : line list | lines_stand l i 1Z (x :: r)}) :
    {u : unit | x.key = number_at l i && group_of x = number_at l (i + 1Z) && lines_stand l (i + 2Z) 1Z r && behind_line l i 1Z = i + 2Z && 0Z <= i} =
  lines_stand_def l i 1Z (x :: r); line_stands_def l i 1Z x; first_field_def i 1Z; field_at l (i + 1Z) x.fields 0Z; group_of_def x
(* [known_] says for each number that it is among the places in front exactly when an earlier row of the group has it. *)
let rec (places_are @ total) (l : word list) (g : t) (records : layer) (i : {i : t | 7Z <= i}) (xs : {xs : line list | lines_stand l i 1Z xs}) (seen : t list) (known_ : (w : t) -> {u : unit | w <= 0Z || is_in w seen === earlier l w g i}) :
    {u : unit | looks records 4Z (places_of (number_at l 1Z) seen (villages_of g xs)) === places l g records i (how_many xs)} =
  let each = number_at l 1Z in let v = villages_of g xs in
  how_many_def xs; many_up xs; villages_of_def g xs; places_of_def each seen v; places_def l g records i (how_many xs); looks_def records 4Z (places_of each seen v);
  match xs with
  | [] -> ()
  | x :: r ->
    many_up r; row_is l i x r; is_place_def l g i; known_ x.key;
    if group_of x = g then begin
      let more = if each <> 1Z && 1Z <= x.key && is_in x.key seen then seen else x.key :: seen in
      places_are l g records (i + 2Z) r more (fun w -> known_ w; is_in_def w (x.key :: seen); earlier_def l w g (i + 2Z)) end
    else places_are l g records (i + 2Z) r seen (fun w -> known_ w; earlier_def l w g (i + 2Z))
let rec (rows_of_group @ total) (l : word list) (g : t) (i : t) (xs : {xs : line list | lines_stand l i 1Z xs}) : {u : unit | length (villages_of g xs) = added l g 1Z i (i + 2Z * how_many xs)} =
  how_many_def xs; many_up xs; villages_of_def g xs; length_def (villages_of g xs); added_def l g 1Z i (i + 2Z * how_many xs); match xs with [] -> () | x :: r -> many_up r; row_is l i x r; share_def l g 1Z i; rows_of_group l g (i + 2Z) r

(* {1 What the places add} *)

let[@def] measures (weigh : t) (c : look list) : figure list = if weigh = 1Z then products c else column 1Z c
let (facts_are @ total) (l : word list) (records : {x : layer | layer_stands l (second l) 4Z x}) (i : t) :
    {u : unit | let v = facts l i in let x = look records 4Z (number_at l i) in x.state_ = match_ v && is_cell v 0Z (at x.cells 0Z) && is_cell v 1Z (at x.cells 1Z) && is_cell v 2Z (at x.cells 2Z) && is_cell v 3Z (at x.cells 3Z)} =
  let v = facts l i in facts_def l i; kept_even v records; look_told v 4Z records; let x = look records 4Z (number_at l i) in is_look_def v 4Z x; let c = x.cells in at_told v 0Z c 0Z; at_told v 0Z c 1Z; at_told v 0Z c 2Z; at_told v 0Z c 3Z

(* The figure of [measures] of one place. *)
let[@def] measure (weigh : t) (x : look) : figure = if weigh = 1Z then product (at x.cells 1Z) (at x.cells 2Z) else at x.cells 1Z
let (measure_is @ total) (l : word list) (records : {x : layer | layer_stands l (second l) 4Z x}) (i : t) :
    {u : unit | let f = measure (number_at l 3Z) (look records 4Z (number_at l i)) in f.why = why_place l 2Z i && (f.why <> 0Z || f.v = adds l 2Z i)} =
  let x = look records 4Z (number_at l i) in let v = facts l i in facts_are l records i; is_cell_def v 1Z (at x.cells 1Z); is_cell_def v 2Z (at x.cells 2Z); why_place_def l 2Z i; adds_def l 2Z i; measure_def (number_at l 3Z) x;
  let a = at x.cells 1Z in let b = at x.cells 2Z in product_def a b; missing_def a.why; missing_def b.why; known_def (a.v * b.v)
let (measures_step @ total) (weigh : t) (c : look list) : {u : unit | measures weigh c === (match c with [] -> [] | x :: r -> measure weigh x :: measures weigh r)} =
  measures_def weigh c; products_def c; column_def 1Z c; match c with [] -> () | x :: r -> measures_def weigh r; measure_def weigh x

let rec (matched_are @ total) (l : word list) (g : t) (records : {x : layer | layer_stands l (second l) 4Z x}) (i : t) (m : {m : t | 0Z <= m}) :
    {u : unit | let c = places l g records i m in let stop = i + 2Z * m in rows c = added l g 2Z i stop && matched c = added l g 3Z i stop} =
  let c = places l g records i m in let stop = i + 2Z * m in places_def l g records i m; rows_def c; matched_def c; added_def l g 2Z i stop; added_def l g 3Z i stop;
  if m = 0Z then () else begin share_def l g 2Z i; share_def l g 3Z i; facts_are l records i; one_if_def ((look records 4Z (number_at l i)).state_ = 0Z); matched_are l g records (i + 2Z) (m - 1Z) end
[@@decreases m]
let rec (animals_are @ total) (l : word list) (g : t) (records : {x : layer | layer_stands l (second l) 4Z x}) (i : t) (m : {m : t | 0Z <= m}) :
    {u : unit | let c = column 0Z (places l g records i m) in let stop = i + 2Z * m in
      count c = rows (places l g records i m) && knowns c = added l g 4Z i stop && known_sum c = added l g 5Z i stop && first_missing c = first_gap l g 1Z i stop && 0Z <= knowns c && knowns c <= count c && (knowns c = count c) === (first_missing c = 0Z)} =
  let p = places l g records i m in let c = column 0Z p in let stop = i + 2Z * m in
  places_def l g records i m; rows_def p; column_def 0Z p; count_def c; knowns_def c; known_sum_def c; first_missing_def c; added_def l g 4Z i stop; added_def l g 5Z i stop; first_gap_def l g 1Z i stop;
  if m = 0Z then () else begin
    share_def l g 4Z i; share_def l g 5Z i; facts_are l records i; let f = at (look records 4Z (number_at l i)).cells 0Z in is_cell_def (facts l i) 0Z f; one_if_def (f.why = 0Z); why_place_def l 1Z i; adds_def l 1Z i; animals_are l g records (i + 2Z) (m - 1Z) end
[@@decreases m]
let rec (measures_are @ total) (l : word list) (g : t) (records : {x : layer | layer_stands l (second l) 4Z x}) (i : t) (m : {m : t | 0Z <= m}) :
    {u : unit | let c = measures (number_at l 3Z) (places l g records i m) in let stop = i + 2Z * m in
      count c = rows (places l g records i m) && knowns c = added l g 6Z i stop && known_sum c = added l g 7Z i stop && first_missing c = first_gap l g 2Z i stop && 0Z <= knowns c && knowns c <= count c && (knowns c = count c) === (first_missing c = 0Z)} =
  let p = places l g records i m in let c = measures (number_at l 3Z) p in let stop = i + 2Z * m in
  places_def l g records i m; rows_def p; measures_step (number_at l 3Z) p; count_def c; knowns_def c; known_sum_def c; first_missing_def c; added_def l g 6Z i stop; added_def l g 7Z i stop; first_gap_def l g 2Z i stop;
  if m = 0Z then () else begin share_def l g 6Z i; share_def l g 7Z i; measure_is l records i; one_if_def ((measure (number_at l 3Z) (look records 4Z (number_at l i))).why = 0Z); measures_are l g records (i + 2Z) (m - 1Z) end
[@@decreases m]
let rec (classes_are @ total) (l : word list) (g : t) (records : {x : layer | layer_stands l (second l) 4Z x}) (i : t) (m : {m : t | 0Z <= m}) :
    {u : unit | let c = column 3Z (places l g records i m) in let stop = i + 2Z * m in
      in_class 1Z c = added l g 9Z i stop && in_class 2Z c = added l g 10Z i stop && in_class 3Z c = added l g 11Z i stop && count c - knowns c = added l g 12Z i stop} =
  let p = places l g records i m in let c = column 3Z p in let stop = i + 2Z * m in
  places_def l g records i m; column_def 3Z p; count_def c; knowns_def c; in_class_def 1Z c; in_class_def 2Z c; in_class_def 3Z c; added_def l g 9Z i stop; added_def l g 10Z i stop; added_def l g 11Z i stop; added_def l g 12Z i stop;
  if m = 0Z then () else begin
    share_def l g 9Z i; share_def l g 10Z i; share_def l g 11Z i; share_def l g 12Z i; facts_are l records i; let f = at (look records 4Z (number_at l i)).cells 3Z in is_cell_def (facts l i) 3Z f;
    one_if_def (f.why = 0Z); one_if_def (f.why = 0Z && f.v = 1Z); one_if_def (f.why = 0Z && f.v = 2Z); one_if_def (f.why = 0Z && f.v = 3Z); classes_are l g records (i + 2Z) (m - 1Z) end
[@@decreases m]

(* {2 The people}  They are not below 0, so what the mean is divided by is not. *)

let[@def] records_fine (records : layer) : bool = lines_right 6Z 2Z (lines_in records) && all_with 4Z (lines_in records)
let (people_up @ total) (records : {x : layer | records_fine x}) (key : t) : {u : unit | let c = cell records key 2Z in c.why <> 0Z || 0Z <= c.v} =
  records_fine_def records; Heart_laws.is_fine_def 6Z 2Z 4Z records; Heart_laws.cell_right 6Z 2Z 4Z records key 2Z; Heart_laws.cell_honest records key 2Z; let c = cell records key 2Z in Heart_laws.honest_def c; field_span_def 6Z 2Z 2Z; let s = field_span 6Z 2Z 2Z in fits_def s c.v; from_to_def 0Z c.v 100_000_000Z
let (third_cell @ total) (records : layer) (key : t) : {u : unit | at (look records 4Z key).cells 2Z === cell records key 2Z} =
  look_def records 4Z key; row_def records key 0Z 4Z; row_def records key 1Z 4Z; row_def records key 2Z 4Z;
  at_def (row records key 0Z 4Z) 2Z; at_def (row records key 1Z 4Z) 1Z; at_def (row records key 2Z 4Z) 0Z
let[@def] divisor (weigh : t) (c : look list) : t = if weigh = 1Z then weights c else knowns (column 1Z c)
let rec (divisors_are @ total) (l : word list) (g : t) (records : {x : layer | layer_stands l (second l) 4Z x && records_fine x}) (i : t) (m : {m : t | 0Z <= m}) :
    {u : unit | let d = divisor (number_at l 3Z) (places l g records i m) in d = added l g 8Z i (i + 2Z * m) && 0Z <= d} =
  let p = places l g records i m in let weigh = number_at l 3Z in
  places_def l g records i m; divisor_def weigh p; weights_def p; column_def 1Z p; knowns_def (column 1Z p); added_def l g 8Z i (i + 2Z * m);
  if m = 0Z then () else begin
    share_def l g 8Z i; let v = facts l i in facts_are l records i; let c = (look records 4Z (number_at l i)).cells in is_cell_def v 1Z (at c 1Z); is_cell_def v 2Z (at c 2Z); why_place_def l 2Z i; third_cell records (number_at l i); people_up records (number_at l i);
    one_if_def ((at c 1Z).why = 0Z); divisor_def weigh (places l g records (i + 2Z) (m - 1Z)); divisors_are l g records (i + 2Z) (m - 1Z) end
[@@decreases m]

(* {1 The numbers of a group} *)

let (gaps_are @ total) (gaps : t) (c : {c : figure list | 0Z <= knowns c && knowns c <= count c && (knowns c = count c) === (first_missing c = 0Z)}) :
    {u : unit | gap_reason gaps c = why_gaps gaps (count c) (knowns c) (first_missing c) && (gap_reason gaps c <> 0Z || 1Z <= knowns c)} = gap_reason_def gaps c
let (mean_told @ total) (gaps : t) (weigh : t) (c : {c : look list | let x = measures weigh c in 0Z <= knowns x && knowns x <= count x && (knowns x = count x) === (first_missing x = 0Z) && 0Z <= divisor weigh c}) (a : t list) (o : t) (rest : {rest : t list | is_tail a o (put (mean gaps weigh c) rest)}) :
    {u : unit | let x = measures weigh c in let d = divisor weigh c in
      is_quotient a o (or_else (why_gaps gaps (count x) (knowns x) (first_missing x)) (if d = 0Z then 5Z else 0Z)) (known_sum x) d && is_tail a (o + 2Z) rest} =
  let x = measures weigh c in let d = divisor weigh c in let f = mean gaps weigh c in let why = gap_reason gaps x in
  measures_def weigh c; divisor_def weigh c; mean_def gaps weigh c; gaps_are gaps x; missing_def why; missing_def 5Z; known_def (nearest (known_sum x) d);
  quotient_told a o f rest (or_else (why_gaps gaps (count x) (knowns x) (first_missing x)) (if d = 0Z then 5Z else 0Z)) (known_sum x) d
let (five_told @ total) (a : t list) (o : t) (u : t) (v : t) (w : t) (x : t) (y : t) (rest : {rest : t list | is_tail a o (u :: v :: w :: x :: y :: rest)}) :
    {n : unit | out a o = u && out a (o + 1Z) = v && out a (o + 2Z) = w && out a (o + 3Z) = x && out a (o + 4Z) = y && is_tail a (o + 5Z) rest} =
  one_told a o u (v :: w :: x :: y :: rest); one_told a (o + 1Z) v (w :: x :: y :: rest); one_told a (o + 2Z) w (x :: y :: rest); one_told a (o + 3Z) x (y :: rest); one_told a (o + 4Z) y rest
let (group_told @ total) (l : word list) (xs : {xs : line list | lines_stand l 7Z 1Z xs && how_many xs = number_at l 6Z}) (records : {x : layer | layer_stands l (second l) 4Z x && records_fine x}) (g : t) (rest : t list) (a : t list)
    (o : {o : t | is_tail a o (group (number_at l 1Z) (number_at l 2Z) (number_at l 3Z) xs records g rest)}) : {u : unit | group_says l g a o && is_tail a (o + 14Z) rest} =
  let each = number_at l 1Z in let gaps = number_at l 2Z in let weigh = number_at l 3Z in let m = how_many xs in let c = places l g records 7Z m in
  many_up xs; group_def each gaps weigh xs records g rest; places_are l g records 7Z xs [] (fun w -> is_in_def w []; earlier_def l w g 7Z); rows_of_group l g 7Z xs; group_says_def l g a o;
  matched_are l g records 7Z m; animals_are l g records 7Z m; measures_are l g records 7Z m; classes_are l g records 7Z m; divisors_are l g records 7Z m;
  let n = length (villages_of g xs) in group_numbers_def gaps weigh g n c rest;
  let e = column 0Z c in let x = measures weigh c in measures_def weigh c; let k = column 3Z c in
  let r3 = in_class 1Z k :: in_class 2Z k :: in_class 3Z k :: count k - knowns k :: rest in let r2 = put (mean gaps weigh c) (knowns x :: r3) in let f = over (gap_reason gaps e) (known_sum e) in
  one_told a o g (n :: rows c :: matched c :: put f (knowns e :: r2)); one_told a (o + 1Z) n (rows c :: matched c :: put f (knowns e :: r2)); one_told a (o + 2Z) (rows c) (matched c :: put f (knowns e :: r2)); one_told a (o + 3Z) (matched c) (put f (knowns e :: r2));
  gaps_are gaps e; over_def (gap_reason gaps e) (known_sum e); missing_def (gap_reason gaps e); known_def (known_sum e);
  figure_told a (o + 4Z) f (knowns e :: r2) (why_gaps gaps (count e) (knowns e) (first_missing e)) (known_sum e); one_told a (o + 6Z) (knowns e) r2;
  mean_told gaps weigh c a (o + 7Z) (knowns x :: r3); five_told a (o + 9Z) (knowns x) (in_class 1Z k) (in_class 2Z k) (in_class 3Z k) (count k - knowns k) rest

(* {1 The groups in their order} *)

let[@def] rec true_groups (l : t list) : bool = match l with [] -> true | g :: r -> (g = m () || 1Z <= g) && true_groups r
let rec (groups_true @ total) (l : word list) (i : t) (xs : {xs : line list | lines_right 6Z 1Z xs && lines_stand l i 1Z xs}) : {u : unit | true_groups (groups_in xs)} =
  lines_right_def 6Z 1Z xs; groups_in_def xs; true_groups_def (groups_in xs);
  match xs with
  | [] -> ()
  | x :: r ->
    row_is l i x r; lines_stand_def l i 1Z xs; line_stands_def l i 1Z x; groups_true l (i + 2Z) r; group_of_def x; let f = x.fields in fields_right_def 6Z 1Z 0Z f; length_def f; field_def f 0Z; let s = field_span 6Z 1Z 0Z in field_span_def 6Z 1Z 0Z;
    (match f with y :: _ -> fits_def s y; from_to_def 1Z y 1_000_000_000Z | [] -> ())
let rec (true_one @ total) (l : {l : t list | true_groups l}) (g : t) : {u : unit | not (is_in g l) || g = m () || 1Z <= g} = true_groups_def l; is_in_def g l; match l with [] -> () | _ :: r -> true_one r g
(* The next group stands in the rows and comes behind [g], and no group [h] of the rows comes between the two. *)
let rec (next_is @ total) (l : word list) (i : t) (xs : {xs : line list | lines_stand l i 1Z xs && true_groups (groups_in xs)}) (g : t) (h : t) :
    {u : unit | let n = next_group l g i (i + 2Z * how_many xs) in let all = groups_in xs in let is_behind = is_in h all && before g h in
      if n = 0Z then not is_behind else is_in n all && before g n && (not is_behind || h = n || before n h)} =
  let stop = i + 2Z * how_many xs in let all = groups_in xs in let n = next_group l g i stop in
  how_many_def xs; many_up xs; groups_in_def xs; true_groups_def all; next_group_def l g i stop; is_in_def h all; is_in_def n all; before_def g h; before_def g n; before_def n h;
  match xs with
  | [] -> ()
  | x :: r -> many_up r; row_is l i x r; if g = m () then () else begin next_is l (i + 2Z) r g h; let other = next_group l g (i + 2Z) stop in before_def g other; before_def other h; true_one (groups_in r) other end
let rec (groups_told @ total) (l : word list) (xs : {xs : line list | lines_stand l 7Z 1Z xs && how_many xs = number_at l 6Z && true_groups (groups_in xs)}) (records : {x : layer | layer_stands l (second l) 4Z x && records_fine x}) (g : t)
    (gs : {gs : t list | Sort.rising gs}) (among : (h : t) -> {u : unit | is_in h gs === (is_in h (groups_in xs) && before g h)}) (a : t list)
    (o : {o : t | is_tail a o (groups (number_at l 1Z) (number_at l 2Z) (number_at l 3Z) xs records gs)}) : {u : unit | groups_say l g a o} =
  let each = number_at l 1Z in let gaps = number_at l 2Z in let weigh = number_at l 3Z in let n = next_group l g 7Z (7Z + 2Z * number_at l 6Z) in
  groups_def each gaps weigh xs records gs; groups_say_def l g a o; next_is l 7Z xs g n; among n; is_in_def n gs;
  match gs with
  | [] -> is_tail_def a o []
  | y :: r ->
    among y; is_in_def y gs; next_is l 7Z xs g y; true_one (groups_in xs) y; Sort.rising_def gs; (if is_in n r then Sort.least y r n else ()); Sort.one_of n y;
    let more = groups each gaps weigh xs records r in group_told l xs records y more a o; tail_size a (o + 14Z) more; length_up more;
    groups_told l xs records y r (fun h -> among h; is_in_def h gs; Sort.one_of y h; (if is_in h r then Sort.least y r h else ()); if before y h then Sort.through g y h else ()) a (o + 14Z)
