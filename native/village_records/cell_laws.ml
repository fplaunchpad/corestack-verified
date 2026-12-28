(* A cell of cell_spec.ml, a state and what a layer has for a number, by the places of the line. *)
open Bigint
open Cell_spec
open Question_spec
open Plain
open Place_laws
open Refusal_laws

(* {1 A cell} *)

(* The layer stands where [v] says, and each of its lines has [n] fields. *)
let[@def] kept_at (v : view) (n : t) (layer : layer) : bool @ ghost = ghost_ (layer_stands v.l v.p v.f layer && all_with n (lines_in layer))
let rec (even_fields @ total) (l : word list) (p : t) (f : {f : t | 0Z <= f}) (xs : {xs : line list | lines_stand l p f xs}) : {u : unit | all_with f xs} =
  lines_stand_def l p f xs; all_with_def f xs; match xs with [] -> () | x :: r -> line_stands_def l p f x; even_fields l (behind_line l p f) f r
let (kept_even @ total) (v : {v : view | 0Z <= v.f}) (layer : {x : layer | layer_stands v.l v.p v.f x}) : {u : unit | kept_at v v.f layer} =
  kept_at_def v v.f layer; lines_in_def layer; layer_stands_def v.l v.p v.f layer; all_with_def v.f []; match layer with Absent -> () | Lines xs -> even_fields v.l (v.p + 2Z) v.f xs
let rec (field_at @ total) (l : word list) (i : t) (a : {a : t list | nums l i a}) (j : {j : t | 0Z <= j && j < length a}) : {u : unit | field a j = number_at l (i + j)} =
  nums_def l i a; length_def a; field_def a j; match a with [] -> () | _ :: r -> if j = 0Z then () else field_at l (i + 1Z) r (j - 1Z)

let rec (last_is @ total) (l : word list) (p : t) (f : t) (xs : {xs : line list | lines_stand l p f xs}) (key : t) : {u : unit | let h = last_line l p f (how_many xs) key in (0Z <= h) === has_line key xs && (h < 0Z || p <= h)} =
  lines_stand_def l p f xs; how_many_def xs; last_line_def l p f (how_many xs) key; has_line_def key xs; match xs with [] -> () | x :: r -> many_up r; line_stands_def l p f x; last_is l (behind_line l p f) f r key
let rec (other_is @ total) (l : word list) (p : t) (f : t) (n : t) (xs : {xs : line list | lines_stand l p f xs && all_with n xs}) (key : t) (j : {j : t | 0Z <= j && j < n}) (y : t) :
    {u : unit | some_other l p f (how_many xs) key j y === not (all_same y (found key j xs))} =
  lines_stand_def l p f xs; how_many_def xs; some_other_def l p f (how_many xs) key j y; found_def key j xs; all_same_def y (found key j xs); all_with_def n xs;
  match xs with [] -> () | x :: r -> many_up r; line_stands_def l p f x; field_at l (first_field p f) x.fields j; other_is l (behind_line l p f) f n r key j y
let rec (last_in @ total) (l : word list) (p : t) (f : t) (n : t) (xs : {xs : line list | lines_stand l p f xs && all_with n xs}) (key : t) (j : {j : t | 0Z <= j && j < n}) :
    {u : unit | let h = last_line l p f (how_many xs) key in (h < 0Z) === (found key j xs === []) && (h < 0Z || is_in (number_at l (first_field h f + j)) (found key j xs))} =
  lines_stand_def l p f xs; how_many_def xs; last_line_def l p f (how_many xs) key; found_def key j xs; all_with_def n xs; let h = last_line l p f (how_many xs) key in is_in_def (number_at l (first_field h f + j)) (found key j xs);
  match xs with [] -> () | x :: r -> many_up r; line_stands_def l p f x; field_at l (first_field p f) x.fields j; last_in l (behind_line l p f) f n r key j
let rec (same_all @ total) (v : t) (l : {l : t list | all_same v l}) (w : t) : {u : unit | not (is_in w l) || (w = v)} = all_same_def v l; is_in_def w l; match l with [] -> () | _ :: r -> same_all v r w

let[@def] is_cell (v : view) (j : t) (c : figure) : bool @ ghost = ghost_ (c.why = why v j && c.v = (if c.why = 0Z then seen v j else gone ()))
let (home_is @ total) (v : view) (n : t) (layer : {x : layer | kept_at v n x}) : {u : unit | match layer with Absent -> number_at v.l v.p = 0Z | Lines xs -> number_at v.l v.p = 1Z && (home v < 0Z) === not (has_line v.key xs)} =
  kept_at_def v n layer; layer_stands_def v.l v.p v.f layer; lines_in_def layer; home_def v; match layer with Absent -> () | Lines xs -> last_is v.l (v.p + 2Z) v.f xs v.key
let (state_told @ total) (v : view) (n : t) (layer : {x : layer | kept_at v n x}) : {u : unit | state layer v.key = match_ v} = home_is v n layer; state_def layer v.key; match__def v
let (cell_told @ total) (v : view) (n : t) (layer : {x : layer | kept_at v n x}) (j : {j : t | 0Z <= j && j < n}) : {u : unit | is_cell v j (cell layer v.key j)} =
  home_is v n layer; kept_at_def v n layer; layer_stands_def v.l v.p v.f layer; lines_in_def layer; home_def v; match__def v; why_def v j; seen_def v j; is_cell_def v j (cell layer v.key j); cell_def layer v.key j;
  missing_def 1Z; missing_def 7Z; missing_def 2Z; missing_def 3Z; missing_def 4Z;
  match layer with
  | Absent -> ()
  | Lines xs ->
    last_in v.l (v.p + 2Z) v.f n xs v.key j; let y = seen v j in other_is v.l (v.p + 2Z) v.f n xs v.key j y;
    let f = found v.key j xs in
    (match f with
     | [] -> ()
     | x :: r ->
       known_def x; all_same_def y f; all_same_def x f; is_in_def x f;
       (if all_same y f then same_all y f x else ()); (if all_same x r && 0Z <= home v then same_all x f y else ()))

(* {1 The cells of a number} *)

let rec (count_up @ total) (l : figure list) : {u : unit | 0Z <= count l} = count_def l; match l with [] -> () | _ :: r -> count_up r
(* The cells are those of the fields from [j] on. *)
let[@def] rec cells_are (v : view) (j : t) (l : figure list) : bool @ ghost = ghost_ (match l with [] -> true | c :: r -> is_cell v j c && cells_are v (j + 1Z) r)
let rec (row_told @ total) (v : view) (n : t) (layer : {x : layer | kept_at v n x}) (j : {j : t | 0Z <= j && j <= n}) : {u : unit | cells_are v j (row layer v.key j n) && count (row layer v.key j n) = n - j} =
  row_def layer v.key j n; cells_are_def v j (row layer v.key j n); count_def (row layer v.key j n); if j < n then begin cell_told v n layer j; row_told v n layer (j + 1Z) end else ()
[@@decreases if j < n then n - j else 0Z]
let[@def] is_look (v : view) (n : t) (x : look) : bool @ ghost = ghost_ (x.key_ = v.key && x.state_ = match_ v && cells_are v 0Z x.cells && count x.cells = n)
let (look_told @ total) (v : view) (n : {n : t | 0Z <= n}) (layer : {x : layer | kept_at v n x}) : {u : unit | is_look v n (look layer n v.key)} =
  let x = look layer n v.key in is_look_def v n x; look_def layer n v.key; state_told v n layer; row_told v n layer 0Z
let rec (at_told @ total) (v : view) (j : t) (l : {l : figure list | cells_are v j l}) (i : {i : t | 0Z <= i && i < count l}) : {u : unit | is_cell v (j + i) (at l i)} =
  cells_are_def v j l; count_def l; at_def l i; match l with [] -> () | _ :: r -> if i = 0Z then () else at_told v (j + 1Z) r (i - 1Z)

(* {1 Numbers of an answer} *)

(* [f] are the numbers of [a] from place [o] on, all of them. *)
let[@def] rec is_tail (a : t list) (o : t) (f : t list) : bool = match f with [] -> size a = o | v :: r -> out a o = v && is_tail a (o + 1Z) r
let rec (tail_size @ total) (a : t list) (o : t) (f : {f : t list | is_tail a o f}) : {u : unit | size a = o + length f} = is_tail_def a o f; length_def f; match f with [] -> () | _ :: r -> tail_size a (o + 1Z) r
let rec (tail_behind @ total) (v : t) (a : t list) (o : {o : t | 0Z <= o}) (f : {f : t list | is_tail a o f}) : {u : unit | is_tail (v :: a) (o + 1Z) f} =
  is_tail_def a o f; is_tail_def (v :: a) (o + 1Z) f; out_def (v :: a) (o + 1Z); size_def (v :: a); match f with [] -> () | _ :: r -> tail_behind v a (o + 1Z) r
let rec (tail_all @ total) (a : t list) : {u : unit | is_tail a 0Z a} = is_tail_def a 0Z a; out_def a 0Z; size_def a; match a with [] -> () | v :: r -> tail_all r; tail_behind v r 0Z r
let (one_told @ total) (a : t list) (o : t) (v : t) (rest : {rest : t list | is_tail a o (v :: rest)}) : {u : unit | out a o = v && is_tail a (o + 1Z) rest} = is_tail_def a o (v :: rest)
let (figure_told @ total) (a : t list) (o : t) (f : figure) (rest : {rest : t list | is_tail a o (put f rest)}) (reason : {r : t | f.why = r}) (v : {v : t | f.v = (if reason = 0Z then v else gone ())}) : {u : unit | is_figure a o reason v && is_tail a (o + 2Z) rest} =
  put_def f rest; one_told a o f.v (f.why :: rest); one_told a (o + 1Z) f.why rest; is_figure_def a o reason v
let (nearest_is @ total) (p : t) (q : {q : t | 0Z < q}) : {u : unit | is_nearest p q (nearest p q)} =
  let r = nearest p q in nearest_def p q; is_nearest_def p q r; let _ : {u : unit | 2Z * p + q = 2Z * q * r + (2Z * p + q) mod (2Z * q)} = () in ()
let (quotient_told @ total) (a : t list) (o : t) (f : figure) (rest : {rest : t list | is_tail a o (put f rest)}) (reason : {r : t | f.why = r}) (p : t) (q : {q : t | reason <> 0Z || (0Z < q && f.v = nearest p q)}) :
    {u : unit | (reason <> 0Z && f.v <> gone ()) || (is_quotient a o reason p q && is_tail a (o + 2Z) rest)} =
  put_def f rest; one_told a o f.v (f.why :: rest); one_told a (o + 1Z) f.why rest; is_quotient_def a o reason p q; if reason = 0Z then nearest_is p q else ()
