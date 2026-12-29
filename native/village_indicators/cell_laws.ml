(* A cell of the definition, which looks for the first line with the key and compares the others with it, is the one of plain.ml, which looks for the last. *)
open Bigint
open Cell_spec
open Question_spec
open Plain
open Place_laws

(* {1 The field of one line} *)

(* The layer has a field [j]. *)
let[@def transparent] has_field (f : t) (j : t) : bool = if f < 0Z then j = 0Z else 0Z <= j && j < f
(* [v] is field [j] of the line at place [h]. *)
let[@def] holds (l : word list) (f : t) (j : t) (h : t) (v : value) : bool @ ghost = ghost_ (
  if f < 0Z then (match v with Blank -> number_at l (h + 1Z) = gone () | Entries e -> 0Z <= number_at l (h + 1Z) && length e = number_at l (h + 1Z) && nums l (h + 2Z) e | Num _ -> false)
  else v === (if number_at l (h + 1Z + j) = gone () then Blank else Num (number_at l (h + 1Z + j))))
let rec (field_is @ total) (l : word list) (i : t) (a : {a : value list | vals l i a}) (j : {j : t | 0Z <= j && j < many a}) : {u : unit | field a j === (if number_at l (i + j) = gone () then Blank else Num (number_at l (i + j)))} =
  vals_def l i a; many_def a; field_def a j; match a with [] -> () | _ :: r -> if j = 0Z then () else field_is l (i + 1Z) r (j - 1Z)
let (line_holds @ total) (l : word list) (p : t) (f : t) (x : {x : line | line_stands l p f x}) (j : {j : t | has_field f j}) : {u : unit | holds l f j p (field x.fields j)} =
  line_stands_def l p f x; let v = field x.fields j in holds_def l f j p v; field_def x.fields j; if f < 0Z then () else field_is l (p + 1Z) x.fields j

let rec (same_is @ total) (a : t list) (b : t list) : {u : unit | same_list a b === (a === b)} = same_list_def a b; match a, b with _ :: a, _ :: b -> same_is a b | _ -> ()
let (value_is @ total) (v : value) (w : value) : {u : unit | same_value v w === (v === w)} = same_value_def v w; match v, w with Entries a, Entries b -> same_is a b | _ -> ()
let rec (runs_are @ total) (l : word list) (i : t) (k : t) (a : {a : t list | nums l i a}) (b : {b : t list | nums l k b && length a = length b}) : {u : unit | runs_differ l i k (length b) === not (same_list a b)} =
  nums_def l i a; nums_def l k b; length_def a; length_def b; same_list_def a b; runs_differ_def l i k (length b);
  match a, b with _ :: a, _ :: b -> Refusal_laws.length_up b; runs_are l (i + 1Z) (k + 1Z) a b | [], _ :: b -> Refusal_laws.length_up b | _ :: a, [] -> Refusal_laws.length_up a | _ -> ()
let rec (unlike @ total) (a : t list) (b : {b : t list | length a <> length b}) : {u : unit | not (same_list a b)} = length_def a; length_def b; same_list_def a b; match a, b with _ :: a, _ :: b -> unlike a b | _ -> ()
let (differs_is @ total) (l : word list) (f : t) (j : {j : t | has_field f j}) (q : t) (h : t) (v : {v : value | holds l f j q v}) (w : {w : value | holds l f j h w}) : {u : unit | field_differs l f j q h === not (same_value v w)} =
  holds_def l f j q v; holds_def l f j h w; field_differs_def l f j q h; same_value_def v w; runs_differ_def l (q + 2Z) (h + 2Z) (gone ());
  match v, w with Entries a, Entries b -> if length a = length b then runs_are l (q + 2Z) (h + 2Z) a b else unlike a b | _ -> ()

(* {1 All lines with the key} *)

let[@def] rec last_of (v : value) (l : value list) : value = match l with [] -> v | w :: r -> last_of w r
let[@def] rec all_equal (v : value) (l : value list) : bool @ ghost = ghost_ (match l with [] -> true | w :: r -> v === w && all_equal v r)
let rec (same_all @ total) (v : value) (l : value list) : {u : unit | all_same v l === all_equal v l} = all_same_def v l; all_equal_def v l; match l with [] -> () | w :: r -> value_is v w; same_all v r
let rec (last_equal @ total) (v : value) (l : {l : value list | all_equal v l}) : {u : unit | last_of v l === v} = all_equal_def v l; last_of_def v l; match l with [] -> () | _ :: r -> last_equal v r
(* The first value is that of all others exactly when the last one is. *)
let (ends_alike @ total) (v : value) (l : value list) : {u : unit | all_same v l === all_same (last_of v l) (v :: l)} = ghost_ (
  let w = last_of v l in same_all v l; same_all w (v :: l); all_equal_def w (v :: l); if all_equal v l then last_equal v l else ())

let rec (last_found @ total) (l : word list) (p : {p : t | 0Z <= p}) (f : t) (xs : {xs : line list | lines_stand l p f xs}) (key : t) (j : {j : t | has_field f j}) :
    {u : unit | let h = last_line l p f (how_many xs) key in match found key j xs with [] -> h = -1Z | v :: r -> 0Z <= h && holds l f j h (last_of v r)} =
  lines_stand_def l p f xs; how_many_def xs; last_line_def l p f (how_many xs) key; found_def key j xs;
  match xs with
  | [] -> ()
  | x :: rest ->
    Refusal_laws.how_many_up rest; line_stands_def l p f x; line_holds l p f x j; last_found l (behind_line l p f) f rest key j;
    (match found key j rest with [] -> last_of_def (field x.fields j) [] | w :: r -> last_of_def (field x.fields j) (w :: r))
let rec (others_are @ total) (l : word list) (p : t) (f : t) (xs : {xs : line list | lines_stand l p f xs}) (key : t) (j : {j : t | has_field f j}) (h : t) (w : {w : value | holds l f j h w}) :
    {u : unit | some_other l p f (how_many xs) key j h === not (all_same w (found key j xs))} =
  lines_stand_def l p f xs; how_many_def xs; some_other_def l p f (how_many xs) key j h; found_def key j xs; all_same_def w (found key j xs);
  match xs with
  | [] -> ()
  | x :: rest ->
    let v = field x.fields j in
    Refusal_laws.how_many_up rest; line_stands_def l p f x; line_holds l p f x j; differs_is l f j p h v w; value_is v w; value_is w v; others_are l (behind_line l p f) f rest key j h w

(* {1 The cell} *)

(* [c] is what the view [v] says of field [j]. *)
let[@def] is_cell (v : view) (j : t) (c : cell) : bool @ ghost = ghost_ (
  c.why = why v j && (c.value === Blank) === (c.why <> 0Z) && (c.why <> 0Z || (0Z <= home v && seen v j <> gone () && holds v.l v.f j (home v) c.value)))
let (cell_told @ total) (v : view) (layer : {x : layer | layer_stands v.l v.p v.f x}) (j : {j : t | has_field v.f j}) : {u : unit | is_cell v j (cell layer v.key j)} =
  let c = cell layer v.key j in
  layer_stands_def v.l v.p v.f layer; is_cell_def v j c; why_def v j; home_def v; cell_def layer v.key j; missing_def 1Z; missing_def 2Z; missing_def 3Z; missing_def 4Z; seen_def v j;
  match layer with
  | Absent -> ()
  | Lines xs ->
    last_found v.l (v.p + 2Z) v.f xs v.key j;
    (match found v.key j xs with
     | [] -> ()
     | w :: r -> let z = last_of w r in others_are v.l (v.p + 2Z) v.f xs v.key j (home v) z; ghost_ (ends_alike w r); same_all w r; ghost_ (if all_equal w r then last_equal w r else ()); holds_def v.l v.f j (home v) w)
