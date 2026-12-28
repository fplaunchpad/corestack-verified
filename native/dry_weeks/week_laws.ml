(* Sections 7 and 8 with what stands beside: the figures of rule_spec.ml are those that plain.ml says of the numbers of the line. *)
open Bigint
open Rule_spec
open Question_spec
open Plain
open Place_laws

(* How many numbers stand from place [i] on. *)
let[@def transparent] below (l : t list) (i : t) : t = if i < amount l then amount l - i else 0Z

let rec (outside_is @ total) (l : t list) (i : {i : t | 0Z <= i && i <= amount l}) (low : t) (high : t) :
    {u : unit | some_outside l i (amount l) low high === not (all_from_to low high (rest_at l i))} =
  some_outside_def l i (amount l) low high; all_from_to_def low high (rest_at l i); step l i; amount_rest l i; amount_def (rest_at l i);
  if i < amount l then outside_is l (i + 1Z) low high else ()
[@@decreases below l i]

(* {1 The weeks of each class} *)

(* The labels from week [w] on stand from place w - 14 on, and the last of the 25 at place 29. *)
let rec (weeks_are @ total) (l : {l : t list | amount l = 30Z}) (k : t) (onset : {o : t | 19Z <= o && o <= 43Z}) (w : {w : t | 19Z <= w && w <= 44Z}) :
    {u : unit | let r = since onset w (rest_at l (w - 14Z)) in let from = larger w onset in
      weeks_in k r = weeks_equal l k from && weeks_from k r = weeks_reaching l k from && sum_from k r = labels_added l k from} =
  let r = rest_at l (w - 14Z) in let from = larger w onset in
  larger_def w onset; larger_def (w + 1Z) onset; since_def onset w r; step l (w - 14Z); amount_rest l (w - 14Z); amount_def r;
  weeks_in_def k (since onset w r); weeks_from_def k (since onset w r); sum_from_def k (since onset w r); one_if_def true; one_if_def false;
  weeks_equal_def l k from; weeks_reaching_def l k from; labels_added_def l k from;
  if w <= 43Z then weeks_are l k onset (w + 1Z) else ()
[@@decreases 44Z - w]

let rec (weeks_up @ total) (l : t list) (k : t) (w : t) : {u : unit | 0Z <= weeks_reaching l k w} =
  weeks_reaching_def l k w; if w <= 43Z then weeks_up l k (w + 1Z) else ()
[@@decreases if w <= 43Z then 44Z - w else 0Z]

let (nearest_is @ total) (a : t) (b : {b : t | 0Z < b}) : {u : unit | let m = nearest a b in 2Z * a - b < 2Z * (m * b) && 2Z * (m * b) <= 2Z * a + b} =
  nearest_def a b;
  let _ : {u : unit | let m = nearest a b in m * (2Z * b) <= 2Z * a + b && 2Z * a + b < m * (2Z * b) + 2Z * b && m * (2Z * b) = 2Z * (m * b)} = () in ()

let (strength_is @ total) (l : {l : t list | amount l = 30Z}) (empty : {e : empty | number_at l 3Z = mark_of e}) (k : t) (onset : {o : t | 19Z <= o && o <= 43Z}) :
    {u : unit | mean_says (number_at l 3Z) (weeks_reaching l k onset) (labels_added l k onset) (strength empty k (since onset 19Z (rest_at l 5Z)))} =
  let r = since onset 19Z (rest_at l 5Z) in let n = weeks_reaching l k onset in let s = labels_added l k onset in
  weeks_are l k onset 19Z; larger_def 19Z onset; weeks_up l k onset; strength_def empty k r; mean_says_def (number_at l 3Z) n s (strength empty k r); mark_of_def empty;
  if n = 0Z then () else nearest_is (1000Z * s) n

(* The numbers of the answer by their places. *)
let (weeks_told @ total) (l : t list) (onset : t) (crop : t) (empty : empty) (n : t) (labels : {b : t list | let q = Weeks (onset, crop, empty, n, b) in stands l q && refusal q = 0Z}) :
    {u : unit | weeks_answer l (0Z :: week_figures onset crop empty labels)} =
  let q = Weeks (onset, crop, empty, n, labels) in
  stands_def l q; refusal_def q; is_onset_def onset;
  let f = week_figures onset crop empty labels in let a = 0Z :: f in
  week_figures_def onset crop empty labels; weeks_answer_def l a; start a; amount_def []; amount_def f; amount_def a;
  step a 0Z; step a 1Z; step a 2Z; step a 3Z; step a 4Z; step a 5Z; step a 6Z; step a 7Z; step a 8Z; step a 9Z; step a 10Z; step a 11Z; step a 12Z; step a 13Z; step a 14Z;
  if onset <> -1Z then begin
    if crop = 0Z then begin amount_rest a 2Z; amount_def (rest_at a 2Z) end
    else begin
      amount_rest a 14Z; amount_def (rest_at a 14Z); larger_def 19Z onset;
      weeks_are l 0Z onset 19Z; weeks_are l 1Z onset 19Z; weeks_are l 2Z onset 19Z; weeks_are l 3Z onset 19Z;
      strength_is l empty 0Z onset; strength_is l empty 1Z onset; strength_is l empty 2Z onset; strength_is l empty 3Z onset;
      class_says_def l a 0Z; class_says_def l a 1Z; class_says_def l a 2Z; class_says_def l a 3Z
    end
  end else ()

(* {1 The most frequent class} *)

let (range_is @ total) (index : index) (limits : limits) (v : t) (k : {k : t | 1Z <= k && k <= driest index}) :
    {u : unit | let r = range_of (index_mark index) (limits_mark limits) k in within r.low v r.high === (is_value index limits v && class_of_value index limits v = k)} =
  driest_def index; index_mark_def index; limits_mark_def limits; range_of_def (index_mark index) (limits_mark limits) k; is_value_def index limits v; class_of_value_def index limits v

let rec (values_are @ total) (l : t list) (i : {i : t | 0Z <= i && i <= amount l}) (index : index) (limits : limits) (k : {k : t | 1Z <= k && k <= driest index}) :
    {u : unit | values_of_class index limits k (rest_at l i) = values_within l i (amount l) (range_of (index_mark index) (limits_mark limits) k)} =
  let r = rest_at l i in
  values_of_class_def index limits k r; values_within_def l i (amount l) (range_of (index_mark index) (limits_mark limits) k); step l i; amount_rest l i; amount_def r;
  one_if_def true; one_if_def false; range_is index limits (number_at l i) k;
  if i < amount l then values_are l (i + 1Z) index limits k else ()
[@@decreases below l i]

let rec (values_up @ total) (index : index) (limits : limits) (k : t) (l : t list) : {u : unit | 0Z <= values_of_class index limits k l} =
  values_of_class_def index limits k l; one_if_def true; one_if_def false; match l with [] -> () | _ :: rest -> values_up index limits k rest

let (class_range @ total) (index : index) (limits : limits) (v : t) : {u : unit | 1Z <= class_of_value index limits v && class_of_value index limits v <= driest index} =
  driest_def index; class_of_value_def index limits v

(* A value is in some class, so there is none exactly when no class has one. *)
let rec (value_shows @ total) (index : index) (limits : limits) (l : {l : t list | some_value index limits l}) : {k : t | 1Z <= k && k <= driest index && 1Z <= values_of_class index limits k l} =
  ghost_ (some_value_def index limits l);
  match l with
  | [] -> 1Z
  | v :: rest ->
    ghost_ (class_range index limits v);
    if is_value index limits v then begin let k = class_of_value index limits v in ghost_ (values_of_class_def index limits k l; one_if_def true; values_up index limits k rest); k end
    else begin let k = value_shows index limits rest in ghost_ (values_of_class_def index limits k l; one_if_def true; one_if_def false); k end
let rec (no_value @ total) (index : index) (limits : limits) (l : {l : t list | not (some_value index limits l)}) (k : t) : {u : unit | values_of_class index limits k l = 0Z} =
  some_value_def index limits l; values_of_class_def index limits k l; one_if_def false; match l with [] -> () | _ :: rest -> no_value index limits rest k

let rec (most_is @ total) (index : index) (limits : limits) (l : t list) (k : {k : t | 1Z <= k}) :
    {u : unit | 1Z <= most_frequent index limits l k && most_frequent index limits l k <= k} =
  most_frequent_def index limits l k; if k = 1Z then () else most_is index limits l (k - 1Z)
[@@decreases k]
let rec (most_beats @ total) (index : index) (limits : limits) (l : t list) (k : {k : t | 1Z <= k}) (j : {j : t | 1Z <= j && j <= k}) :
    {u : unit | let c = most_frequent index limits l k in values_of_class index limits j l < values_of_class index limits c l || (values_of_class index limits j l = values_of_class index limits c l && j <= c)} =
  most_frequent_def index limits l k; most_is index limits l k; if k = 1Z || j = k then (if k = 1Z then () else most_is index limits l (k - 1Z)) else begin most_is index limits l (k - 1Z); most_beats index limits l (k - 1Z) j end
[@@decreases k]

type of_line = { index : index; limits : limits; empty : empty; values : t list }
let[@def] is_of_line (l : t list) (x : of_line) : bool @ ghost = ghost_ (
  number_at l 1Z = index_mark x.index && number_at l 2Z = limits_mark x.limits && number_at l 3Z = mark_of x.empty && 5Z <= amount l && rest_at l 5Z === x.values)
let (votes_are @ total) (l : t list) (x : {x : of_line | is_of_line l x}) (k : {k : t | 1Z <= k && k <= driest x.index}) : {u : unit | votes l k = values_of_class x.index x.limits k x.values} =
  is_of_line_def l x; votes_def l k; values_are l 5Z x.index x.limits k
let rec (none_better_is @ total) (l : t list) (x : {x : of_line | is_of_line l x}) (k : {k : t | 0Z <= k && k <= driest x.index}) :
    {u : unit | let c = most_frequent x.index x.limits x.values (driest x.index) in none_better l c (values_of_class x.index x.limits c x.values) k} =
  driest_def x.index;
  let c = most_frequent x.index x.limits x.values (driest x.index) in
  none_better_def l c (values_of_class x.index x.limits c x.values) k;
  if k < 1Z then () else begin votes_are l x k; most_beats x.index x.limits x.values (driest x.index) k; none_better_is l x (k - 1Z) end
[@@decreases if k < 0Z then 0Z else k]
let rec (no_votes_is @ total) (l : t list) (x : {x : of_line | is_of_line l x}) (k : {k : t | 0Z <= k && k <= driest x.index && not (some_value x.index x.limits x.values)}) : {u : unit | no_votes l k} =
  no_votes_def l k; if k < 1Z then () else begin votes_are l x k; no_value x.index x.limits x.values k; no_votes_is l x (k - 1Z) end
[@@decreases if k < 0Z then 0Z else k]
let rec (a_vote @ total) (l : t list) (k : t) (j : {j : t | 1Z <= j && j <= k && 1Z <= votes l j}) : {u : unit | not (no_votes l k)} =
  no_votes_def l k; if j = k then () else a_vote l (k - 1Z) j
[@@decreases if k < 0Z then 0Z else k]

let (index_told @ total) (l : t list) (index : index) (limits : limits) (empty : empty) (n : t) (values : {b : t list | stands l (Index (index, limits, empty, n, b))}) :
    {u : unit | index_answer l (0Z :: season_class index limits empty values)} =
  let q = Index (index, limits, empty, n, values) in let x = { index; limits; empty; values } in
  stands_def l q; is_of_line_def l x; amount_up values; driest_def index; index_mark_def index; mark_of_def empty;
  let f = season_class index limits empty values in let a = 0Z :: f in
  season_class_def index limits empty values; index_answer_def l a; start a; amount_def []; amount_def f; amount_def a; step a 0Z; step a 1Z; step a 2Z; step a 3Z; amount_rest a 1Z;
  (match f with [] -> () | _ :: r -> amount_def r);
  let last = driest index in
  if some_value index limits values then begin
    let k = value_shows index limits values in votes_are l x k; a_vote l last k;
    let c = most_frequent index limits values last in most_is index limits values last; most_beats index limits values last k; votes_are l x c; none_better_is l x last
  end else no_votes_is l x last

(* {1 Beside it} *)

let rec (marks_are @ total) (l : t list) (i : {i : t | 0Z <= i && i <= amount l && all_from_to 0Z 1Z (rest_at l i)}) : {u : unit | marked (rest_at l i) = added_up l i (amount l)} =
  let r = rest_at l i in all_from_to_def 0Z 1Z r; marked_def r; added_up_def l i (amount l); step l i; amount_rest l i; amount_def r; one_if_def true; one_if_def false;
  if i < amount l then marks_are l (i + 1Z) else ()
[@@decreases below l i]
let (marks_told @ total) (l : t list) (n : t) (marks : {b : t list | let q = Marks (n, b) in stands l q && refusal q = 0Z}) :
    {u : unit | marks_answer l [ 0Z; marked marks ]} =
  let q = Marks (n, marks) in let a = [ 0Z; marked marks ] in
  stands_def l q; refusal_def q; marks_answer_def l a; amount_up marks; start a; step a 0Z; step a 1Z; step a 2Z; amount_def a; amount_def [ marked marks ]; amount_def [];
  marks_are l 2Z
let (area_told @ total) (l : t list) (p : {p : percent | stands l (Area p) && refusal (Area p) = 0Z}) : {u : unit | area_answer l [ 0Z; sown_class p ]} =
  let a = [ 0Z; sown_class p ] in
  stands_def l (Area p); refusal_def (Area p); sown_class_def p; area_answer_def l a; start a; step a 0Z; step a 1Z; step a 2Z; amount_def a; amount_def [ sown_class p ]; amount_def []
