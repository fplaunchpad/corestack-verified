(* A cell of cell_spec.ml, for a number and for a bag, by the places of the line; and the numbers of an answer. *)
open Bigint
open Cell_spec
open Question_spec
open Plain
open Place_laws
open Refusal_laws

(* {1 A cell} *)

(* The layer stands where [v] says. *)
let[@def] kept_at (v : view) (layer : layer) : bool @ ghost = ghost_ (layer_stands v.l v.p v.g v.h layer && 1Z <= v.g)
let (key_is @ total) (l : word list) (p : t) (g : {g : t | 1Z <= g}) (h : t) (x : {x : line | line_stands l p g h x}) : {u : unit | key x = number_at l p} = line_stands_def l p g h x; key_def x; field_at l p x.nums 0Z

let rec (last_is @ total) (l : word list) (p : t) (g : {g : t | 1Z <= g}) (h : t) (xs : {xs : line list | lines_stand l p g h xs}) (k : t) (j : {j : t | 0Z <= j && j < g}) :
    {u : unit | let q = last_line l p g h (how_many xs) k in (q < 0Z) === (found k j xs === []) && (q < 0Z || (p <= q && is_in (number_at l (q + j)) (found k j xs)))} =
  first_line l p g h xs; last_line_def l p g h (how_many xs) k; found_def k j xs; let q = last_line l p g h (how_many xs) k in is_in_def (number_at l (q + j)) (found k j xs);
  match xs with [] -> () | x :: r -> key_is l p g h x; field_at l p x.nums j; last_is l (behind_line l p g h) g h r k j
let rec (other_is @ total) (l : word list) (p : t) (g : {g : t | 1Z <= g}) (h : t) (xs : {xs : line list | lines_stand l p g h xs}) (k : t) (j : {j : t | 0Z <= j && j < g}) (y : t) :
    {u : unit | some_other l p g h (how_many xs) k j y === not (all_same y (found k j xs))} =
  first_line l p g h xs; some_other_def l p g h (how_many xs) k j y; found_def k j xs; all_same_def y (found k j xs);
  match xs with [] -> () | x :: r -> key_is l p g h x; field_at l p x.nums j; other_is l (behind_line l p g h) g h r k j y
let rec (same_all @ total) (v : t) (l : {l : t list | all_same v l}) (w : t) : {u : unit | not (is_in w l) || w = v} = all_same_def v l; is_in_def w l; match l with [] -> () | _ :: r -> same_all v r w

let[@def] is_cell (v : view) (j : t) (c : figure) : bool @ ghost = ghost_ (c.why = why v j && c.v = (if c.why = 0Z then seen v j else gone ()))
let (cell_told @ total) (v : view) (layer : {x : layer | kept_at v x}) (j : {j : t | 0Z <= j && j < v.g}) : {u : unit | is_cell v j (cell layer v.key j)} =
  kept_at_def v layer; layer_stands_def v.l v.p v.g v.h layer; home_def v; why_def v j; seen_def v j; is_cell_def v j (cell layer v.key j); cell_def layer v.key j;
  missing_def 1Z; missing_def 2Z; missing_def 3Z; missing_def 4Z;
  match layer with
  | Absent -> ()
  | Lines xs ->
    last_is v.l (v.p + 2Z) v.g v.h xs v.key j; let y = seen v j in other_is v.l (v.p + 2Z) v.g v.h xs v.key j y;
    let f = found v.key j xs in
    (match f with
     | [] -> ()
     | x :: r ->
       known_def x; all_same_def y f; all_same_def x f; is_in_def x f;
       (if all_same y f then same_all y f x else ()); (if all_same x r && 0Z <= home v then same_all x f y else ()))

(* {1 A bag of a layer} *)

let rec (run_is @ total) (l : word list) (i : t) (a : {a : t list | nums_at l i a}) (k : t) (b : {b : t list | nums_at l k b && length b = length a}) : {u : unit | same_run l i k (length a) === (a === b)} =
  nums_at_def l i a; nums_at_def l k b; length_def a; length_def b; same_run_def l i k (length a); match a, b with _ :: a, _ :: b -> length_up a; length_up b; run_is l (i + 1Z) a (k + 1Z) b | [], _ :: b -> length_up b | _ :: a, [] -> length_up a | [], [] -> ()
let (bags_are @ total) (l : word list) (p : t) (a : {a : bag | bag_stands l p a}) (q : t) (b : {b : bag | bag_stands l q b}) : {u : unit | same_run l p q (behind_bag l q - q) === (a === b) && same_bag b a === (a === b)} =
  bag_stands_def l p a; bag_stands_def l q b; let n = behind_bag l q - q in same_run_def l p q n; same_run_def l (p + 1Z) (q + 1Z) 0Z; same_bag_def b a;
  match a, b with Full a, Full b -> length_up b; Name_laws.same_is b a; if length a = length b then run_is l (p + 1Z) a (q + 1Z) b else () | Blank, Full b -> length_up b | _, Blank -> ()

(* Some line with the key stands at place [q], and has the bag [b]. *)
let[@def] rec has_bag (b : bag) (l : bag list) : bool @ ghost = ghost_ (match l with [] -> false | c :: r -> c === b || has_bag b r)
type home_bag = Nowhere | There of bag
let[@def] is_home_bag (l : word list) (q : t) (g : t) (r : home_bag) (found : bag list) : bool @ ghost = ghost_ (match r with Nowhere -> q < 0Z && found === [] | There b -> 0Z <= q && bag_stands l (q + g) b && has_bag b found)
let rec (last_bag @ total) (l : word list) (p : t) (g : {g : t | 1Z <= g}) (xs : {xs : line list | lines_stand l p g 1Z xs}) (k : t) : {r : home_bag | is_home_bag l (last_line l p g 1Z (how_many xs) k) g r (bags_found k xs)} =
  first_line l p g 1Z xs; last_line_def l p g 1Z (how_many xs) k; bags_found_def k xs; let q = last_line l p g 1Z (how_many xs) k in
  match xs with
  | [] -> is_home_bag_def l q g Nowhere (bags_found k xs); Nowhere
  | x :: r ->
    key_is l p g 1Z x; line_stands_def l p g 1Z x; let next = behind_line l p g 1Z in let o = last_bag l next g r k in is_home_bag_def l (last_line l next g 1Z (how_many r) k) g o (bags_found k r);
    (match o with
     | There b -> has_bag_def b (bags_found k xs); is_home_bag_def l q g o (bags_found k xs); o
     | Nowhere -> if key x = k then begin let o = There x.one in has_bag_def x.one (bags_found k xs); is_home_bag_def l q g o (bags_found k xs); o end else begin is_home_bag_def l q g o (bags_found k xs); o end)
let rec (other_bag @ total) (l : word list) (p : t) (g : {g : t | 1Z <= g}) (xs : {xs : line list | lines_stand l p g 1Z xs}) (k : t) (q : t) (b : {b : bag | bag_stands l q b}) :
    {u : unit | some_other_bag l p g 1Z (how_many xs) k q === not (all_same_bags b (bags_found k xs))} =
  first_line l p g 1Z xs; some_other_bag_def l p g 1Z (how_many xs) k q; bags_found_def k xs; all_same_bags_def b (bags_found k xs);
  match xs with [] -> () | x :: r -> key_is l p g 1Z x; line_stands_def l p g 1Z x; (if key x = k then bags_are l (p + g) x.one q b else ()); other_bag l (behind_line l p g 1Z) g r k q b
let rec (same_bags @ total) (b : bag) (l : {l : bag list | all_same_bags b l}) (c : bag) : {u : unit | not (has_bag c l) || c === b} =
  all_same_bags_def b l; has_bag_def c l; match l with [] -> () | d :: r -> same_bags b r c; same_bag_def b d; (match b, d with Full b, Full d -> Name_laws.same_is b d | _ -> ())

let rec (among_is @ total) (l : word list) (x : t) (i : t) (a : {a : t list | nums_at l i a}) : {u : unit | is_among l x i (i + length a) === is_in x a} =
  nums_at_def l i a; length_def a; length_up a; is_among_def l x i (i + length a); is_in_def x a; match a with [] -> () | _ :: r -> length_up r; among_is l x (i + 1Z) r
let (same_self @ total) (b : bag) : {u : unit | same_bag b b} = same_bag_def b b; match b with Blank -> () | Full a -> Name_laws.same_is a a
let (bag_told @ total) (v : {v : view | v.h = 1Z}) (layer : {x : layer | kept_at v x}) (x : t) : {u : unit | let b = bag_cell layer v.key in is_listed v === (match b with Blank -> false | Full _ -> true) && lists v x === (match b with Blank -> false | Full a -> is_in x a)} =
  kept_at_def v layer; layer_stands_def v.l v.p v.g v.h layer; home_def v; is_listed_def v; lists_def v x; bag_cell_def layer v.key;
  match layer with
  | Absent -> ()
  | Lines xs ->
    let q = home v in let f = bags_found v.key xs in let r = last_bag v.l (v.p + 2Z) v.g xs v.key in is_home_bag_def v.l q v.g r f;
    (match r with
     | Nowhere -> ()
     | There b ->
       let p = q + v.g in bag_stands_def v.l p b; other_bag v.l (v.p + 2Z) v.g xs v.key p b; has_bag_def b f;
       (match f with
        | [] -> ()
        | c :: rest ->
          all_same_bags_def c f; all_same_bags_def b f; same_self c; has_bag_def c f; (if all_same_bags b f then same_bags b f c else ()); (if all_same_bags c rest then same_bags c f b else ());
          (match b with Blank -> () | Full a -> among_is v.l x (p + 1Z) a)))

(* {1 Numbers of an answer} *)

(* [f] are the numbers of [a] from place [o] on, all of them. *)
let[@def] rec is_tail (a : t list) (o : t) (f : t list) : bool = match f with [] -> size a = o | v :: r -> out a o = v && is_tail a (o + 1Z) r
let rec (tail_behind @ total) (v : t) (a : t list) (o : {o : t | 0Z <= o}) (f : {f : t list | is_tail a o f}) : {u : unit | is_tail (v :: a) (o + 1Z) f} =
  is_tail_def a o f; is_tail_def (v :: a) (o + 1Z) f; out_def (v :: a) (o + 1Z); size_def (v :: a); match f with [] -> () | _ :: r -> tail_behind v a (o + 1Z) r
let rec (tail_all @ total) (a : t list) : {u : unit | is_tail a 0Z a} = is_tail_def a 0Z a; out_def a 0Z; size_def a; match a with [] -> () | v :: r -> tail_all r; tail_behind v r 0Z r
let (one_told @ total) (a : t list) (o : t) (v : t) (rest : {rest : t list | is_tail a o (v :: rest)}) : {u : unit | out a o = v && is_tail a (o + 1Z) rest} = is_tail_def a o (v :: rest)
let (figure_told @ total) (a : t list) (o : t) (f : figure) (rest : {rest : t list | is_tail a o (put f rest)}) (reason : {r : t | f.why = r}) (v : {v : t | f.v = (if reason = 0Z then v else gone ())}) : {u : unit | is_figure a o reason v && is_tail a (o + 2Z) rest} =
  put_def f rest; one_told a o f.v (f.why :: rest); one_told a (o + 1Z) f.why rest; is_figure_def a o reason v
let (nearest_is @ total) (p : t) (q : {q : t | 0Z < q}) : {u : unit | is_nearest p q (nearest p q)} =
  let r = nearest p q in nearest_def p q; is_nearest_def p q r; let _ : {u : unit | 2Z * p + q = 2Z * q * r + (2Z * p + q) mod (2Z * q)} = () in ()
let (quotient_told @ total) (a : t list) (o : t) (f : figure) (rest : {rest : t list | is_tail a o (put f rest)}) (reason : {r : t | f.why = r}) (p : t) (q : {q : t | f.v = (if reason = 0Z then f.v else gone ()) && (reason <> 0Z || is_nearest p q f.v)}) :
    {u : unit | is_quotient a o reason p q && is_tail a (o + 2Z) rest} =
  put_def f rest; one_told a o f.v (f.why :: rest); one_told a (o + 1Z) f.why rest; is_quotient_def a o reason p q
let (over_is @ total) (why : t) (v : t) : {u : unit | let f = over why v in f.why = why && f.v = (if why = 0Z then v else gone ())} = over_def why v; missing_def why; known_def v
let (plain_is @ total) (v : t) : {u : unit | let f = plain v in f.why = (if v = gone () then 4Z else 0Z) && f.v = v} = plain_def v; missing_def 4Z; known_def v
let rec (count_up @ total) (l : figure list) : {u : unit | 0Z <= knowns l && knowns l <= count l && (knowns l = count l) === (first_missing l = 0Z)} =
  count_def l; knowns_def l; first_missing_def l; match l with [] -> () | c :: r -> one_if_def (c.why = 0Z); count_up r
let (gaps_are @ total) (gaps : t) (l : figure list) : {u : unit | gap_reason gaps l = why_gaps gaps (count l) (knowns l) (first_missing l)} = gap_reason_def gaps l; count_up l
