(* Keys, which are lists of numbers, sorted by merging, in the place of the insertion of rule_spec.ml. Both are the one sorted list that has these keys, each once. *)
open Bigint
open Cell_spec
open Words_spec
open Rule_spec

type keys = t list list
let[@def] rec has (k : t list) (l : keys) : bool = match l with [] -> false | x :: rest -> order k x = 0Z || has k rest
let[@def] before (a : t list) (b : t list) : bool = order a b = -1Z
let[@def] rec rising (l : keys) : bool = match l with [] -> true | x :: rest -> (match rest with [] -> true | y :: _ -> before x y) && rising rest

(* {1 The order} *)

let rec (order_back @ total) (a : t list) (b : t list) : {u : unit | order b a = - order a b && (order a b = 0Z) === (a === b) && (order a b = 0Z || order a b = 1Z || order a b = -1Z)} =
  order_def a b; order_def b a; match a, b with _ :: a, _ :: b -> order_back a b | _ -> ()
let (one_of @ total) (r : t list) (s : t list) : {u : unit | (before r s || before s r || r === s) && not (before r s && before s r) && not (before r s && r === s) && (order r s = 0Z) === (r === s) && (order s r = 0Z) === (r === s)} =
  before_def r s; before_def s r; order_back r s
let rec (through @ total) (r : t list) (s : {s : t list | before r s}) (t : {t : t list | before s t}) : {u : unit | before r t} =
  before_def r s; before_def s t; before_def r t; order_def r s; order_def s t; order_def r t;
  match r, s, t with a :: r, b :: s, c :: t -> if a = b && b = c then begin before_def r s; before_def s t; before_def r t; through r s t end else () | _ -> ()
(* What stands behind the first is after it. *)
let rec (least @ total) (x : t list) (l : {l : keys | rising (x :: l)}) (r : {r : t list | has r l}) : {u : unit | before x r && not (r === x) && order r x = 1Z} =
  rising_def (x :: l); has_def r l; one_of x r; order_back x r; before_def x r;
  match l with [] -> () | y :: rest -> one_of r y; if order r y = 0Z then () else begin rising_def l; least y rest r; through x y r; before_def x r end

(* {1 One list}  Two rising lists with the same numbers are the same. *)

let rec (one_list @ total) (a : {a : keys | rising a}) (b : {b : keys | rising b}) (alike : (r : t list) -> {u : unit | has r a === has r b}) : {u : unit | a === b} =
  rising_def a; rising_def b;
  match a, b with
  | [], [] -> ()
  | x :: _, [] -> one_of x x; alike x; has_def x a; has_def x b
  | [], y :: _ -> one_of y y; alike y; has_def y a; has_def y b
  | x :: r, y :: s ->
    alike x; alike y; has_def x a; has_def x b; has_def y a; has_def y b; one_of x y; one_of y x; one_of x x; one_of y y;
    (if order x y = 0Z then () else begin (if has x s then least y s x else ()); (if has y r then least x r y else ()) end);
    let tails (t : t list) : {u : unit | has t r === has t s} = alike t; has_def t a; has_def t b; (if has t r then least x r t else ()); (if has t s then least y s t else ()) in
    one_list r s (fun t -> tails t)

(* {1 Insertion} *)

let rec (insert_has @ total) (r : t list) (l : keys) (t : t list) : {u : unit | has t (insert r l) === (t === r || has t l)} =
  insert_def r l; has_def t l; has_def t (insert r l); has_def t []; one_of t r; match l with [] -> has_def t [ r ] | x :: rest -> one_of r x; one_of t x; insert_has r rest t
let rec (insert_rises @ total) (r : t list) (l : {l : keys | rising l}) : {u : unit | rising (insert r l)} =
  insert_def r l; rising_def l; rising_def (insert r l); rising_def [];
  match l with [] -> rising_def [ r ] | x :: rest -> one_of r x; order_back r x; before_def r x; insert_rises r rest; insert_def r rest
let rec (sorted_told @ total) (l : keys) (t : t list) : {u : unit | rising (sorted l) && has t (sorted l) === has t l} =
  sorted_def l; has_def t l; rising_def []; match l with [] -> () | r :: rest -> sorted_told rest t; one_of t r; insert_has r (sorted rest) t; insert_rises r (sorted rest)

let rec (sorted_rises @ total) (l : keys) : {u : unit | rising (sorted l)} = sorted_def l; rising_def []; match l with [] -> () | r :: rest -> sorted_rises rest; insert_rises r (sorted rest)

(* {1 Merging} *)

let rec (size_up @ total) (l : keys) : {u : unit | 0Z <= tally l} = tally_def l; match l with [] -> () | _ :: r -> size_up r
(* Two halves, one number to each in turn. *)
type halves = { a : keys; b : keys }
let[@def] rec deal (l : keys) : halves = match l with [] -> { a = []; b = [] } | r :: rest -> let h = deal rest in { a = r :: h.b; b = h.a }
let rec (deal_told @ total) (l : keys) (t : t list) : {u : unit | let h = deal l in has t l === (has t h.a || has t h.b) && tally h.a + tally h.b = tally l && tally h.b <= tally h.a && tally h.a <= tally h.b + 1Z} =
  deal_def l; has_def t l; has_def t []; tally_def l; tally_def []; match l with [] -> () | r :: rest -> deal_told rest t; let h = deal rest in has_def t (r :: h.b); tally_def (r :: h.b)
let[@def] rec both (a : keys) (b : keys) : keys = match a with [] -> b | r :: rest -> r :: both rest b
let rec (both_has @ total) (a : keys) (b : keys) (t : t list) : {u : unit | has t (both a b) === (has t a || has t b)} = both_def a b; has_def t a; has_def t (both a b); match a with [] -> () | _ :: rest -> both_has rest b t
(* [x] is before all others of [l], or the same as some. *)
let (first_of @ total) (x : t list) (l : keys) (more : {r : keys | rising (x :: r)}) (alike : (r : t list) -> {u : unit | has r (x :: more) === has r l}) : {u : unit | x :: more === sorted l} = ghost_ (
  one_of x x; has_def x (x :: more); alike x; sorted_told l x; one_list (x :: more) (sorted l) (fun r -> alike r; sorted_told l r))
let (put_front @ total) (x : t list) (r : keys) (alike : (y : t list) -> {u : unit | not (has y r) || before x y}) : {u : unit | not (rising r) || rising (x :: r)} =
  rising_def (x :: r); match r with [] -> rising_def [] | y :: _ -> one_of y y; alike y; has_def y r
let rec (merge @ total) (a : {a : keys | rising a}) (b : {b : keys | rising b}) : {r : keys | r === sorted (both a b)} =
  ghost_ (rising_def a; rising_def b; tally_def a; tally_def b; sorted_rises (both a b));
  match a, b with
  | [], _ -> ghost_ (one_list b (sorted (both a b)) (fun t -> sorted_told (both a b) t; both_has a b t; has_def t a)); b
  | _, [] -> ghost_ (one_list a (sorted (both a b)) (fun t -> sorted_told (both a b) t; both_has a b t; has_def t b)); a
  | x :: r, y :: s ->
    let o = order x y in
    ghost_ (size_up r; size_up s; one_of x y; one_of y x; order_back x y; before_def x y);
    if o = 0Z then begin
      let more = merge r s in
      ghost_ (let l = both a b in sorted_told (both r s) x;
        put_front x more (fun t -> one_of t y; sorted_told (both r s) t; both_has r s t; (if has t r then least x r t else ()); if has t s then least y s t else ());
        first_of x l more (fun t -> one_of t x; one_of t y; has_def t (x :: more); sorted_told (both r s) t; both_has r s t; both_has a b t; has_def t a; has_def t b));
      x :: more end
    else if o < 0Z then begin
      let more = merge r b in
      ghost_ (let l = both a b in sorted_told (both r b) x;
        put_front x more (fun t -> one_of t y; sorted_told (both r b) t; both_has r b t; (if has t r then least x r t else ()); has_def t b; if has t s then begin least y s t; through x y t end else ());
        first_of x l more (fun t -> one_of t x; one_of t y; has_def t (x :: more); sorted_told (both r b) t; both_has r b t; both_has a b t; has_def t a));
      x :: more end
    else begin
      let more = merge a s in
      ghost_ (let l = both a b in sorted_told (both a s) y;
        put_front y more (fun t -> one_of t x; sorted_told (both a s) t; both_has a s t; (if has t s then least y s t else ()); has_def t a; if has t r then begin least x r t; through y x t end else ());
        first_of y l more (fun t -> one_of t x; one_of t y; has_def t (y :: more); sorted_told (both a s) t; both_has a s t; both_has a b t; has_def t b));
      y :: more end
[@@decreases tally a + tally b]

let rec (quick @ total) (l : keys) : {r : keys | r === sorted l} =
  ghost_ (sorted_def l; tally_def l);
  match l with
  | [] -> []
  | [ r ] -> ghost_ (sorted_def []; insert_def r []); l
  | r :: s :: rest ->
    let h = deal l in ghost_ (deal_told l r; tally_def (s :: rest); size_up rest);
    let a = quick h.a in let b = quick h.b in
    ghost_ (sorted_told h.a r; sorted_told h.b r);
    let o = merge a b in
    ghost_ (sorted_told (both a b) r; sorted_told l r;
      one_list o (sorted l) (fun t -> sorted_told (both a b) t; both_has a b t; sorted_told h.a t; sorted_told h.b t; deal_told l t; sorted_told l t));
    o
[@@decreases tally l]
