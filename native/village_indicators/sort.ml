(* Rows sorted by merging, in the place of the insertion of rule_spec.ml. Both are the one sorted list that has these rows, each once. *)
open Bigint
open Cell_spec
open Rule_spec

let[@def] rec has (r : row) (l : row list) : bool = match l with [] -> false | x :: rest -> same_row r x || has r rest
let[@def] rec rising (l : row list) : bool = match l with [] -> true | x :: rest -> (match rest with [] -> true | y :: _ -> before x y) && rising rest

(* {1 The order} *)

let (same_is @ total) (r : row) (s : row) : {u : unit | same_row r s === (r === s)} = same_row_def r s
let (one_of @ total) (r : row) (s : row) : {u : unit | (before r s || before s r || same_row r s) && not (before r s && before s r) && not (before r s && same_row r s)} = before_def r s; before_def s r; same_row_def r s
let (over @ total) (r : row) (s : {s : row | before r s}) (t : {t : row | before s t}) : {u : unit | before r t} = before_def r s; before_def s t; before_def r t
(* What stands behind the first is after it. *)
let rec (least @ total) (x : row) (l : {l : row list | rising (x :: l)}) (r : {r : row | has r l}) : {u : unit | before x r && not (same_row r x)} =
  rising_def (x :: l); has_def r l; one_of x r; one_of r x; same_is r x;
  match l with [] -> () | y :: rest -> same_is r y; if same_row r y then () else begin rising_def l; least y rest r; over x y r end

(* {1 One list}  Two rising lists with the same rows are the same. *)

let rec (one_list @ total) (a : {a : row list | rising a}) (b : {b : row list | rising b}) (alike : (r : row) -> {u : unit | has r a === has r b}) : {u : unit | a === b} =
  rising_def a; rising_def b;
  match a, b with
  | [], [] -> ()
  | x :: _, [] -> alike x; has_def x a; has_def x b; same_is x x
  | [], y :: _ -> alike y; has_def y a; has_def y b; same_is y y
  | x :: r, y :: s ->
    alike x; alike y; has_def x a; has_def x b; has_def y a; has_def y b; same_is x x; same_is y y; same_is x y; same_is y x; one_of x y;
    (if same_row x y then () else begin (if has x s then least y s x else ()); (if has y r then least x r y else ()) end);
    let tails (t : row) : {u : unit | has t r === has t s} = alike t; has_def t a; has_def t b; same_is t x; (if has t r then least x r t else ()); (if has t s then least y s t else ()) in
    one_list r s (fun t -> tails t)

(* {1 Insertion} *)

let rec (insert_has @ total) (r : row) (l : row list) (t : row) : {u : unit | has t (insert r l) === (same_row t r || has t l)} =
  insert_def r l; has_def t l; has_def t (insert r l); has_def t []; same_is t r; match l with [] -> has_def t [ r ] | x :: rest -> same_is r x; insert_has r rest t; same_is t x
let rec (insert_rises @ total) (r : row) (l : {l : row list | rising l}) : {u : unit | rising (insert r l)} =
  insert_def r l; rising_def l; rising_def (insert r l); rising_def [];
  match l with [] -> rising_def [ r ] | x :: rest -> one_of r x; insert_rises r rest; insert_def r rest
let rec (sorted_told @ total) (l : row list) (t : row) : {u : unit | rising (sorted l) && has t (sorted l) === has t l} =
  sorted_def l; has_def t l; rising_def []; match l with [] -> () | r :: rest -> sorted_told rest t; insert_has r (sorted rest) t; insert_rises r (sorted rest)

let rec (sorted_rises @ total) (l : row list) : {u : unit | rising (sorted l)} = sorted_def l; rising_def []; match l with [] -> () | r :: rest -> sorted_rises rest; insert_rises r (sorted rest)

(* {1 Merging} *)

let[@def] rec size (l : row list) : t = match l with [] -> 0Z | _ :: rest -> 1Z + size rest
let rec (size_up @ total) (l : row list) : {u : unit | 0Z <= size l} = size_def l; match l with [] -> () | _ :: r -> size_up r
(* Two halves, one row to each in turn. *)
type halves = { a : row list; b : row list }
let[@def] rec deal (l : row list) : halves = match l with [] -> { a = []; b = [] } | r :: rest -> let h = deal rest in { a = r :: h.b; b = h.a }
let rec (deal_told @ total) (l : row list) (t : row) : {u : unit | let h = deal l in has t l === (has t h.a || has t h.b) && size h.a + size h.b = size l && size h.b <= size h.a && size h.a <= size h.b + 1Z} =
  deal_def l; has_def t l; has_def t []; size_def l; size_def []; match l with [] -> () | r :: rest -> deal_told rest t; let h = deal rest in has_def t (r :: h.b); size_def (r :: h.b)
let[@def] rec both (a : row list) (b : row list) : row list = match a with [] -> b | r :: rest -> r :: both rest b
let rec (both_has @ total) (a : row list) (b : row list) (t : row) : {u : unit | has t (both a b) === (has t a || has t b)} = both_def a b; has_def t a; has_def t (both a b); match a with [] -> () | _ :: rest -> both_has rest b t
(* [x] is before all others of [l], or the same as some. *)
let (first_of @ total) (x : row) (l : row list) (more : {r : row list | rising (x :: r)}) (alike : (r : row) -> {u : unit | has r (x :: more) === has r l}) : {u : unit | x :: more === sorted l} = ghost_ (
  sorted_told l x; one_list (x :: more) (sorted l) (fun r -> alike r; sorted_told l r))
let (in_front @ total) (x : row) (r : row list) (alike : (y : row) -> {u : unit | not (has y r) || before x y}) : {u : unit | not (rising r) || rising (x :: r)} =
  rising_def (x :: r); match r with [] -> rising_def [] | y :: _ -> alike y; has_def y r; same_is y y
let rec (merge @ total) (a : {a : row list | rising a}) (b : {b : row list | rising b}) : {r : row list | r === sorted (both a b)} =
  ghost_ (rising_def a; rising_def b; size_def a; size_def b; sorted_rises (both a b));
  match a, b with
  | [], _ -> ghost_ (one_list b (sorted (both a b)) (fun t -> sorted_told (both a b) t; both_has a b t; has_def t a)); b
  | _, [] -> ghost_ (one_list a (sorted (both a b)) (fun t -> sorted_told (both a b) t; both_has a b t; has_def t b)); a
  | x :: r, y :: s ->
    ghost_ (size_up r; size_up s; same_is x y; one_of x y; one_of y x);
    if same_row x y then begin
      let more = merge r s in
      ghost_ (let l = both a b in sorted_told (both r s) x;
        in_front x more (fun t -> sorted_told (both r s) t; both_has r s t; (if has t r then least x r t else ()); if has t s then least y s t else ());
        first_of x l more (fun t -> has_def t (x :: more); sorted_told (both r s) t; both_has r s t; both_has a b t; has_def t a; has_def t b));
      x :: more end
    else if before x y then begin
      let more = merge r b in
      ghost_ (let l = both a b in sorted_told (both r b) x;
        in_front x more (fun t -> sorted_told (both r b) t; both_has r b t; (if has t r then least x r t else ()); has_def t b; same_is t y; if has t s then begin least y s t; over x y t end else ());
        first_of x l more (fun t -> has_def t (x :: more); sorted_told (both r b) t; both_has r b t; both_has a b t; has_def t a));
      x :: more end
    else begin
      let more = merge a s in
      ghost_ (let l = both a b in sorted_told (both a s) y;
        in_front y more (fun t -> sorted_told (both a s) t; both_has a s t; (if has t s then least y s t else ()); has_def t a; same_is t x; if has t r then begin least x r t; over y x t end else ());
        first_of y l more (fun t -> has_def t (y :: more); sorted_told (both a s) t; both_has a s t; both_has a b t; has_def t b));
      y :: more end
[@@decreases size a + size b]

let rec (quick @ total) (l : row list) : {r : row list | r === sorted l} =
  ghost_ (sorted_def l; size_def l);
  match l with
  | [] -> []
  | [ r ] -> ghost_ (sorted_def []; insert_def r []); l
  | r :: s :: rest ->
    let h = deal l in ghost_ (deal_told l r; size_def (s :: rest); size_up rest);
    let a = quick h.a in let b = quick h.b in
    ghost_ (sorted_told h.a r; sorted_told h.b r);
    let o = merge a b in
    ghost_ (sorted_told (both a b) r; sorted_told l r;
      one_list o (sorted l) (fun t -> sorted_told (both a b) t; both_has a b t; sorted_told h.a t; sorted_told h.b t; deal_told l t; sorted_told l t));
    o
[@@decreases size l]
