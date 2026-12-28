(* Numbers of groups sorted by merging, in the place of the insertion of rule_spec.ml. Both are the one sorted list that has these numbers, each once. *)
open Bigint
open Cell_spec
open Rule_spec

let[@def] rec rising (l : t list) : bool = match l with [] -> true | x :: rest -> (match rest with [] -> true | y :: _ -> before x y) && rising rest

(* {1 The order} *)

let (one_of @ total) (r : t) (s : t) : {u : unit | (before r s || before s r || r = s) && not (before r s && before s r) && not (before r s && r = s)} = before_def r s; before_def s r
let (through @ total) (r : t) (s : {s : t | before r s}) (t : {t : t | before s t}) : {u : unit | before r t} = before_def r s; before_def s t; before_def r t
(* What stands behind the first is after it. *)
let rec (least @ total) (x : t) (l : {l : t list | rising (x :: l)}) (r : {r : t | is_in r l}) : {u : unit | before x r && not (r = x)} =
  rising_def (x :: l); is_in_def r l; one_of x r; one_of r x;
  match l with [] -> () | y :: rest -> if r = y then () else begin rising_def l; least y rest r; through x y r end

(* {1 One list}  Two rising lists with the same numbers are the same. *)

let rec (one_list @ total) (a : {a : t list | rising a}) (b : {b : t list | rising b}) (alike : (r : t) -> {u : unit | is_in r a === is_in r b}) : {u : unit | a === b} =
  rising_def a; rising_def b;
  match a, b with
  | [], [] -> ()
  | x :: _, [] -> alike x; is_in_def x a; is_in_def x b
  | [], y :: _ -> alike y; is_in_def y a; is_in_def y b
  | x :: r, y :: s ->
    alike x; alike y; is_in_def x a; is_in_def x b; is_in_def y a; is_in_def y b; one_of x y;
    (if x = y then () else begin (if is_in x s then least y s x else ()); (if is_in y r then least x r y else ()) end);
    let tails (t : t) : {u : unit | is_in t r === is_in t s} = alike t; is_in_def t a; is_in_def t b; (if is_in t r then least x r t else ()); (if is_in t s then least y s t else ()) in
    one_list r s (fun t -> tails t)

(* {1 Insertion} *)

let rec (insert_has @ total) (r : t) (l : t list) (t : t) : {u : unit | is_in t (insert r l) === (t = r || is_in t l)} =
  insert_def r l; is_in_def t l; is_in_def t (insert r l); is_in_def t []; match l with [] -> is_in_def t [ r ] | x :: rest -> insert_has r rest t
let rec (insert_rises @ total) (r : t) (l : {l : t list | rising l}) : {u : unit | rising (insert r l)} =
  insert_def r l; rising_def l; rising_def (insert r l); rising_def [];
  match l with [] -> rising_def [ r ] | x :: rest -> one_of r x; insert_rises r rest; insert_def r rest
let rec (sorted_told @ total) (l : t list) (t : t) : {u : unit | rising (sorted l) && is_in t (sorted l) === is_in t l} =
  sorted_def l; is_in_def t l; rising_def []; match l with [] -> () | r :: rest -> sorted_told rest t; insert_has r (sorted rest) t; insert_rises r (sorted rest)

let rec (sorted_rises @ total) (l : t list) : {u : unit | rising (sorted l)} = sorted_def l; rising_def []; match l with [] -> () | r :: rest -> sorted_rises rest; insert_rises r (sorted rest)

(* {1 Merging} *)

let[@def] rec size (l : t list) : t = match l with [] -> 0Z | _ :: rest -> 1Z + size rest
let rec (size_up @ total) (l : t list) : {u : unit | 0Z <= size l} = size_def l; match l with [] -> () | _ :: r -> size_up r
(* Two halves, one number to each in turn. *)
type halves = { a : t list; b : t list }
let[@def] rec deal (l : t list) : halves = match l with [] -> { a = []; b = [] } | r :: rest -> let h = deal rest in { a = r :: h.b; b = h.a }
let rec (deal_told @ total) (l : t list) (t : t) : {u : unit | let h = deal l in is_in t l === (is_in t h.a || is_in t h.b) && size h.a + size h.b = size l && size h.b <= size h.a && size h.a <= size h.b + 1Z} =
  deal_def l; is_in_def t l; is_in_def t []; size_def l; size_def []; match l with [] -> () | r :: rest -> deal_told rest t; let h = deal rest in is_in_def t (r :: h.b); size_def (r :: h.b)
let[@def] rec both (a : t list) (b : t list) : t list = match a with [] -> b | r :: rest -> r :: both rest b
let rec (both_has @ total) (a : t list) (b : t list) (t : t) : {u : unit | is_in t (both a b) === (is_in t a || is_in t b)} = both_def a b; is_in_def t a; is_in_def t (both a b); match a with [] -> () | _ :: rest -> both_has rest b t
(* [x] is before all others of [l], or the same as some. *)
let (first_of @ total) (x : t) (l : t list) (more : {r : t list | rising (x :: r)}) (alike : (r : t) -> {u : unit | is_in r (x :: more) === is_in r l}) : {u : unit | x :: more === sorted l} = ghost_ (
  sorted_told l x; one_list (x :: more) (sorted l) (fun r -> alike r; sorted_told l r))
let (in_front @ total) (x : t) (r : t list) (alike : (y : t) -> {u : unit | not (is_in y r) || before x y}) : {u : unit | not (rising r) || rising (x :: r)} =
  rising_def (x :: r); match r with [] -> rising_def [] | y :: _ -> alike y; is_in_def y r
let rec (merge @ total) (a : {a : t list | rising a}) (b : {b : t list | rising b}) : {r : t list | r === sorted (both a b)} =
  ghost_ (rising_def a; rising_def b; size_def a; size_def b; sorted_rises (both a b));
  match a, b with
  | [], _ -> ghost_ (one_list b (sorted (both a b)) (fun t -> sorted_told (both a b) t; both_has a b t; is_in_def t a)); b
  | _, [] -> ghost_ (one_list a (sorted (both a b)) (fun t -> sorted_told (both a b) t; both_has a b t; is_in_def t b)); a
  | x :: r, y :: s ->
    ghost_ (size_up r; size_up s; one_of x y; one_of y x);
    if x = y then begin
      let more = merge r s in
      ghost_ (let l = both a b in sorted_told (both r s) x;
        in_front x more (fun t -> sorted_told (both r s) t; both_has r s t; (if is_in t r then least x r t else ()); if is_in t s then least y s t else ());
        first_of x l more (fun t -> is_in_def t (x :: more); sorted_told (both r s) t; both_has r s t; both_has a b t; is_in_def t a; is_in_def t b));
      x :: more end
    else if before x y then begin
      let more = merge r b in
      ghost_ (let l = both a b in sorted_told (both r b) x;
        in_front x more (fun t -> sorted_told (both r b) t; both_has r b t; (if is_in t r then least x r t else ()); is_in_def t b; if is_in t s then begin least y s t; through x y t end else ());
        first_of x l more (fun t -> is_in_def t (x :: more); sorted_told (both r b) t; both_has r b t; both_has a b t; is_in_def t a));
      x :: more end
    else begin
      let more = merge a s in
      ghost_ (let l = both a b in sorted_told (both a s) y;
        in_front y more (fun t -> sorted_told (both a s) t; both_has a s t; (if is_in t s then least y s t else ()); is_in_def t a; if is_in t r then begin least x r t; through y x t end else ());
        first_of y l more (fun t -> is_in_def t (y :: more); sorted_told (both a s) t; both_has a s t; both_has a b t; is_in_def t b));
      y :: more end
[@@decreases size a + size b]

let rec (quick @ total) (l : t list) : {r : t list | r === sorted l} =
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
