(* Features in_order by merging, in the place of the insertion of largest_spec.ml. Both are the one in_order list that has these features, each once. *)
open Bigint
open Largest_spec

let[@def] rec is_in (f : feature) (l : feature list) : bool = match l with [] -> false | g :: rest -> same f g || is_in f rest
let (same_is @ total) (f : feature) (g : feature) : {u : unit | same f g === (f === g)} = same_def f g

let[@def] rec rising (l : feature list) : bool = match l with [] -> true | x :: rest -> (match rest with [] -> true | y :: _ -> is_before x y) && rising rest

(* {1 The order} *)

let (one_of @ total) (r : feature) (s : feature) : {u : unit | (is_before r s || is_before s r || same r s) && not (is_before r s && is_before s r) && not (is_before r s && same r s) && same r s === (r === s)} = is_before_def r s; is_before_def s r; same_def r s; same_def s r
let (through @ total) (r : feature) (s : {s : feature | is_before r s}) (t : {t : feature | is_before s t}) : {u : unit | is_before r t} = is_before_def r s; is_before_def s t; is_before_def r t
(* What stands behind the first is after it. *)
let rec (least @ total) (x : feature) (l : {l : feature list | rising (x :: l)}) (r : {r : feature | is_in r l}) : {u : unit | is_before x r && not (same r x)} =
  rising_def (x :: l); is_in_def r l; one_of x r; one_of r x;
  match l with [] -> () | y :: rest -> one_of r y; if same r y then () else begin rising_def l; least y rest r; through x y r end

(* {1 One list}  Two rising lists with the same features are the same. *)

let rec (one_list @ total) (a : {a : feature list | rising a}) (b : {b : feature list | rising b}) (alike : (r : feature) -> {u : unit | is_in r a === is_in r b}) : {u : unit | a === b} =
  rising_def a; rising_def b;
  match a, b with
  | [], [] -> ()
  | x :: _, [] -> same_is x x; alike x; is_in_def x a; is_in_def x b
  | [], y :: _ -> same_is y y; alike y; is_in_def y a; is_in_def y b
  | x :: r, y :: s ->
    alike x; alike y; same_is x x; same_is y y; same_is x y; same_is y x; is_in_def x a; is_in_def x b; is_in_def y a; is_in_def y b; one_of x y;
    let _ : {u : unit | x === y} = if same x y then () else begin one_of y x; (if is_in x s then least y s x else ()); (if is_in y r then least x r y else ()) end in
    let tails (t : feature) : {u : unit | is_in t r === is_in t s} = one_of x y; one_of t x; one_of t y; alike t; is_in_def t a; is_in_def t b; (if is_in t r then least x r t else ()); (if is_in t s then least y s t else ()) in
    one_list r s (fun t -> tails t)

(* {1 Insertion} *)

let rec (insert_has @ total) (r : feature) (l : feature list) (t : feature) : {u : unit | is_in t (insert r l) === (same t r || is_in t l)} =
  insert_def r l; one_of t r; is_in_def t l; is_in_def t (insert r l); is_in_def t []; match l with [] -> is_in_def t [ r ] | x :: rest -> one_of r x; one_of t x; insert_has r rest t
let rec (insert_rises @ total) (r : feature) (l : {l : feature list | rising l}) : {u : unit | rising (insert r l)} =
  insert_def r l; rising_def l; rising_def (insert r l); rising_def [];
  match l with [] -> rising_def [ r ] | x :: rest -> one_of r x; insert_rises r rest; insert_def r rest
let rec (order_told @ total) (l : feature list) (t : feature) : {u : unit | rising (in_order l) && is_in t (in_order l) === is_in t l} =
  in_order_def l; is_in_def t l; rising_def []; match l with [] -> () | r :: rest -> order_told rest t; insert_has r (in_order rest) t; insert_rises r (in_order rest)

let rec (order_rises @ total) (l : feature list) : {u : unit | rising (in_order l)} = in_order_def l; rising_def []; match l with [] -> () | r :: rest -> order_rises rest; insert_rises r (in_order rest)

(* {1 Merging} *)

let[@def] rec extent (l : feature list) : t = match l with [] -> 0Z | _ :: rest -> 1Z + extent rest
let rec (extent_up @ total) (l : feature list) : {u : unit | 0Z <= extent l} = extent_def l; match l with [] -> () | _ :: r -> extent_up r
(* Two halves, one number to each in turn. *)
type halves = { a : feature list; b : feature list }
let[@def] rec deal (l : feature list) : halves = match l with [] -> { a = []; b = [] } | r :: rest -> let h = deal rest in { a = r :: h.b; b = h.a }
let rec (deal_told @ total) (l : feature list) (t : feature) : {u : unit | let h = deal l in is_in t l === (is_in t h.a || is_in t h.b) && extent h.a + extent h.b = extent l && extent h.b <= extent h.a && extent h.a <= extent h.b + 1Z} =
  deal_def l; is_in_def t l; is_in_def t []; extent_def l; extent_def []; match l with [] -> () | r :: rest -> deal_told rest t; let h = deal rest in is_in_def t (r :: h.b); extent_def (r :: h.b)
let[@def] rec both (a : feature list) (b : feature list) : feature list = match a with [] -> b | r :: rest -> r :: both rest b
let rec (both_has @ total) (a : feature list) (b : feature list) (t : feature) : {u : unit | is_in t (both a b) === (is_in t a || is_in t b)} = both_def a b; is_in_def t a; is_in_def t (both a b); match a with [] -> () | _ :: rest -> both_has rest b t
(* [x] is before all others of [l], or the same as some. *)
let (first_of @ total) (x : feature) (l : feature list) (more : {r : feature list | rising (x :: r)}) (alike : (r : feature) -> {u : unit | is_in r (x :: more) === is_in r l}) : {u : unit | x :: more === in_order l} = ghost_ (
  order_told l x; one_list (x :: more) (in_order l) (fun r -> alike r; order_told l r))
let (in_front @ total) (x : feature) (r : feature list) (alike : (y : feature) -> {u : unit | not (is_in y r) || is_before x y}) : {u : unit | not (rising r) || rising (x :: r)} =
  rising_def (x :: r); match r with [] -> rising_def [] | y :: _ -> same_is y y; alike y; is_in_def y r
let rec (merge @ total) (a : {a : feature list | rising a}) (b : {b : feature list | rising b}) : {r : feature list | r === in_order (both a b)} =
  ghost_ (rising_def a; rising_def b; extent_def a; extent_def b; order_rises (both a b));
  match a, b with
  | [], _ -> ghost_ (one_list b (in_order (both a b)) (fun t -> order_told (both a b) t; both_has a b t; is_in_def t a)); b
  | _, [] -> ghost_ (one_list a (in_order (both a b)) (fun t -> order_told (both a b) t; both_has a b t; is_in_def t b)); a
  | x :: r, y :: s ->
    ghost_ (extent_up r; extent_up s; one_of x y; one_of y x; same_is x x; same_is y y);
    if same x y then begin
      let more = merge r s in
      ghost_ (let l = both a b in order_told (both r s) x;
        in_front x more (fun t -> one_of t x; one_of t y; order_told (both r s) t; both_has r s t; (if is_in t r then least x r t else ()); if is_in t s then least y s t else ());
        first_of x l more (fun t -> one_of t x; one_of t y; is_in_def t (x :: more); order_told (both r s) t; both_has r s t; both_has a b t; is_in_def t a; is_in_def t b));
      x :: more end
    else if is_before x y then begin
      let more = merge r b in
      ghost_ (let l = both a b in order_told (both r b) x;
        in_front x more (fun t -> one_of t x; one_of t y; order_told (both r b) t; both_has r b t; (if is_in t r then least x r t else ()); is_in_def t b; if is_in t s then begin least y s t; through x y t end else ());
        first_of x l more (fun t -> one_of t x; one_of t y; is_in_def t (x :: more); order_told (both r b) t; both_has r b t; both_has a b t; is_in_def t a));
      x :: more end
    else begin
      let more = merge a s in
      ghost_ (let l = both a b in order_told (both a s) y;
        in_front y more (fun t -> one_of t x; one_of t y; order_told (both a s) t; both_has a s t; (if is_in t s then least y s t else ()); is_in_def t a; if is_in t r then begin least x r t; through y x t end else ());
        first_of y l more (fun t -> one_of t x; one_of t y; is_in_def t (y :: more); order_told (both a s) t; both_has a s t; both_has a b t; is_in_def t b));
      y :: more end
[@@decreases extent a + extent b]

let rec (quick @ total) (l : feature list) : {r : feature list | r === in_order l} =
  ghost_ (in_order_def l; extent_def l);
  match l with
  | [] -> []
  | [ r ] -> ghost_ (in_order_def []; insert_def r []); l
  | r :: s :: rest ->
    let h = deal l in ghost_ (deal_told l r; extent_def (s :: rest); extent_up rest);
    let a = quick h.a in let b = quick h.b in
    ghost_ (order_told h.a r; order_told h.b r);
    let o = merge a b in
    ghost_ (order_told (both a b) r; order_told l r;
      one_list o (in_order l) (fun t -> order_told (both a b) t; both_has a b t; order_told h.a t; order_told h.b t; deal_told l t; order_told l t));
    o
[@@decreases extent l]
