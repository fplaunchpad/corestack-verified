(* Features put in order by merging, in the place of the insertion of named_spec.ml. Both are the one list in this order that has these features, each once. The proofs are those of
   sorting.ml in native/watershed_texts, for fractions and with [k], which is the order that is asked for. *)
open Bigint
open Named_spec

let[@def] rec is_in (f : feature) (l : feature list) : bool = match l with [] -> false | g :: rest -> same f g || is_in f rest
let (same_is @ total) (f : feature) (g : feature) : {u : unit | same f g === (f === g)} = same_def f g

let[@def] rec rising (k : t) (l : feature list) : bool = match l with [] -> true | x :: rest -> (match rest with [] -> true | y :: _ -> is_before k x y) && rising k rest

(* {1 The order} *)

(* Of three areas, when the second is not above the first and the third not above the second. *)
let (sizes_through @ total) (r : feature) (s : {s : feature | not (larger s r)}) (t : {t : feature | not (larger t s)}) :
    {u : unit | not (larger t r) && (not (larger r s || larger s t) || larger r t)} =
  larger_def s r; larger_def t s; larger_def t r; larger_def r s; larger_def s t; larger_def r t;
  let times_ (c : {c : t | 0Z < c}) (x : t) (y : t) : {u : unit | (x <= y) === (x * c <= y * c) && (x < y) === (x * c < y * c)} =
    let _ : {u : unit | y * c - x * c = (y - x) * c} = () in if x < y then (let _ : {u : unit | 0Z < (y - x) * c} = () in ()) else (let _ : {u : unit | (y - x) * c <= 0Z} = () in ()) in
  let a = s.amount * r.over in let b = r.amount * s.over in let c = t.amount * s.over in let d = s.amount * t.over in
  times_ t.over a b; times_ r.over c d; times_ s.over (t.amount * r.over) (r.amount * t.over);
  let _ : {u : unit | a * t.over = d * r.over && b * t.over = (r.amount * t.over) * s.over && c * r.over = (t.amount * r.over) * s.over} = () in ()
let (one_of @ total) (k : t) (r : feature) (s : feature) :
    {u : unit | (is_before k r s || is_before k s r || same r s) && not (is_before k r s && is_before k s r) && not (is_before k r s && same r s) && same r s === (r === s)} =
  is_before_def k r s; is_before_def k s r; same_def r s; same_def s r; larger_def r s; larger_def s r
let (through @ total) (k : t) (r : feature) (s : {s : feature | is_before k r s}) (t : {t : feature | is_before k s t}) : {u : unit | is_before k r t} =
  is_before_def k r s; is_before_def k s t; is_before_def k r t; larger_def r s; larger_def s r; larger_def s t; larger_def t s; if k <> 1Z then sizes_through r s t else ()
(* What stands behind the first is after it. *)
let rec (least @ total) (k : t) (x : feature) (l : {l : feature list | rising k (x :: l)}) (r : {r : feature | is_in r l}) : {u : unit | is_before k x r && not (same r x)} =
  rising_def k (x :: l); is_in_def r l; one_of k x r; one_of k r x;
  match l with [] -> () | y :: rest -> one_of k r y; if same r y then () else begin rising_def k l; least k y rest r; through k x y r end

(* {1 One list}  Two rising k lists with the same features are the same. *)

let rec (one_list @ total) (k : t) (a : {a : feature list | rising k a}) (b : {b : feature list | rising k b}) (alike : (r : feature) -> {u : unit | is_in r a === is_in r b}) : {u : unit | a === b} =
  rising_def k a; rising_def k b;
  match a, b with
  | [], [] -> ()
  | x :: _, [] -> same_is x x; alike x; is_in_def x a; is_in_def x b
  | [], y :: _ -> same_is y y; alike y; is_in_def y a; is_in_def y b
  | x :: r, y :: s ->
    alike x; alike y; same_is x x; same_is y y; same_is x y; same_is y x; is_in_def x a; is_in_def x b; is_in_def y a; is_in_def y b; one_of k x y;
    let _ : {u : unit | x === y} = if same x y then () else begin one_of k y x; (if is_in x s then least k y s x else ()); (if is_in y r then least k x r y else ()) end in
    let tails (t : feature) : {u : unit | is_in t r === is_in t s} = one_of k x y; one_of k t x; one_of k t y; alike t; is_in_def t a; is_in_def t b; (if is_in t r then least k x r t else ()); (if is_in t s then least k y s t else ()) in
    one_list k r s (fun t -> tails t)

(* {1 Insertion} *)

let rec (insert_has @ total) (k : t) (r : feature) (l : feature list) (t : feature) : {u : unit | is_in t (insert k r l) === (same t r || is_in t l)} =
  insert_def k r l; one_of k t r; is_in_def t l; is_in_def t (insert k r l); is_in_def t []; match l with [] -> is_in_def t [ r ] | x :: rest -> one_of k r x; one_of k t x; insert_has k r rest t
let rec (insert_rises @ total) (k : t) (r : feature) (l : {l : feature list | rising k l}) : {u : unit | rising k (insert k r l)} =
  insert_def k r l; rising_def k l; rising_def k (insert k r l); rising_def k [];
  match l with [] -> rising_def k [ r ] | x :: rest -> one_of k r x; insert_rises k r rest; insert_def k r rest
let rec (order_told @ total) (k : t) (l : feature list) (t : feature) : {u : unit | rising k (in_order k l) && is_in t (in_order k l) === is_in t l} =
  in_order_def k l; is_in_def t l; rising_def k []; match l with [] -> () | r :: rest -> order_told k rest t; insert_has k r (in_order k rest) t; insert_rises k r (in_order k rest)

let rec (order_rises @ total) (k : t) (l : feature list) : {u : unit | rising k (in_order k l)} = in_order_def k l; rising_def k []; match l with [] -> () | r :: rest -> order_rises k rest; insert_rises k r (in_order k rest)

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
let (first_of @ total) (k : t) (x : feature) (l : feature list) (more : {r : feature list | rising k (x :: r)}) (alike : (r : feature) -> {u : unit | is_in r (x :: more) === is_in r l}) : {u : unit | x :: more === in_order k l} = ghost_ (
  order_told k l x; one_list k (x :: more) (in_order k l) (fun r -> alike r; order_told k l r))
let (in_first_place @ total) (k : t) (x : feature) (r : feature list) (alike : (y : feature) -> {u : unit | not (is_in y r) || is_before k x y}) : {u : unit | not (rising k r) || rising k (x :: r)} =
  rising_def k (x :: r); match r with [] -> rising_def k [] | y :: _ -> same_is y y; alike y; is_in_def y r
let rec (merge @ total) (k : t) (a : {a : feature list | rising k a}) (b : {b : feature list | rising k b}) : {r : feature list | r === in_order k (both a b)} =
  ghost_ (rising_def k a; rising_def k b; extent_def a; extent_def b; order_rises k (both a b));
  match a, b with
  | [], _ -> ghost_ (one_list k b (in_order k (both a b)) (fun t -> order_told k (both a b) t; both_has a b t; is_in_def t a)); b
  | _, [] -> ghost_ (one_list k a (in_order k (both a b)) (fun t -> order_told k (both a b) t; both_has a b t; is_in_def t b)); a
  | x :: r, y :: s ->
    ghost_ (extent_up r; extent_up s; one_of k x y; one_of k y x; same_is x x; same_is y y);
    if same x y then begin
      let more = merge k r s in
      ghost_ (let l = both a b in order_told k (both r s) x;
        in_first_place k x more (fun t -> one_of k t x; one_of k t y; order_told k (both r s) t; both_has r s t; (if is_in t r then least k x r t else ()); if is_in t s then least k y s t else ());
        first_of k x l more (fun t -> one_of k t x; one_of k t y; is_in_def t (x :: more); order_told k (both r s) t; both_has r s t; both_has a b t; is_in_def t a; is_in_def t b));
      x :: more end
    else if is_before k x y then begin
      let more = merge k r b in
      ghost_ (let l = both a b in order_told k (both r b) x;
        in_first_place k x more (fun t -> one_of k t x; one_of k t y; order_told k (both r b) t; both_has r b t; (if is_in t r then least k x r t else ()); is_in_def t b; if is_in t s then begin least k y s t; through k x y t end else ());
        first_of k x l more (fun t -> one_of k t x; one_of k t y; is_in_def t (x :: more); order_told k (both r b) t; both_has r b t; both_has a b t; is_in_def t a));
      x :: more end
    else begin
      let more = merge k a s in
      ghost_ (let l = both a b in order_told k (both a s) y;
        in_first_place k y more (fun t -> one_of k t x; one_of k t y; order_told k (both a s) t; both_has a s t; (if is_in t s then least k y s t else ()); is_in_def t a; if is_in t r then begin least k x r t; through k y x t end else ());
        first_of k y l more (fun t -> one_of k t x; one_of k t y; is_in_def t (y :: more); order_told k (both a s) t; both_has a s t; both_has a b t; is_in_def t b));
      y :: more end
[@@decreases extent a + extent b]

let rec (quick @ total) (k : t) (l : feature list) : {r : feature list | r === in_order k l} =
  ghost_ (in_order_def k l; extent_def l);
  match l with
  | [] -> []
  | [ r ] -> ghost_ (in_order_def k []; insert_def k r []); l
  | r :: s :: rest ->
    let h = deal l in ghost_ (deal_told l r; extent_def (s :: rest); extent_up rest);
    let a = quick k h.a in let b = quick k h.b in
    ghost_ (order_told k h.a r; order_told k h.b r);
    let o = merge k a b in
    ghost_ (order_told k (both a b) r; order_told k l r;
      one_list k o (in_order k l) (fun t -> order_told k (both a b) t; both_has a b t; order_told k h.a t; order_told k h.b t; deal_told l t; order_told k l t));
    o
[@@decreases extent l]
