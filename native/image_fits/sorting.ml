(* A list of fractions in order, by merging. It is the list that frac_spec.ml makes by putting in one fraction after the other. Nothing here goes deeper for a
   longer list than halving it does, so a list of any length can be sorted on a small stack. *)
open Bigint
open Frac_spec
open Order_laws

let[@def] rec turned (a : frac list) (b : frac list) : frac list = match a with [] -> b | v :: r -> turned r (v :: b)
let rec (turned_twice @ total) (a : frac list) (b : frac list) : {u : unit | turned (turned a b) [] === turned b a} = turned_def a b; turned_def b a; match a with [] -> () | v :: r -> turned_twice r (v :: b); turned_def (v :: b) r

(* The fractions of [a] put into [b]. *)
let[@def] rec mixed (a : frac list) (b : frac list) : frac list = match a with [] -> b | v :: r -> put_in v (mixed r b)
let rec (mixed_from @ total) (x : frac) (a : {a : frac list | from_on x a}) (b : {b : frac list | from_on x b}) : {u : unit | from_on x (mixed a b)} =
  mixed_def a b; from_on_def x a; match a with [] -> () | v :: r -> mixed_from x r b; put_from x v (mixed r b)
let (in_front @ total) (v : frac) (l : {l : frac list | from_on v l}) : {u : unit | put_in v l === v :: l} = put_in_def v l; from_on_def v l; match l with [] -> () | w :: _ -> upto_def v w
(* A fraction that stands before all of [a] stays in front of them. *)
let rec (smallest_first @ total) (w : {w : frac | is_up w}) (v : {v : frac | is_up v && before w v}) (a : {a : frac list | all_up a && from_on v a}) (b : frac list) : {u : unit | mixed a (w :: b) === w :: mixed a b} =
  mixed_def a (w :: b); mixed_def a b; from_on_def v a; all_up_def a; one_first w v; upto_def w v; upto_def v w;
  match a with [] -> () | x :: r -> smallest_first w v r b; put_in_def x (w :: mixed r b); one_first w x; upto_def w x; upto_def x w; if before w x then () else begin in_a_row v x w; upto_def v w end
let rec (merge @ total) (a : {a : frac list | rising a && all_up a}) (b : {b : frac list | rising b && all_up b}) (done_ : frac list) : {r : frac list | r === turned (mixed a b) done_} =
  ghost_ (rising_def a; rising_def b; all_up_def a; all_up_def b; mixed_def a b; many_def a; many_def b; turned_def (mixed a b) done_);
  match a with
  | [] -> turned b done_
  | v :: a' ->
    (match b with
     | [] -> ghost_ (many_up a'; from_on_def v b; mixed_from v a' b; in_front v (mixed a' b)); merge a' b (v :: done_)
     | w :: b' ->
       ghost_ (many_up a'; many_up b'; from_on_def v a; one_first v w; upto_def v w; upto_def w v);
       if before w v then begin ghost_ (smallest_first w v a b'); merge a b' (w :: done_) end
       else begin ghost_ (lower_from v w b'; from_on_def v b; mixed_from v a' b; in_front v (mixed a' b)); merge a' b (v :: done_) end)
[@@decreases many a + many b]
let rec (mixed_up @ total) (a : {a : frac list | all_up a}) (b : {b : frac list | all_up b}) : {u : unit | all_up (mixed a b)} = mixed_def a b; all_up_def a; match a with [] -> () | v :: r -> mixed_up r b; put_up v (mixed r b)
let rec (mixed_put @ total) (v : {v : frac | is_up v}) (a : {a : frac list | all_up a}) (b : {b : frac list | all_up b}) : {u : unit | mixed (put_in v a) b === put_in v (mixed a b)} =
  put_in_def v a; mixed_def a b; mixed_def (v :: a) b; all_up_def a; match a with [] -> () | x :: r -> mixed_put v r b; mixed_def (x :: put_in v r) b; mixed_up r b; put_swap x v (mixed r b)

let[@def] rec joined (a : frac list) (b : frac list) : frac list = match a with [] -> b | v :: r -> v :: joined r b
let rec (joined_up @ total) (a : frac list) (b : frac list) : {u : unit | all_up (joined a b) === (all_up a && all_up b) && many (joined a b) = many a + many b} =
  joined_def a b; all_up_def a; all_up_def (joined a b); many_def a; many_def (joined a b); match a with [] -> () | _ :: r -> joined_up r b
let rec (mixed_orders @ total) (a : {a : frac list | all_up a}) (b : {b : frac list | all_up b}) : {u : unit | mixed (in_order a) (in_order b) === in_order (joined a b)} =
  in_order_def a; joined_def a b; in_order_def (joined a b); mixed_def [] (in_order b); all_up_def a; order_told b; match a with [] -> () | v :: r -> mixed_orders r b; order_told r; mixed_put v (in_order r) (in_order b)
let rec (joined_twice @ total) (a : frac list) (b : frac list) (c : frac list) : {u : unit | joined (joined a b) c === joined a (joined b c)} =
  joined_def a b; joined_def (joined a b) c; joined_def a (joined b c); match a with [] -> () | _ :: r -> joined_twice r b c
let rec (nothing_behind @ total) (a : frac list) (b : {b : frac list | many b = 0Z}) : {u : unit | joined a b === a} = joined_def a b; many_up b; match a with [] -> () | _ :: r -> nothing_behind r b

(* The first [n] fractions of a list in order, and the others. *)
type part = { sorted : frac list; others : frac list }
let[@def] is_part (l : frac list) (n : t) (p : part) (front : frac list) : bool @ ghost = ghost_ (p.sorted === in_order front && joined front p.others === l && many front = n)
type cut_ = { part : part; front : frac list @@ ghost }
let rec (sort_first @ total) (n : {n : t | 0Z <= n}) (l : {l : frac list | all_up l && n <= many l}) : {r : cut_ | is_part l n r.part r.front} =
  if n = 0Z then begin let r = { part = { sorted = []; others = l }; front = ghost_ [] } in ghost_ (is_part_def l n r.part r.front; in_order_def []; joined_def [] l; many_def []); r end
  else if n = 1Z then
    match l with
    | [] -> ghost_ (many_def l); { part = { sorted = []; others = l }; front = ghost_ [] }
    | v :: rest -> let s = [ v ] in let r = { part = { sorted = s; others = rest }; front = ghost_ s } in
      ghost_ (is_part_def l n r.part r.front; in_order_def s; in_order_def []; put_in_def v []; joined_def s rest; joined_def [] rest; many_def s; many_def []); r
  else begin
    let h = n / 2Z in let a = sort_first h l in
    ghost_ (is_part_def l h a.part a.front; joined_up a.front a.part.others);
    let b = sort_first (n - h) a.part.others in
    ghost_ (is_part_def a.part.others (n - h) b.part b.front; joined_up b.front b.part.others; order_told a.front; order_told b.front; let m = mixed a.part.sorted b.part.sorted in turned_twice m []; turned_def [] m);
    let r = { part = { sorted = turned (merge a.part.sorted b.part.sorted []) []; others = b.part.others }; front = ghost_ (joined a.front b.front) } in
    ghost_ (is_part_def a.part.others (n - h) b.part b.front; joined_twice a.front b.front b.part.others; joined_up a.front b.front; mixed_orders a.front b.front; is_part_def l n r.part r.front); r end
[@@decreases n]
let rec (count_on @ total) (l : frac list) (k : t) : {r : t | r = k + many l} = ghost_ (many_def l); match l with [] -> k | _ :: r -> count_on r (k + 1Z)
let (sorted_part @ total) (l : {l : frac list | all_up l}) (n : {n : t | n = many l}) : {r : frac list | r === in_order l} =
  ghost_ (many_up l); let r = sort_first n l in ghost_ (is_part_def l n r.part r.front; joined_up r.front r.part.others; nothing_behind r.front r.part.others); r.part.sorted

(* {1 The median} *)

let (quick_middle @ total) (l : {l : frac list | all_up l}) : {r : frac | r === middle l} = ghost_ (middle_def l); let k = count_on l 0Z in middle_in (sorted_part l k) k
