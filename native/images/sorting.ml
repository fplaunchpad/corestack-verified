(* A list of numbers in order, by merging. It is the list that figure_spec.ml makes by inserting one number after the other. *)
open Bigint
open Figure_spec
open Rank_laws

let rec (long_up @ total) (l : t list) : {u : unit | 0Z <= long_ l} = long__def l; match l with [] -> () | _ :: r -> long_up r
(* The numbers of [a] inserted into [b]. *)
let[@def] rec mixed (a : t list) (b : t list) : t list = match a with [] -> b | v :: rest -> insert v (mixed rest b)
let rec (mixed_from @ total) (x : t) (a : {a : t list | from_on x a}) (b : {b : t list | from_on x b}) : {u : unit | from_on x (mixed a b)} =
  mixed_def a b; from_on_def x a; match a with [] -> () | v :: rest -> mixed_from x rest b; insert_from x v (mixed rest b)
let (in_front @ total) (v : t) (l : {l : t list | from_on v l}) : {u : unit | insert v l === v :: l} = insert_def v l; from_on_def v l
(* A number that is smaller than all of [a] stays in front of them. *)
let rec (smallest_first @ total) (w : t) (v : {v : t | w < v}) (a : {a : t list | from_on v a}) (b : t list) : {u : unit | mixed a (w :: b) === w :: mixed a b} =
  mixed_def a (w :: b); mixed_def a b; from_on_def v a; match a with [] -> () | x :: rest -> smallest_first w v rest b; insert_def x (w :: mixed rest b)
let rec (merge @ total) (a : {a : t list | rising a}) (b : {b : t list | rising b}) : {r : t list | r === mixed a b} =
  ghost_ (rising_def a; rising_def b; mixed_def a b; long__def a; long__def b);
  match a with
  | [] -> b
  | v :: a' ->
    (match b with
     | [] -> ghost_ (long_up a'; from_on_def v b; mixed_from v a' b; in_front v (mixed a' b)); let more = merge a' b in v :: more
     | w :: b' ->
       ghost_ (long_up a'; long_up b'; from_on_def v a);
       if v <= w then begin ghost_ (lower_from v w b'; from_on_def v b; mixed_from v a' b; in_front v (mixed a' b)); let more = merge a' b in v :: more end
       else begin ghost_ (smallest_first w v a b'); let more = merge a b' in w :: more end)
[@@decreases long_ a + long_ b]

(* Two numbers can be inserted in either order. *)
let rec (insert_swap @ total) (v : t) (w : t) (l : t list) : {u : unit | insert v (insert w l) === insert w (insert v l)} =
  insert_def v l; insert_def w l; insert_def v []; insert_def w []; insert_def v [ w ]; insert_def w [ v ];
  match l with [] -> () | x :: r -> insert_swap v w r; insert_def v (w :: l); insert_def w (v :: l); insert_def v (x :: insert w r); insert_def w (x :: insert v r)
let rec (mixed_insert @ total) (v : t) (a : t list) (b : t list) : {u : unit | mixed (insert v a) b === insert v (mixed a b)} =
  insert_def v a; mixed_def a b; mixed_def (v :: a) b; match a with [] -> () | x :: rest -> mixed_insert v rest b; mixed_def (x :: insert v rest) b; insert_swap x v (mixed rest b)

let[@def] rec joined (a : t list) (b : t list) : t list = match a with [] -> b | v :: rest -> v :: joined rest b
let rec (mixed_orders @ total) (a : t list) (b : t list) : {u : unit | mixed (in_order a) (in_order b) === in_order (joined a b)} =
  in_order_def a; joined_def a b; in_order_def (joined a b); mixed_def [] (in_order b); match a with [] -> () | v :: rest -> mixed_orders rest b; mixed_insert v (in_order rest) (in_order b)

(* The first [n] numbers of a list in order, and the others. *)
type part = { sorted : t list; others : t list }
let[@def] is_part (l : t list) (n : t) (p : part) (front : t list) : bool @ ghost = ghost_ (p.sorted === in_order front && joined front p.others === l && long_ front = n)
type cut_ = { part : part; front : t list @@ ghost }
let rec (joined_twice @ total) (a : t list) (b : t list) (c : t list) : {u : unit | joined (joined a b) c === joined a (joined b c) && long_ (joined a b) = long_ a + long_ b} =
  joined_def a b; joined_def (joined a b) c; joined_def a (joined b c); long__def a; long__def (joined a b); match a with [] -> () | _ :: r -> joined_twice r b c
let (long_parts @ total) (a : t list) (b : t list) : {u : unit | long_ (joined a b) = long_ a + long_ b} = joined_twice a b []
let rec (nothing_behind @ total) (a : t list) (b : {b : t list | long_ b = 0Z}) : {u : unit | joined a b === a} = joined_def a b; long__def b; match b with _ :: r -> long_up r | [] -> (match a with [] -> () | _ :: r -> nothing_behind r b)
let rec (sort_first @ total) (n : {n : t | 0Z <= n}) (l : {l : t list | n <= long_ l}) : {r : cut_ | is_part l n r.part r.front} =
  if n = 0Z then begin let r = { part = { sorted = []; others = l }; front = ghost_ [] } in ghost_ (is_part_def l n r.part r.front; in_order_def []; joined_def [] l; long__def []); r end
  else if n = 1Z then
    match l with
    | [] -> ghost_ (long__def l); { part = { sorted = []; others = l }; front = ghost_ [] }
    | v :: rest -> let s = [ v ] in let r = { part = { sorted = s; others = rest }; front = ghost_ s } in
      ghost_ (is_part_def l n r.part r.front; in_order_def s; in_order_def []; insert_def v []; joined_def s rest; joined_def [] rest; long__def s; long__def []); r
  else begin
    let h = n / 2Z in let a = sort_first h l in
    ghost_ (is_part_def l h a.part a.front; long_parts a.front a.part.others);
    let b = sort_first (n - h) a.part.others in
    ghost_ (is_part_def a.part.others (n - h) b.part b.front; order_rises a.front; order_rises b.front);
    let r = { part = { sorted = merge a.part.sorted b.part.sorted; others = b.part.others }; front = ghost_ (joined a.front b.front) } in
    ghost_ (is_part_def a.part.others (n - h) b.part b.front; joined_twice a.front b.front b.part.others; mixed_orders a.front b.front; is_part_def l n r.part r.front); r end
[@@decreases n]
(* All of them. *)
let (quick_order @ total) (l : t list) : {r : t list | r === in_order l} =
  ghost_ (long_up l); let n = long_ l in let r = sort_first n l in ghost_ (is_part_def l n r.part r.front; long_parts r.front r.part.others; nothing_behind r.front r.part.others); r.part.sorted
