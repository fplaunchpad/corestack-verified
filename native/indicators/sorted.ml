(* The middle of the sorted quotients, found by counting.

   The code does not sort. It counts the quotients that are at most v / 67_600 for some whole
   numbers v. These laws say between which counts the quotient at a place of the sorted list lies,
   and that all quotients between two neighbouring v are equal. *)
open Tools

(* {1 Definitions} *)

(* How many quotients of a list pass a test. *)
let[@def] rec many (ok : (quotient -> bool) @ total stateless) (l : quotient list) =
  match l with [] -> 0Z | x :: t -> Bigint.add (many ok t) (if ok x then 1Z else 0Z)

module Tests = struct
  open Bigint

  (* rise / steps <= v / 67_600 *)
  let[@def] up_to : int -> (quotient -> bool) @ total stateless =
    fun v x -> of_int x.rise * of_int 67_600 <= of_int v * of_int x.steps

  let[@def] any : (quotient -> bool) @ total stateless = fun _ -> true
  let[@def] below : quotient -> (quotient -> bool) @ total stateless = fun y x -> Big.less x y
  let[@def] not_above : quotient -> (quotient -> bool) @ total stateless = fun y x -> not (Big.less y x)

  (* Outside the bounds within which the code calculates. *)
  let[@def] bad : int -> (quotient -> bool) @ total stateless =
    fun top x -> of_int x.steps < of_int 1 || of_int 260 <= of_int x.steps || of_int x.rise < ~- (of_int 2 * of_int top) || of_int 2 * of_int top < of_int x.rise
end
open Tests

(* No quotient of the list is smaller than [x]. *)
let[@def] rec from (x : quotient) (l : quotient list) =
  match l with [] -> true | y :: t -> not (Big.less y x) && from x t

let[@def] rec sorted (l : quotient list) = match l with [] -> true | x :: t -> from x t && sorted t

(* {1 Counting} *)

let rec (many_range @ total) (ok : (quotient -> bool) @ total stateless) (l : quotient list) :
    {u : unit | Bigint.( >= ) (many ok l) 0Z && Bigint.( <= ) (many ok l) (size l)} =
  many_def ok l; size_def l;
  match l with [] -> () | _ :: t -> many_range ok t

(* When a thing that passes [f] passes [g] or [h], there are at most as many. *)
let rec (covered @ total) (f : (quotient -> bool) @ total stateless) (g : (quotient -> bool) @ total stateless) (h : (quotient -> bool) @ total stateless)
    (each : ((x : quotient) -> {u : unit | not (f x) || g x || h x}) @ total) (l : quotient list) :
    {u : unit | Bigint.( <= ) (many f l) (Bigint.add (many g l) (many h l))} =
  many_def f l; many_def g l; many_def h l;
  match l with [] -> () | x :: t -> each x; covered f g h each t

let rec (all_count @ total) (l : quotient list) : {u : unit | Bigint.equal (many any l) (size l)} =
  many_def any l; size_def l;
  match l with [] -> () | x :: t -> any_def x; all_count t

(* {1 Sorting} *)

let rec (insert_many @ total) (ok : (quotient -> bool) @ total stateless) (x : quotient) (l : quotient list) :
    {u : unit | Bigint.equal (many ok (insert x l)) (Bigint.add (many ok l) (if ok x then 1Z else 0Z)) && Bigint.equal (size (insert x l)) (Bigint.add (size l) 1Z)} =
  insert_def x l; many_def ok l; many_def ok (insert x l); size_def l; size_def (insert x l);
  many_def ok [x]; many_def ok []; size_def [x]; size_def [];
  match l with [] -> () | _ :: t -> insert_many ok x t

let rec (sort_many @ total) (ok : (quotient -> bool) @ total stateless) (l : quotient list) :
    {u : unit | Bigint.equal (many ok (sort l)) (many ok l) && Bigint.equal (size (sort l)) (size l)} =
  sort_def l;
  match l with [] -> () | x :: t -> many_def ok l; size_def l; sort_many ok t; insert_many ok x (sort t)

(* What the bounds say, and that at most is an order for quotients within them. *)
module Order = struct
  open Bigint

  let (times @ total) (x : t) (y : {y : t | x <= y}) (z : {z : t | of_int 0 < z}) : {u : unit | x * z <= y * z} = ()

  (* x <= y <= z *)
  let (chain @ total) (top : int) (x : {x : quotient | not ((bad top) x)}) (y : {y : quotient | not ((bad top) y) && not (Big.less y x)})
      (z : {z : quotient | not ((bad top) z) && not (Big.less z y)}) : {u : unit | not (Big.less z x)} =
    bad_def top x; bad_def top y; bad_def top z; Big.less_def y x; Big.less_def z y; Big.less_def z x;
    times (of_int x.rise * of_int y.steps) (of_int y.rise * of_int x.steps) (of_int z.steps);
    times (of_int y.rise * of_int z.steps) (of_int z.rise * of_int y.steps) (of_int x.steps);
    if of_int z.rise * of_int x.steps < of_int x.rise * of_int z.steps then
      times (of_int z.rise * of_int x.steps + of_int 1) (of_int x.rise * of_int z.steps) (of_int y.steps) else ()

  let (one_way @ total) (x : quotient) (y : {y : quotient | Big.less y x}) : {u : unit | not (Big.less x y)} =
    Big.less_def y x; Big.less_def x y
end

let rec (from_chain @ total) (top : int) (x : {x : quotient | not ((bad top) x)}) (y : {y : quotient | not ((bad top) y) && not (Big.less y x)})
    (l : {l : quotient list | Bigint.equal (many (bad top) l) 0Z && from y l}) : {u : unit | from x l} =
  from_def x l; from_def y l; many_def (bad top) l;
  match l with [] -> () | z :: t -> many_range (bad top) t; Order.chain top x y z; from_chain top x y t

let rec (from_insert @ total) (y : quotient) (x : {x : quotient | not (Big.less x y)}) (l : {l : quotient list | from y l}) :
    {u : unit | from y (insert x l)} =
  insert_def x l; from_def y l; from_def y (insert x l); from_def y [x]; from_def y [];
  match l with [] -> () | _ :: t -> from_insert y x t

let rec (insert_sorted @ total) (top : int) (x : {x : quotient | not ((bad top) x)})
    (l : {l : quotient list | Bigint.equal (many (bad top) l) 0Z && sorted l}) : {u : unit | sorted (insert x l)} =
  insert_def x l; sorted_def l; sorted_def (insert x l); sorted_def [x]; sorted_def []; from_def x []; many_def (bad top) l; from_def x l;
  match l with
  | [] -> ()
  | y :: t ->
    many_range (bad top) t;
    if Big.less y x then begin insert_sorted top x t; Order.one_way x y; from_insert y x t end
    else from_chain top x y t

let rec (sort_sorted @ total) (top : int) (l : {l : quotient list | Bigint.equal (many (bad top) l) 0Z}) : {u : unit | sorted (sort l)} =
  sort_def l; sorted_def [];
  match l with
  | [] -> ()
  | x :: t -> many_def (bad top) l; many_range (bad top) t; sort_many (bad top) t; sort_sorted top t; insert_sorted top x (sort t)

(* {1 The thing at a place} *)

let rec (nth_there @ total) (l : quotient list) (k : {k : Bigint.t | Bigint.( <= ) 0Z k && Bigint.( < ) k (size l)}) :
    {u : unit | match nth l k with Some _ -> true | None -> false} =
  nth_def l k; size_def l;
  match l with [] -> () | _ :: t -> if Bigint.equal k 0Z then () else nth_there t (Bigint.sub k 1Z)

(* A test that the thing at a place passes is passed at least once. *)
let rec (nth_counts @ total) (ok : (quotient -> bool) @ total stateless) (l : quotient list) (k : Bigint.t) (x : {x : quotient | nth l k === Some x && ok x}) :
    {u : unit | Bigint.( < ) 0Z (many ok l)} =
  nth_def l k; many_def ok l;
  match l with [] -> () | _ :: t -> many_range ok t; if Bigint.equal k 0Z then () else nth_counts ok t (Bigint.sub k 1Z) x

let rec (none_below @ total) (x : quotient) (l : {l : quotient list | from x l}) : {u : unit | Bigint.equal (many (below x) l) 0Z} =
  from_def x l; many_def (below x) l;
  match l with [] -> () | y :: t -> below_def x y; none_below x t

let rec (from_nth @ total) (x : quotient) (l : {l : quotient list | from x l}) (k : Bigint.t) (y : {y : quotient | nth l k === Some y}) :
    {u : unit | not (Big.less y x)} =
  from_def x l; nth_def l k;
  match l with [] -> () | _ :: t -> if Bigint.equal k 0Z then () else from_nth x t (Bigint.sub k 1Z) y

(* At most [k] things are smaller than the one at place [k], and more than [k] are not larger. *)
let rec (rank @ total) (l : {l : quotient list | sorted l}) (k : {k : Bigint.t | Bigint.( <= ) 0Z k}) (x : {x : quotient | nth l k === Some x}) :
    {u : unit | Bigint.( <= ) (many (below x) l) k && Bigint.( < ) k (many (not_above x) l)} =
  sorted_def l; nth_def l k; many_def (below x) l; many_def (not_above x) l;
  match l with
  | [] -> ()
  | y :: t ->
    many_range (not_above x) t; below_def x y; not_above_def x y; Big.less_def x x;
    if Bigint.equal k 0Z then none_below x t
    else begin from_nth y t (Bigint.sub k 1Z) x; rank t (Bigint.sub k 1Z) x end

(* {1 The grid} *)

module Grid = struct
  open Bigint

  let (below_grid @ total) (top : int) (v : int) (z : {z : quotient | not ((bad top) z) && (up_to v) z}) (x : quotient) :
      {u : unit | not ((not_above z) x) || (up_to v) x || (bad top) x} =
    bad_def top z; bad_def top x; up_to_def v z; up_to_def v x; not_above_def z x; Big.less_def z x;
    if (bad top) x || Big.less z x then ()
    else begin
      Order.times (of_int x.rise * of_int z.steps) (of_int z.rise * of_int x.steps) (of_int 67_600);
      Order.times (of_int z.rise * of_int 67_600) (of_int v * of_int z.steps) (of_int x.steps);
      if of_int v * of_int x.steps < of_int x.rise * of_int 67_600 then
        Order.times (of_int v * of_int x.steps + of_int 1) (of_int x.rise * of_int 67_600) (of_int z.steps) else ()
    end

  let (above_grid @ total) (top : int) (v : int) (z : {z : quotient | not ((bad top) z) && not ((up_to v) z)}) (x : quotient) :
      {u : unit | not ((up_to v) x) || (below z) x || (bad top) x} =
    bad_def top z; bad_def top x; up_to_def v z; up_to_def v x; below_def z x; Big.less_def x z;
    if (bad top) x || not ((up_to v) x) then ()
    else if of_int z.rise * of_int x.steps <= of_int x.rise * of_int z.steps then begin
      Order.times (of_int z.rise * of_int x.steps) (of_int x.rise * of_int z.steps) (of_int 67_600);
      Order.times (of_int x.rise * of_int 67_600) (of_int v * of_int x.steps) (of_int z.steps);
      Order.times (of_int v * of_int z.steps + of_int 1) (of_int z.rise * of_int 67_600) (of_int x.steps)
    end else ()

  (* Quotients in ((v - 1) / 67_600, v / 67_600] are equal: none is less than another. *)
  let (not_less @ total) (top : int) (v : int) (low : {low : int | of_int low = of_int v - of_int 1}) (x : {x : quotient | not ((bad top) x) && (up_to v) x && not ((up_to low) x)})
      (z : {z : quotient | not ((bad top) z) && (up_to v) z && not ((up_to low) z)}) : {u : unit | of_int z.rise * of_int x.steps <= of_int x.rise * of_int z.steps} =
    bad_def top z; bad_def top x; up_to_def v z; up_to_def low x;
    if of_int x.rise * of_int z.steps < of_int z.rise * of_int x.steps then begin
      let b = of_int x.steps in let d = of_int z.steps in
      Order.times (of_int v * b - b + of_int 1) (of_int x.rise * of_int 67_600) d;
      Order.times (of_int z.rise * of_int 67_600) (of_int v * d) b;
      Order.times b (of_int 259) d
    end else ()
end

(* The quotient at place [k] of the sorted list lies in ((v - 1) / 67_600, v / 67_600] when at most
   [k] quotients are up to the first number and more than [k] up to the second. *)
let (place @ total) (top : int) (l : {l : quotient list | Bigint.equal (many (bad top) l) 0Z}) (k : {k : Bigint.t | Bigint.( <= ) 0Z k})
    (low : {v : int | Bigint.( <= ) (many (up_to v) l) k}) (high : {v : int | Bigint.( < ) k (many (up_to v) l)})
    (z : {z : quotient | nth (sort l) k === Some z}) : {u : unit | not ((bad top) z) && (up_to high) z && not ((up_to low) z)} =
  let s = sort l in
  sort_sorted top l; sort_many (bad top) l; sort_many (up_to low) l; sort_many (up_to high) l; rank s k z;
  if (bad top) z then nth_counts (bad top) s k z
  else begin
    if (up_to low) z then covered (not_above z) (up_to low) (bad top) (fun x -> Grid.below_grid top low z x) s else ();
    if (up_to high) z then () else covered (up_to high) (below z) (bad top) (fun x -> Grid.above_grid top high z x) s
  end
