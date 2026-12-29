(* The first with the second, the third with the fourth: in a sorted list these are the pieces that are known by counting. *)
open Shapes_plain
open Middle_plain
open Level_laws
open Sort_laws
module A = Area_spec

(* Two fractions of one value have the same order with others. *)
let (alike_order @ total) (x : {x : A.fraction | real x}) (y : {y : A.fraction | real y && same x y}) (z : {z : A.fraction | real z}) : {u : unit | is_more x z = is_more y z && is_more z x = is_more z y && same x z = same y z && same z x = same z y} =
  three_ways x y z

(* {1 A sorted list seen from [w]} *)

let rec (up_least @ total) (w : A.fraction) (l : A.fraction list) : {u : unit | Bigint.( <= ) 0Z (up_to w l)} = up_to_def w l; match l with [] -> () | _ :: later -> up_least w later
let rec (none_up @ total) (y : {y : A.fraction | real y}) (w : {w : A.fraction | real w && is_more y w}) (l : {l : A.place list | fine l && from y l}) : {u : unit | up_to w (cuts l) = 0Z && not (amid w (cuts l))} =
  fine_def l; from_def y l; cuts_def l; up_to_def w (cuts l); amid_def w (cuts l); match l with [] -> () | z :: later -> three_ways (cut z) y w; none_up y w later
let rec (some_up @ total) (w : {w : A.fraction | real w}) (l : {l : A.place list | fine l && from w l && Bigint.( < ) 0Z (up_to w (cuts l))}) : {u : unit | amid w (cuts l)} =
  fine_def l; from_def w l; cuts_def l; up_to_def w (cuts l); amid_def w (cuts l); match l with [] -> () | z :: later -> order_told w (cut z); if same w (cut z) then () else some_up w later
let rec (none_between @ total) (w : A.fraction) (e : A.fraction) (l : {l : A.place list | from e l}) : {u : unit | not (some_between w e (cuts l))} =
  from_def e l; cuts_def l; some_between_def w e (cuts l); match l with [] -> () | _ :: later -> none_between w e later

let rec (from_same @ total) (x : {x : A.fraction | real x}) (y : {y : A.fraction | real y && same x y}) (l : {l : A.place list | fine l && from x l}) : {u : unit | from y l} =
  fine_def l; from_def x l; from_def y l; match l with [] -> () | z :: later -> alike_order x y (cut z); from_same x y later
let[@def] rec pair_in (w : A.fraction) (e : A.fraction) (l : A.place list) : bool =
  match l with [] -> false | x :: later -> (match later with [] -> false | y :: rest -> (same w (cut x) && same e (cut y) && is_more (cut y) (cut x)) || pair_in w e rest)
let (two_more @ total) (n : Bigint.t) : {u : unit | odd (Bigint.add n 2Z) = odd n && odd 1Z && not (odd 0Z)} = odd_def (Bigint.add n 2Z); odd_def n; odd_def 1Z; odd_def 0Z
let rec (pair_told @ total) (w : {w : A.fraction | real w}) (e : {e : A.fraction | real e}) (l : {l : A.place list | fine l && ordered l}) :
    {u : unit | let c = cuts l in pair_in w e l = (is_piece c w e && amid w c && amid e c)} =
  let c = cuts l in pair_in_def w e l; cuts_def l; is_piece_def c w e; some_between_def w e c; up_to_def w c; amid_def w c; amid_def e c; fine_def l; ordered_def l; two_more 0Z; order_told w e;
  match l with
  | [] -> ()
  | x :: later ->
    let r = cuts later in cuts_def later; up_to_def w r; some_between_def w e r; amid_def w r; amid_def e r; fine_def later; ordered_def later; from_def (cut x) later; let a = cut x in three_ways w e a;
    (match later with
     | [] -> ()
     | y :: rest ->
       let b = cut y in let q = cuts rest in three_ways w e b; three_ways a b w; three_ways a b e; pair_told w e rest; is_piece_def q w e; up_least w q; two_more (up_to w q);
       if is_more b w then begin
         none_up b w rest;
         if same w a then (if same e b then begin from_same b e rest; none_between w e rest end else if is_more b e then none_up b e rest else ()) else () end
       else if same w b then begin from_same b w rest; if Bigint.( < ) 0Z (up_to w q) then some_up w rest else () end
       else ())
