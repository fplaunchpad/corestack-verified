(* Sorting of ../overlaps/area_spec.ml: the sorted list is in order, and has as many places at or west of each longitude, and the same ones. *)
open Shapes_plain
open Middle_plain
open Level_laws
module A = Area_spec
module P = Plain_shapes

(* {1 The order of fractions} *)

let[@def] real (x : A.fraction) : bool = Bigint.( < ) 0Z x.A.d
let[@def] same (x : A.fraction) (y : A.fraction) : bool = not (is_more x y) && not (is_more y x)
let (order_told @ total) (x : A.fraction) (y : A.fraction) :
    {u : unit | is_more x y = Bigint.( < ) (Bigint.mul y.A.n x.A.d) (Bigint.mul x.A.n y.A.d) && same x y = (Bigint.mul y.A.n x.A.d = Bigint.mul x.A.n y.A.d) && not (is_more x y && is_more y x) && same x y = same y x && (same x y || is_more x y || is_more y x)} =
  is_more_def x y; is_more_def y x; same_def x y; same_def y x
(* a >= b and b >= c. *)
let (chain @ total) (a : {x : A.fraction | real x}) (b : {x : A.fraction | real x}) (c : {x : A.fraction | real x}) :
    {u : unit | is_more b a || is_more c b || (not (is_more c a) && (is_more a c || (same a b && same b c && same a c)) && (not (is_more a b || is_more b c) || is_more a c))} =
  real_def a; real_def b; real_def c; order_told a b; order_told b c; order_told a c; order_told b a; order_told c b; order_told c a;
  if is_more b a || is_more c b then ()
  else begin
    let an = a.A.n in let ad = a.A.d in let bn = b.A.n in let bd = b.A.d in let cn = c.A.n in let cd = c.A.d in let m = Bigint.mul in
    let ab = m an bd in let ba = m bn ad in let bc = m bn cd in let cb = m cn bd in let ac = m an cd in let ca = m cn ad in
    let _ : {u : unit | Bigint.( <= ) ba ab && Bigint.( <= ) cb bc} = () in Site_laws.three an ad bn bd cn cd;
    let _ : {u : unit | Bigint.( <= ) ca ac && ((ba = ab && cb = bc) || Bigint.( < ) ca ac)} = () in () end

(* All that the order says of three fractions. *)
let (three_ways @ total) (a : {x : A.fraction | real x}) (b : {x : A.fraction | real x}) (c : {x : A.fraction | real x}) :
    {u : unit | not (is_more a b && is_more b a) && same a b = (not (is_more a b) && not (is_more b a)) && same b a = same a b && not (is_more a c && is_more c a) && same a c = (not (is_more a c) && not (is_more c a)) && same c a = same a c
      && not (is_more b c && is_more c b) && same b c = (not (is_more b c) && not (is_more c b)) && same c b = same b c
      && (is_more b a || is_more c b || (not (is_more c a) && (not (is_more a b || is_more b c) || is_more a c))) && (is_more c a || is_more b c || (not (is_more b a) && (not (is_more a c || is_more c b) || is_more a b)))
      && (is_more a b || is_more c a || (not (is_more c b) && (not (is_more b a || is_more a c) || is_more b c))) && (is_more c b || is_more a c || (not (is_more a b) && (not (is_more b c || is_more c a) || is_more b a)))
      && (is_more a c || is_more b a || (not (is_more b c) && (not (is_more c a || is_more a b) || is_more c b))) && (is_more b c || is_more a b || (not (is_more a c) && (not (is_more c b || is_more b a) || is_more c a)))} =
  let o (x : A.fraction) (y : A.fraction) : {u : unit | not (is_more x y && is_more y x) && same x y = (not (is_more x y) && not (is_more y x)) && same y x = same x y} = same_def x y; same_def y x; order_told x y in
  o a b; o b c; o a c; chain a b c; chain a c b; chain b a c; chain b c a; chain c a b; chain c b a

(* {1 Places in order} *)

let[@def] rec fine (l : A.place list) : bool = match l with [] -> true | x :: later -> real (cut x) && fine later
let[@def] rec from (x : A.fraction) (l : A.place list) : bool = match l with [] -> true | y :: later -> not (is_more x (cut y)) && from x later
let[@def] rec ordered (l : A.place list) : bool = match l with [] -> true | x :: later -> from (cut x) later && ordered later
let[@def] rec amid (x : A.fraction) (l : A.fraction list) : bool = match l with [] -> false | y :: later -> same x y || amid x later
let (before_told @ total) (x : A.place) (y : A.place) : {u : unit | A.before x y = not (is_more (cut x) (cut y))} = A.before_def x y; cut_def x; cut_def y; is_more_def (cut x) (cut y)
let rec (from_west_of @ total) (x : {x : A.fraction | real x}) (y : {y : A.fraction | real y && not (is_more x y)}) (l : {l : A.place list | fine l && from y l}) : {u : unit | from x l} =
  fine_def l; from_def y l; from_def x l; match l with [] -> () | z :: later -> chain (cut z) y x; from_west_of x y later

let rec (merged_told @ total) (x : A.fraction) (a : {l : A.place list | fine l && ordered l}) (b : {l : A.place list | fine l && ordered l}) :
    {u : unit | let m = A.merged a b in fine m && ordered m && from x m = (from x a && from x b) && up_to x (cuts m) = Bigint.add (up_to x (cuts a)) (up_to x (cuts b)) && amid x (cuts m) = (amid x (cuts a) || amid x (cuts b))} =
  A.merged_def a b; let m = A.merged a b in fine_def a; fine_def b; fine_def m; ordered_def a; ordered_def b; ordered_def m; from_def x a; from_def x b; from_def x m; cuts_def a; cuts_def b; cuts_def m;
  up_to_def x (cuts a); up_to_def x (cuts b); up_to_def x (cuts m); amid_def x (cuts a); amid_def x (cuts b); amid_def x (cuts m);
  match a with
  | [] -> ()
  | p :: a_later ->
    (match b with
     | [] -> ()
     | q :: b_later ->
       A.size_def a; A.size_def b; A.size_least a_later; A.size_least b_later; before_told p q;
       if A.before p q then begin merged_told x a_later b; merged_told (cut p) a_later b; from_def (cut p) b; from_west_of (cut p) (cut q) b_later end
       else begin merged_told x a b_later; merged_told (cut q) a b_later; from_def (cut q) a; order_told (cut p) (cut q); from_west_of (cut q) (cut p) a_later end)
[@@decreases Bigint.add (A.size a) (A.size b)]

(* {1 Lists of such lists} *)

let[@def] rec all_ordered (l : A.place list list) : bool = match l with [] -> true | a :: later -> fine a && ordered a && all_ordered later
let[@def] rec ups (x : A.fraction) (l : A.place list list) : Bigint.t = match l with [] -> 0Z | a :: later -> Bigint.add (up_to x (cuts a)) (ups x later)
let[@def] rec amidst (x : A.fraction) (l : A.place list list) : bool = match l with [] -> false | a :: later -> amid x (cuts a) || amidst x later
let rec (by_two_told @ total) (x : A.fraction) (l : {l : A.place list list | all_ordered l}) : {u : unit | let m = A.merged_by_two l in all_ordered m && ups x m = ups x l && amidst x m = amidst x l} =
  A.merged_by_two_def l; let m = A.merged_by_two l in all_ordered_def l; all_ordered_def m; ups_def x l; ups_def x m; amidst_def x l; amidst_def x m; all_ordered_def []; ups_def x []; amidst_def x [];
  match l with [] -> () | a :: later -> (match later with [] -> () | b :: rest -> all_ordered_def later; ups_def x later; amidst_def x later; merged_told x a b; by_two_told x rest)
let rec (all_told @ total) (x : A.fraction) (l : {l : A.place list list | all_ordered l}) : {u : unit | let m = A.all_merged l in fine m && ordered m && up_to x (cuts m) = ups x l && amid x (cuts m) = amidst x l} =
  A.all_merged_def l; all_ordered_def l; ups_def x l; amidst_def x l; match l with [] -> fine_def []; ordered_def []; cuts_def []; up_to_def x []; amid_def x [] | a :: later -> all_told x later; merged_told x a (A.all_merged later)
let rec (rounds_told @ total) (x : A.fraction) (rounds : Bigint.t) (l : {l : A.place list list | all_ordered l}) : {u : unit | let m = A.merged_in rounds l in fine m && ordered m && up_to x (cuts m) = ups x l && amid x (cuts m) = amidst x l} =
  A.merged_in_def rounds l; if Bigint.( < ) 0Z rounds then begin by_two_told x l; rounds_told x (Bigint.sub rounds 1Z) (A.merged_by_two l) end else all_told x l
[@@decreases if Bigint.( < ) 0Z rounds then rounds else 0Z]
let rec (single_told @ total) (x : A.fraction) (l : {l : A.place list | fine l}) : {u : unit | let m = A.single l in all_ordered m && ups x m = up_to x (cuts l) && amidst x m = amid x (cuts l)} =
  A.single_def l; let m = A.single l in fine_def l; all_ordered_def m; ups_def x m; amidst_def x m; cuts_def l; up_to_def x (cuts l); amid_def x (cuts l);
  match l with [] -> () | p :: later -> single_told x later; let o = [ p ] in fine_def o; fine_def []; ordered_def o; ordered_def []; from_def (cut p) []; cuts_def o; cuts_def []; up_to_def x (cuts o); up_to_def x []; amid_def x (cuts o); amid_def x []
let (sorted_told @ total) (x : A.fraction) (l : {l : A.place list | fine l}) : {u : unit | let m = A.sorted l in fine m && ordered m && up_to x (cuts m) = up_to x (cuts l) && amid x (cuts m) = amid x (cuts l)} =
  A.sorted_def l; single_told x l; rounds_told x 24Z (A.single l)
let rec (crossings_fine @ total) (t : Bigint.t) (m : Shape_spec.edge list) : {u : unit | fine (Middle_spec.crossings t m)} =
  Middle_spec.crossings_def t m; fine_def (Middle_spec.crossings t m);
  match m with [] -> () | e :: later ->
    crossings_fine t later; let a = e.Shape_spec.from in let b = e.Shape_spec.upto in Middle_spec.at_level_def t a b; Middle_spec.at_level_def t b a; cut_def (Middle_spec.at_level t a b); cut_def (Middle_spec.at_level t b a); real_def (cut (Middle_spec.at_level t a b)); real_def (cut (Middle_spec.at_level t b a))
