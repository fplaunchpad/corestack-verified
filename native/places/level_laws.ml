(* The two statements of section 7 have the same level and the same crossings. *)
open Form_spec
open Shapes_plain
open Middle_plain
module S = Shape_spec
module T = Middle_spec
module P = Plain_shapes

(* {1 The latitude that is sought is the only one of its kind} *)

let[@def] rec there (y : Bigint.t) (l : side list) : bool = match l with [] -> false | s :: later -> Bigint.equal y (big s.a.y) || there y later
let rec (as_told @ total) (s : sought) (y : Bigint.t) (l : {l : side list | as_all s y l}) (z : {z : Bigint.t | there z l}) : {u : unit | at_least_as s y z} =
  as_all_def s y l; there_def z l; match l with [] -> () | t :: later -> if Bigint.equal z (big t.a.y) then () else as_told s y later z
let rec (found_told @ total) (s : sought) (all : side list) (y : {y : Bigint.t | there y all && can_be s y && as_all s y all}) (l : side list) (fact : ((z : {z : Bigint.t | there z l}) -> {u : unit | there z all})) :
    {u : unit | match found s all l with None -> not (there y l) | Some r -> r = y} =
  found_def s all l; there_def y l;
  match l with
  | [] -> ()
  | t :: later ->
    let r = big t.a.y in
    if can_be s r && as_all s r all then begin there_def r l; fact r; as_told s r all y; as_told s y all r; at_least_as_def s r y; at_least_as_def s y r end
    else found_told s all y later (fun z -> there_def z l; fact z)
let (seek_told @ total) (s : sought) (l : side list) (y : {y : Bigint.t | there y l && can_be s y && as_all s y l}) : {u : unit | seek s l === Some y} = seek_def s l; found_told s l y l (fun z -> ())
let[@def] rec none_can (s : sought) (l : side list) : bool = match l with [] -> true | t :: later -> not (can_be s (big t.a.y)) && none_can s later
let rec (none_found @ total) (s : sought) (all : side list) (l : {l : side list | none_can s l}) : {u : unit | found s all l === None} = found_def s all l; none_can_def s l; match l with [] -> () | _ :: later -> none_found s all later

(* {1 What the definition works out is of that kind}  [m] has the edges of the sides [l]. *)

let (height_told @ total) (s : side) (e : {e : S.edge | s.a === e.S.from && s.b === e.S.upto}) : {u : unit | T.height e = big s.a.y} = T.height_def e; P.corner_told s.a
let rec (weaker @ total) (s : sought) (y : Bigint.t) (z : {z : Bigint.t | (match s with Lowest -> Bigint.( <= ) z y | Highest -> Bigint.( <= ) y z | Below _ -> Bigint.( <= ) y z | Above _ -> Bigint.( <= ) z y)}) (l : {l : side list | as_all s y l}) : {u : unit | as_all s z l} =
  as_all_def s y l; as_all_def s z l; match l with [] -> () | t :: later -> at_least_as_def s y (big t.a.y); at_least_as_def s z (big t.a.y); weaker s y z later
let rec (ends_told @ total) (l : side list) (m : {m : S.edge list | P.same_sides l m}) (y : Bigint.t) :
    {u : unit | let lo = T.lowest m y in let hi = T.highest m y in Bigint.( <= ) lo y && Bigint.( <= ) y hi && (lo = y || there lo l) && (hi = y || there hi l) && as_all Lowest lo l && as_all Highest hi l} =
  P.same_sides_def l m; T.lowest_def m y; T.highest_def m y; let lo = T.lowest m y in let hi = T.highest m y in there_def lo l; there_def hi l; as_all_def Lowest lo l; as_all_def Highest hi l;
  match l with [] -> () | s :: later -> (match m with [] -> () | e :: more ->
    height_told s e; let h = T.height e in ends_told later more (if Bigint.( < ) h y then h else y); ends_told later more (if Bigint.( < ) y h then h else y); at_least_as_def Lowest lo h; at_least_as_def Highest hi h)
let rec (sides_of_mid @ total) (l : side list) (m : {m : S.edge list | P.same_sides l m}) (mid : Bigint.t) :
    {u : unit | (match T.below m mid with None -> none_can (Below mid) l | Some y -> there y l && can_be (Below mid) y && as_all (Below mid) y l)
      && (match T.above m mid with None -> none_can (Above mid) l | Some y -> there y l && can_be (Above mid) y && as_all (Above mid) y l)} =
  P.same_sides_def l m; T.below_def m mid; T.above_def m mid; none_can_def (Below mid) l; none_can_def (Above mid) l;
  match l with [] -> () | s :: later -> (match m with [] -> () | e :: more ->
    height_told s e; let h = T.height e in sides_of_mid later more mid; let b = Below mid in let a = Above mid in can_be_def b h; can_be_def a h; at_least_as_def b h h; at_least_as_def a h h;
    as_all_def b h l; as_all_def a h l; there_def h l;
    let rec (all_of_none @ total) (s : sought) (y : Bigint.t) (l : {l : side list | (match s with Below _ -> true | Above _ -> true | _ -> false) && none_can s l}) : {u : unit | as_all s y l} =
      none_can_def s l; as_all_def s y l; match l with [] -> () | t :: later -> at_least_as_def s y (big t.a.y); all_of_none s y later in
    (match T.below more mid with None -> all_of_none b h later | Some y -> there_def y l; as_all_def b y l; at_least_as_def b y h; if Bigint.( <= ) y h then weaker b y h later else ());
    (match T.above more mid with None -> all_of_none a h later | Some y -> there_def y l; as_all_def a y l; at_least_as_def a y h; if Bigint.( <= ) h y then weaker a y h later else ()))
let (level_told @ total) (l : side list) (m : {m : S.edge list | P.same_sides l m}) : {u : unit | level l === T.level m} =
  level_def l; T.level_def m; P.same_sides_def l m;
  match l with
  | [] -> seek_def Lowest l; found_def Lowest l l
  | s :: later ->
    (match m with [] -> () | e :: more ->
      height_told s e; let h = T.height e in ends_told later more h; let lo = T.lowest more h in let hi = T.highest more h in
      there_def lo l; there_def hi l; as_all_def Lowest lo l; as_all_def Highest hi l; at_least_as_def Lowest lo h; at_least_as_def Highest hi h; can_be_def Lowest lo; can_be_def Highest hi; seek_told Lowest l lo; seek_told Highest l hi;
      let mid = Bigint.add lo hi in sides_of_mid l m mid; seek_def (Below mid) l; seek_def (Above mid) l;
      (match T.below m mid with None -> none_found (Below mid) l l | Some y -> seek_told (Below mid) l y);
      (match T.above m mid with None -> none_found (Above mid) l l | Some y -> seek_told (Above mid) l y))

(* {1 The crossings} *)

let[@def] cut (x : A.place) : A.fraction = { A.n = x.A.above; d = x.A.below }
let[@def] rec cuts (l : A.place list) : A.fraction list = match l with [] -> [] | x :: later -> cut x :: cuts later
let (mean @ total) (ax : Bigint.t) (ay : Bigint.t) (bx : Bigint.t) (by_ : Bigint.t) (t : Bigint.t) :
    {u : unit | let m = Bigint.mul in let s = Bigint.sub in let v = s t (m 2Z ay) in let w = s (m 2Z by_) t in let n = Bigint.add (m ax w) (m bx v) in
      let r = m 2Z (s by_ ay) in Bigint.add v w = r && Bigint.add (m ax r) (m (s t (m 2Z ay)) (s bx ax)) = n && Bigint.add (m bx (m 2Z (s ay by_))) (m (s t (m 2Z by_)) (s ax bx)) = Bigint.neg n && m 2Z (s ay by_) = Bigint.neg r} = ()
let rec (crossed_told @ total) (t : Bigint.t) (l : side list) (m : {m : S.edge list | P.same_sides l m}) : {u : unit | crossed t l === cuts (T.crossings t m)} =
  P.same_sides_def l m; crossed_def t l; T.crossings_def t m; cuts_def (T.crossings t m);
  match l with [] -> () | s :: later -> (match m with [] -> () | e :: more ->
    crossed_told t later more; crossing_def t s; P.corner_told s.a; P.corner_told s.b; mean (big s.a.x) (big s.a.y) (big s.b.x) (big s.b.y) t;
    T.at_level_def t e.S.from e.S.upto; T.at_level_def t e.S.upto e.S.from; cut_def (T.at_level t e.S.from e.S.upto); cut_def (T.at_level t e.S.upto e.S.from))
