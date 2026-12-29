(* The two statements of section 8 say the same. One fact comes from Lean, as the argument [grow]: the bound for half a metre more grows with the metres. *)
open Form_spec
open Shapes_plain
open Nearest_plain
module S = Shape_spec
module T = Nearest_spec
module Q = Sphere_spec
module P = Plain_shapes

(* {1 Rounding} *)

let (last_told @ total) (u : unit) : {u : unit | farthest () = Q.last_metre () && Q.last_metre () = 20_015_114Z} = farthest_def (); Q.last_metre_def ()
(* From [m] on it is the first number at which the distance is not surely more. *)
let rec (from_told @ total) (g : Bigint.t) (m : {m : Bigint.t | Bigint.( <= ) m (farthest ())}) (n : {n : Bigint.t | Bigint.( <= ) m n && Bigint.( < ) n (farthest ())}) :
    {u : unit | let r = metres_from g m in Bigint.( <= ) m r && Bigint.( <= ) r (farthest ()) && (r = farthest () || not (Q.beyond g r)) && (not (Bigint.( < ) n r) || Q.beyond g n)} =
  metres_from_def g m; if m = farthest () then () else if Q.beyond g m then (if m = n then (if Bigint.add m 1Z = farthest () then metres_from_def g (Bigint.add m 1Z) else from_told g (Bigint.add m 1Z) (Bigint.add m 1Z)) else from_told g (Bigint.add m 1Z) n) else ()
[@@decreases if Bigint.( < ) m (farthest ()) then Bigint.sub (farthest ()) m else 0Z]
let (metres_told @ total) (g : Bigint.t) (n : {n : Bigint.t | Bigint.( <= ) 0Z n && Bigint.( < ) n (farthest ())}) :
    {u : unit | let r = metres g in Bigint.( <= ) 0Z r && Bigint.( <= ) r (farthest ()) && (r = farthest () || not (Q.beyond g r)) && (not (Bigint.( < ) n r) || Q.beyond g n)} = metres_def g; last_told (); from_told g 0Z n
(* A longer line has no smaller number. *)
let (metres_grow @ total) (g : Bigint.t) (h : {h : Bigint.t | Bigint.( <= ) g h}) : {u : unit | Bigint.( <= ) (metres g) (metres h)} =
  last_told (); metres_told g 0Z; metres_told h 0Z; let r = metres h in if Bigint.( < ) r (metres g) then begin metres_told g r; Q.beyond_def g r; Q.beyond_def h r end else ()

type grow = (d : {d : Bigint.t | Bigint.( <= ) 0Z d}) -> (e : {e : Bigint.t | Bigint.( < ) d e && Bigint.( < ) e (Q.last_metre ())}) -> {u : unit | Bigint.( < ) (Q.step d) (Q.step e)}
let (later_beyond @ total) (grow : grow) (g : Bigint.t) (d : {d : Bigint.t | Bigint.( <= ) 0Z d}) (e : {e : Bigint.t | Bigint.( <= ) d e && Bigint.( < ) e (Q.last_metre ())}) : {u : unit | not (Q.beyond g e) || Q.beyond g d} =
  Q.beyond_def g d; Q.beyond_def g e; Q.one_def (); if d = e then () else grow d e
let (only_metres @ total) (grow : grow) (g : Bigint.t) (m : {m : Bigint.t | T.is_metres g m}) : {u : unit | m = metres g} =
  T.is_metres_def g m; last_told (); let r = metres g in metres_told g 0Z;
  if Bigint.( < ) m r then metres_told g m else if Bigint.( < ) r m then later_beyond grow g r (Bigint.sub m 1Z) else ()
let rec (search_told @ total) (g : Bigint.t) (low : {low : Bigint.t | Bigint.( <= ) 0Z low && (low = 0Z || Q.beyond g (Bigint.sub low 1Z))})
    (high : {high : Bigint.t | Bigint.( <= ) low high && Bigint.( <= ) high (Q.last_metre ()) && (high = Q.last_metre () || not (Q.beyond g high))}) : {u : unit | T.is_metres g (T.search g low high)} =
  T.search_def g low high; T.is_metres_def g low;
  if Bigint.( <= ) high low then () else let m = Bigint.div (Bigint.add low high) 2Z in if Q.beyond g m then search_told g (Bigint.add m 1Z) high else search_told g low m
[@@decreases if Bigint.( < ) low high then Bigint.sub high low else 0Z]
let (metres_same @ total) (grow : grow) (g : Bigint.t) : {u : unit | T.metres g = metres g} =
  T.metres_def g; last_told (); (if T.is_metres g (Guess_spec.metres g) then () else search_told g 0Z (Q.last_metre ())); only_metres grow g (T.metres g)
(* The rounded distance can be [m] exactly when it is at most [m]. *)
let (can_told @ total) (grow : grow) (g : Bigint.t) (m : {m : Bigint.t | Bigint.( <= ) 0Z m && Bigint.( <= ) m (farthest ())}) : {u : unit | T.can_be g m = Bigint.( <= ) (metres g) m} =
  T.can_be_def g m; last_told (); metres_told g 0Z; if m = farthest () then () else begin metres_told g m; if Bigint.( <= ) (metres g) m then later_beyond grow g (metres g) m else () end
let (doubt_told @ total) (g : Bigint.t) (m : Bigint.t) : {u : unit | in_doubt g m = not (T.is_sure g m)} = in_doubt_def g m; T.is_sure_def g m; last_told ()

(* {1 The facilities of a class} *)

let (straight_told @ total) (p : corner) (q : corner) : {u : unit | straight p q = T.gap (T.spot p) (T.spot q)} =
  straight_def p q; T.spot_def p; T.spot_def q; P.corner_told p; P.corner_told q; let a = T.spot p in let b = T.spot q in T.gap_def a b; Q.gap_def a.T.a a.T.b a.T.c b.T.a b.T.b b.T.c
let rec (class_told @ total) (grow : grow) (p : corner) (k : int) (i : int) (l : line list) (m : {m : Bigint.t | Bigint.( <= ) 0Z m && Bigint.( <= ) m (farthest ())}) :
    {u : unit | let s = T.spot p in let f = T.of_class k i l in let at = T.at_metres s m f in
      (match T.least s f with None -> smallest p k l === None && f === [] | Some g -> smallest p k l === Some (metres g) && (match f with [] -> false | _ -> true))
      && (match smallest p k l with None -> true | Some n -> Bigint.( < ) m n || (match at with [] -> false | _ -> true))
      && (match smallest p k l with Some n when Bigint.( < ) n m -> true | _ ->
            some_doubt p k l m = not (T.all_sure s m at) && how_many_at p k l m = Region_laws.long at && first_at p k l m i = (match at with [] -> 0 | h :: _ -> h.T.line))} =
  let s = T.spot p in let f = T.of_class k i l in T.of_class_def k i l; T.least_def s f; smallest_def p k l; T.at_metres_def s m f; some_doubt_def p k l m; how_many_at_def p k l m; first_at_def p k l m i;
  let at = T.at_metres s m f in T.all_sure_def s m at; Region_laws.long_def at;
  match l with
  | [] -> ()
  | h :: later ->
    class_told grow p k (i + 1) later m; in_class_def k h; has_def k h;
    (match h.place with
     | At q ->
       straight_told p q; let g = straight p q in can_told grow g m; doubt_told g m;
       (match T.least s (T.of_class k (i + 1) later) with None -> () | Some x -> metres_grow (if Bigint.( < ) x g then x else g) (if Bigint.( < ) x g then g else x))
     | _ -> ())
let (four_told @ total) (state : Bigint.t) (line : Bigint.t) (m : Bigint.t option) (tie : Bigint.t) (r : cell list) : {u : unit | four state line m tie r = (r === T.cells state line (match m with None -> S.M | Some m -> S.N m) tie)} =
  four_def state line m tie r; T.cells_def state line (match m with None -> S.M | Some m -> S.N m) tie;
  match r with [] -> () | a :: more -> Site_laws.says_told a state; (match more with [] -> () | b :: more -> Site_laws.says_told b line; (match more with [] -> () | c :: more -> Site_laws.says_told c 0Z; (match m with None -> () | Some m -> Site_laws.says_told c m); (match more with [] -> () | d :: _ -> Site_laws.says_told d tie)))
let (row_told @ total) (grow : grow) (p : corner) (k : int) (l : line list) (r : cell list) : {u : unit | row_says (At p) k l r = (r === T.nearest_of (T.spot p) (T.of_class k 1 l))} =
  row_says_def (At p) k l r; let s = T.spot p in let f = T.of_class k 1 l in T.nearest_of_def s f; last_told ();
  match T.least s f with
  | None -> class_told grow p k 1 l 0Z; four_told 2Z 0Z None 0Z r
  | Some g ->
    metres_same grow g; metres_told g 0Z; let m = metres g in class_told grow p k 1 l m; let at = T.at_metres s m f in Region_laws.long_def at;
    four_told 4Z 0Z None 0Z r; four_told 2Z 0Z None 0Z r;
    let i = first_at p k l m 1 in P.big_told i; four_told 1Z (big i) (Some m) (if Bigint.( < ) 1Z (how_many_at p k l m) then 1Z else 0Z) r;
    (match at with [] -> () | _ :: more -> Region_laws.long_def more; Region_laws.long_told more; (match more with [] -> () | _ :: x -> Region_laws.long_told x))

let rec (classes_told @ total) (grow : grow) (f : place) (k : {k : int | 1 <= k}) (last : {last : int | last <= 1_000}) (l : line list) (a : cell list list) (rest : cell list list) :
    {u : unit | let on (r : cell list list) : cell list list = (match f with At p -> T.for_spot (T.spot p) (T.classes k last l) r | _ -> T.for_none (T.classes k last l) r) in
      (match classes_say f k last l a with None -> true | Some r -> a === on r) && (not (a === on rest) || classes_say f k last l a === Some rest)} =
  classes_say_def f k last l a; let c = T.classes k last l in T.classes_def k last l; T.for_none_def c rest;
  (match f with At p -> T.for_spot_def (T.spot p) c rest | _ -> ());
  (match classes_say f k last l a with None -> () | Some r -> T.for_none_def c r; (match f with At p -> T.for_spot_def (T.spot p) c r | _ -> ()));
  if k <= last then
    (match a with [] -> () | r :: more -> classes_told grow f (k + 1) last l more rest; (match f with At p -> row_told grow p k l r | _ -> row_says_def f k l r; four_told 3Z 0Z None 0Z r))
  else ()
[@@decreases let k : int = k in let last : int = last in if k <= last then last - k + 1 else 0]
let rec (answers_told @ total) (grow : grow) (last : {last : int | last <= 1_000}) (l : line list) (m : line list) (a : cell list list) : {u : unit | answers last l m a = (a === T.places m (T.classes 1 last l))} =
  answers_def last l m a; let c = T.classes 1 last l in T.places_def m c;
  match m with [] -> () | h :: later ->
    let rest = T.places later c in classes_told grow h.place 1 last l a rest; answers_told grow last l later rest; (match classes_say h.place 1 last l a with None -> () | Some r -> answers_told grow last l later r)
