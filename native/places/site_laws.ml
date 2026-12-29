(* The two statements of section 4 say the same. *)
open Form_spec
open Shapes_plain
open Site_plain
module S = Shape_spec
module R = Region_spec
module L = Region_laws
module T = Site_spec
module P = Plain_shapes
module G = Plain_regions

let rec (corner_told @ total) (l : corner list list) : {u : unit | some_corner l = T.ring_corner l} = some_corner_def l; T.ring_corner_def l; match l with [] -> () | _ :: later -> corner_told later
let rec (somewhere_told @ total) (o : outline) : {u : unit | somewhere o = T.has_corner o} = somewhere_def o; T.has_corner_def o; match o with [] -> () | p :: later -> corner_told p; somewhere_told later
let (place_told @ total) (f : place) : {u : unit | has_place f = T.is_somewhere f} = has_place_def f; T.is_somewhere_def f; match f with Shape o -> somewhere_told o | _ -> ()

let[@def] region_of (v : int) (l : line list) : R.region = { R.number = v; first = R.place_of v l 0; shape = R.all_parts v l }
let[@def] met_of (pick : int) (f : place) (l : line list) (v : int) : T.met = T.met pick f (region_of v l)
let (met_told @ total) (pick : int) (f : place) (l : line list) (v : int) :
    {u : unit | let m = met_of pick f l v in m.T.of_ === region_of v l && m.T.much === lies f l v && P.good m.T.much && m.T.can = can pick f l v} =
  met_of_def pick f l v; let g = region_of v l in region_of_def v l; T.met_def pick f g; T.amount_def f g.R.shape; T.touches_def f g.R.shape; lies_def f l v; meets_def f l v; can_def pick f l v; G.land_told v l;
  one_def (); none_def (); S.nothing_def (); T.whole_def (); P.is_some_told (lies f l v); P.good_def (one ()); P.good_def (none ());
  match f with Nowhere -> () | At p -> P.in_told p g.R.shape; P.point_touching_told p g.R.shape | Shape o -> P.both_told o g.R.shape; P.touching_told o g.R.shape
let (own_told @ total) (f : place) : {u : unit | all_of f === T.own f && P.good (T.own f)} =
  all_of_def f; T.own_def f; one_def (); none_def (); S.nothing_def (); T.whole_def (); P.good_def (one ()); P.good_def (none ()); match f with Shape o -> P.size_told o | _ -> ()

(* {1 The order of the watersheds} *)

let rec (place_of_told @ total) (v : int) (l : line list) (i : {i : int | 0 <= i && Bigint.( <= ) (Bigint.add (Bigint.of_int i) (L.long l)) 1_000_000_000_000Z}) :
    {u : unit | if R.has_number v l then i <= R.place_of v l i && R.place_of v l i <= 1_000_000_000_000 else R.place_of v l i = -1} =
  R.has_number_def v l; R.place_of_def v l i; L.long_def l; match l with [] -> () | _ :: later -> L.long_told later; place_of_told v later (i + 1)
let rec (earlier_told @ total) (v : int) (w : {w : int | w <> v}) (l : {l : line list | R.has_number v l && R.has_number w l}) (i : {i : int | 0 <= i && Bigint.( <= ) (Bigint.add (Bigint.of_int i) (L.long l)) 1_000_000_000_000Z}) :
    {u : unit | earlier v w l = (R.place_of v l i < R.place_of w l i) && R.place_of v l i <> R.place_of w l i} =
  R.has_number_def v l; R.has_number_def w l; R.place_of_def v l i; R.place_of_def w l i; earlier_def v w l; L.long_def l;
  match l with [] -> () | h :: later ->
    L.long_told later; G.has_told v h; G.has_told w h; R.is_numbered_def v h; R.is_numbered_def w h; place_of_told v later (i + 1); place_of_told w later (i + 1); if has v h || has w h then () else earlier_told v w later (i + 1)

let[@def] ahead (a : Area_spec.fraction) (b : Area_spec.fraction) : bool = S.larger a b
(* a > b >= c, a >= b > c, or a >= b >= c. *)
let (three @ total) (an : Bigint.t) (ad : {d : Bigint.t | Bigint.( < ) 0Z d}) (bn : Bigint.t) (bd : {d : Bigint.t | Bigint.( < ) 0Z d}) (cn : Bigint.t)
    (cd : {d : Bigint.t | Bigint.( < ) 0Z d && Bigint.( <= ) (Bigint.mul bn ad) (Bigint.mul an bd) && Bigint.( <= ) (Bigint.mul cn bd) (Bigint.mul bn d)}) :
    {u : unit | Bigint.( <= ) (Bigint.mul cn ad) (Bigint.mul an cd) && ((Bigint.mul bn ad = Bigint.mul an bd && Bigint.mul cn bd = Bigint.mul bn cd) || Bigint.( < ) (Bigint.mul cn ad) (Bigint.mul an cd))} =
  let m = Bigint.mul in let p = m bn ad in let q = m an bd in let r = m cn bd in let s = m bn cd in
  let up (x : Bigint.t) (y : {y : Bigint.t | Bigint.( <= ) x y}) (k : {k : Bigint.t | Bigint.( < ) 0Z k}) : {u : unit | Bigint.( <= ) (m x k) (m y k) && (x = y || Bigint.( < ) (m x k) (m y k))} = () in
  up p q cd; up r s ad; let _ : {u : unit | m p cd = m s ad && m q cd = m (m an cd) bd && m r ad = m (m cn ad) bd} = () in
  if Bigint.( < ) (m an cd) (m cn ad) then up (m an cd) (m cn ad) bd else if m an cd = m cn ad then () else ()
let (three_told @ total) (a : {f : Area_spec.fraction | P.good f}) (b : {f : Area_spec.fraction | P.good f}) (c : {f : Area_spec.fraction | P.good f}) :
    {u : unit | (S.larger b a || S.larger c b || (not (S.larger c a) && ((not (S.larger a b) && not (S.larger b c)) || S.larger a c)))} =
  P.good_def a; P.good_def b; P.good_def c; S.larger_def b a; S.larger_def c b; S.larger_def c a; S.larger_def a b; S.larger_def b c; S.larger_def a c;
  if S.larger b a || S.larger c b then () else three a.Area_spec.n a.Area_spec.d b.Area_spec.n b.Area_spec.d c.Area_spec.n c.Area_spec.d
let (in_order @ total) (pick : int) (a : {m : T.met | P.good m.T.much}) (b : {m : T.met | P.good m.T.much}) (c : {m : T.met | P.good m.T.much}) :
    {u : unit | (not (T.beats pick a b && T.beats pick b c) || T.beats pick a c) && not (T.beats pick a b && T.beats pick b a)
      && (pick = 1 || a.T.of_.R.number = b.T.of_.R.number || T.beats pick a b || T.beats pick b a)} =
  let d = T.beats_def in d pick a b; d pick b c; d pick a c; d pick b a; three_told a.T.much b.T.much c.T.much; P.good_def a.T.much; P.good_def b.T.much; let g = S.larger_def in g a.T.much b.T.much; g b.T.much a.T.much; g b.T.much c.T.much; g c.T.much b.T.much; g a.T.much c.T.much; g c.T.much a.T.much

(* [v] and [w] are numbers of the list. *)
let (beats_told @ total) (pick : int) (f : place) (l : {l : line list | Bigint.( <= ) (L.long l) 1_000_000_000_000Z}) (v : {v : int | R.has_number v l}) (w : {w : int | w <> v && R.has_number w l}) :
    {u : unit | let a = met_of pick f l v in let b = met_of pick f l w in first_of pick f l v w = T.beats pick a b && (T.beats pick a b || T.beats pick b a)} =
  let a = met_of pick f l v in let b = met_of pick f l w in met_told pick f l v; met_told pick f l w; region_of_def v l; region_of_def w l; first_of_def pick f l v w; T.beats_def pick a b; T.beats_def pick b a;
  P.is_more_told a.T.much b.T.much; P.is_more_told b.T.much a.T.much; in_order pick a b b; earlier_told v w l 0

let[@def] rec mets (pick : int) (f : place) (l : line list) (s : int list) : T.met list = match s with [] -> [] | v :: later -> met_of pick f l v :: mets pick f l later
let rec (mets_told @ total) (pick : int) (f : place) (l : line list) (s : int list) : {u : unit | mets pick f l s === T.all_met pick f (R.regions_for s l)} =
  mets_def pick f l s; R.regions_for_def s l; T.all_met_def pick f (R.regions_for s l); match s with [] -> () | v :: later -> mets_told pick f l later; met_of_def pick f l v; region_of_def v l

(* [v] can be given. Those of [s] have a best one exactly when one of them can be, and one of them comes before [v] exactly when the best one does. *)
let rec (chain @ total) (pick : int) (f : place) (l : {l : line list | Bigint.( <= ) (L.long l) 1_000_000_000_000Z}) (v : {v : int | R.has_number v l}) (low : int) (s : {s : int list | L.grows low s})
    (fact : ((w : {w : int | low < w}) -> {u : unit | L.member w s = R.has_number w l})) :
    {u : unit | let b = T.best pick (mets pick f l s) in
      no_one pick f l low = (match b with None -> true | Some _ -> false)
      && besides f l v low = T.others v (mets pick f l s)
      && (match b with None -> not (L.member v s && can pick f l v) && no_better pick f l v low
          | Some g -> let w = g.T.of_.R.number in L.member w s && can pick f l w && g === met_of pick f l w && no_better pick f l v low = (w = v || not (T.beats pick g (met_of pick f l v)))
              && (not (L.member v s && can pick f l v) || w = v || not (T.beats pick (met_of pick f l v) g)))} =
  let m = mets pick f l s in mets_def pick f l s; T.best_def pick m; T.others_def v m; no_one_def pick f l low; no_better_def pick f l v low; besides_def f l v low; G.head_told low l s (fun w -> fact w); L.grows_def low s; L.member_def v s;
  match s with
  | [] -> ()
  | x :: more ->
    let next = (fun (w : {w : int | x < w}) : {u : unit | L.member w more = R.has_number w l} -> fact w; G.rest_told x more w) in
    chain pick f l v x more (fun w -> next w);
    let a = met_of pick f l x in let c = met_of pick f l v in met_told pick f l x; met_told pick f l v; region_of_def x l; region_of_def v l; P.is_some_told a.T.much; L.above x more x;
    (if x = v then () else beats_told pick f l x v);
    (match T.best pick (mets pick f l more) with
     | None -> L.member_def x s
     | Some g ->
       let w = g.T.of_.R.number in L.member_def x s; L.member_def w s; met_told pick f l w; region_of_def w l; in_order pick a g c; in_order pick g a c; in_order pick c a g; in_order pick c g a;
       if w <= x then L.above x more w else fact w; if w = x then () else beats_told pick f l x w; (if w = v then () else beats_told pick f l w v))

(* {1 The lines of the answer} *)

let rec (some_line_told @ total) (v : int) (l : line list) : {u : unit | some_line v l = R.has_number v l} = some_line_def v l; R.has_number_def v l; match l with [] -> () | h :: later -> G.has_told v h; some_line_told v later
let (says_told @ total) (c : cell) (v : Bigint.t) : {u : unit | says c v = (c === S.N v) && is_missing c = (c === S.M)} = says_def c v; is_missing_def c; match c with S.M -> () | S.N _ -> ()
let[@def] number_of_4 (r : cell list) : int = match r with _ :: n :: _ -> number_in n | _ -> 0
let (row_told @ total) (pick : int) (l : {l : line list | Bigint.( <= ) (L.long l) 1_000_000_000_000Z}) (positive : ((v : {v : int | v <= 0}) -> {u : unit | not (R.has_number v l)})) (f : place) (r : cell list) :
    {u : unit | row_says pick l f r = (r === T.feature pick (R.regions l) f)} =
  row_says_def pick l f r; T.feature_def pick (R.regions l) f; place_told f; R.regions_def l; let s = R.numbers_of l in G.all_told 0 l (fun v -> positive v); mets_told pick f l s; let m = mets pick f l s in
  match r with
  | state :: n :: share :: others :: [] ->
    says_told state 3Z; says_told state 2Z; says_told state 1Z; says_told n 0Z; says_told share 0Z; says_told others 0Z;
    let v = number_in n in number_in_def n; some_line_told v l; says_told n (big v); P.big_told v; says_told others (besides f l v 0); L.numbers_told l v;
    let w = (match T.best pick m with None -> 0 | Some g -> g.T.of_.R.number) in L.numbers_told l w; P.big_told w;
    if not (has_place f) then ()
    else begin
      mets_def pick f l s;
      (match T.best pick m with
       | None -> (match s with [] -> G.head_told 0 l s (fun x -> L.numbers_told l x); no_one_def pick f l 0; T.best_def pick m | x :: _ -> L.member_def x s; L.numbers_told l x; chain pick f l x 0 s (fun y -> L.numbers_told l y))
       | Some g ->
         (match s with [] -> T.best_def pick m | x :: _ -> L.member_def x s; L.numbers_told l x; chain pick f l x 0 s (fun y -> L.numbers_told l y));
         chain pick f l w 0 s (fun y -> L.numbers_told l y); met_told pick f l w; own_told f; region_of_def w l; P.share_told share g.T.much (T.own f);
         if R.has_number v l then begin
           chain pick f l v 0 s (fun y -> L.numbers_told l y); if v = w then () else beats_told pick f l v w end else ()) end
  | _ -> ()
let rec (answers_told @ total) (pick : int) (l : {l : line list | Bigint.( <= ) (L.long l) 1_000_000_000_000Z}) (positive : ((v : {v : int | v <= 0}) -> {u : unit | not (R.has_number v l)})) (m : line list) (a : cell list list) :
    {u : unit | answers pick l m a = (a === T.features pick (R.regions l) m)} =
  answers_def pick l m a; T.features_def pick (R.regions l) m; match m with [] -> () | h :: later -> (match a with [] -> () | r :: rest -> row_told pick l (fun v -> positive v) h.place r; answers_told pick l (fun v -> positive v) later rest)
