(* Section 7 for a list of regions: the rounds find the number x of the definition, and there is
   only one answer.

   All rates are brought to one denominator [d], so that region [h] has the weight w = l * d / a, a
   whole number. A number y, a fraction of [Bigint], then stands for x = y * d, and the exact density
   is the smaller of P and w * y. A region is full at y when that is P. The set of full regions is
   not stored: it is what is full at the y of the round before. *)
open Risk_spec

type weight = { count : {c : Bigint.t | 1Z <= c}; w : {w : Bigint.t | 0Z <= w} }

(* {1 One denominator} *)

let[@def] rec divides_all (d : Bigint.t) (p : share list) =
  match p with [] -> true | h :: t -> Bigint.modulo d (Bigint.of_int h.a) = 0Z && divides_all d t

let (still_divides @ total) (d : Bigint.t) (b : Bigint.t) (a : {a : Bigint.t | 0Z < a && Bigint.modulo d a = 0Z}) :
    {u : unit | Bigint.modulo (Bigint.mul d b) a = 0Z} =
  ghost_ (
    let q = Bigint.div d a in
    let r = Bigint.modulo (Bigint.mul d b) a in
    let k = Bigint.div (Bigint.mul d b) a in
    let j = Bigint.sub (Bigint.mul q b) k in
    let _ : {u : unit | r = Bigint.mul a j} = () in
    if j > 0Z then () else if j < 0Z then () else ())

let rec (all_still @ total) (d : Bigint.t) (b : Bigint.t) (p : {p : share list | divides_all d p}) :
    {u : unit | divides_all (Bigint.mul d b) p} =
  ghost_ (divides_all_def d p; divides_all_def (Bigint.mul d b) p;
    match p with [] -> () | h :: t -> still_divides d b (Bigint.of_int h.a); all_still d b t)

(* A number that every denominator divides. *)
let rec (common @ total) (p : share list) : {d : Bigint.t | 0Z < d && divides_all d p} =
  match p with
  | [] -> ghost_ (divides_all_def 1Z p); 1Z
  | h :: t ->
    let d = common t in
    let a = Bigint.of_int h.a in
    if Bigint.modulo d a = 0Z then begin ghost_ (divides_all_def d p); d end
    else begin
      let e = Bigint.mul d a in
      ghost_ (all_still d a t; still_divides a d a; divides_all_def e p);
      e
    end

(* What the regions have to be: at least one pixel, and no negative rate. *)
let[@def] rec fair (p : share list) =
  match p with [] -> true | h :: t -> 1 <= h.n && 0 <= h.l && fair t

(* [q] has the pixels and the weights of [p]. *)
let[@def] rec weighed (d : Bigint.t) (p : share list) (q : weight list) =
  match p, q with
  | [], [] -> true
  | h :: t, g :: u ->
    g.count = Bigint.of_int h.n && Bigint.mul g.w (Bigint.of_int h.a) = Bigint.mul (Bigint.of_int h.l) d && weighed d t u
  | _ -> false

let rec (weigh @ total) (d : {d : Bigint.t | 0Z < d}) (p : {p : share list | fair p && divides_all d p}) :
    {q : weight list | weighed d p q} =
  ghost_ (fair_def p; divides_all_def d p);
  match p with
  | [] -> let q = [] in ghost_ (weighed_def d p q); q
  | h :: t ->
    let e = Bigint.div d (Bigint.of_int h.a) in
    let w = Bigint.mul (Bigint.of_int h.l) e in
    let q = { count = Bigint.of_int h.n; w } :: weigh d t in
    ghost_ (weighed_def d p q);
    q

(* {1 The level y = yn / yd} *)

type positive = Real.positive

(* A region of weight [w] is full. *)
let[@def] full (yn : Bigint.t) (yd : Bigint.t) (w : Bigint.t) = Bigint.mul 625_000_000Z yd <= Bigint.mul w yn

(* The pixels of the full regions, and the pixels times the weight of the others. *)
let[@def] rec filled (yn : Bigint.t) (yd : Bigint.t) (q : weight list) : Bigint.t =
  match q with [] -> 0Z | h :: t -> Bigint.add (if full yn yd h.w then h.count else 0Z) (filled yn yd t)
let[@def] rec unfilled (yn : Bigint.t) (yd : Bigint.t) (q : weight list) : Bigint.t =
  match q with [] -> 0Z | h :: t -> Bigint.add (if full yn yd h.w then 0Z else Bigint.mul h.count h.w) (unfilled yn yd t)

let[@def] cut (y : Real.t) (w : Bigint.t) : Real.t @ ghost = ghost_ (
  let v = Real.mul (Real.of_bigint w) y in
  if Real.le (Real.of_bigint 625_000_000Z) v then Real.of_bigint 625_000_000Z else v)

(* The sum of the exact densities at y. *)
let[@def] rec given (y : Real.t) (q : weight list) : Real.t @ ghost = ghost_ (
  match q with [] -> Real.of_bigint 0Z | h :: t -> Real.add (Real.mul (Real.of_bigint h.count) (cut y h.w)) (given y t))

let[@def] rec pixels_in (q : weight list) : Bigint.t =
  match q with [] -> 0Z | h :: t -> Bigint.add h.count (pixels_in t)

let[@def] rec holds (q : weight list) : Bigint.t =
  match q with [] -> 0Z | h :: t -> Bigint.add (if 0Z < h.w then Bigint.mul 625_000_000Z h.count else 0Z) (holds t)

let (full_is @ total) (yn : Bigint.t) (yd : positive) (w : Bigint.t) :
    {u : unit | full yn yd w = Real.le (Real.of_bigint 625_000_000Z) (Real.mul (Real.of_bigint w) (Real.of_fraction yn yd))} =
  ghost_ (full_def yn yd w;
    let y = Real.of_fraction yn yd in
    let v = Real.mul (Real.of_bigint w) y in
    let _ : {u : unit | Real.mul v (Real.of_bigint yd) === Real.of_bigint (Bigint.mul w yn)} = () in
    if Real.le (Real.of_bigint 625_000_000Z) v then () else ())

(* What is given: P in the full regions, and in proportion to the weight elsewhere. *)
let rec (given_split @ total) (yn : Bigint.t) (yd : positive) (q : weight list) :
    {u : unit | given (Real.of_fraction yn yd) q ===
      Real.add (Real.of_bigint (Bigint.mul 625_000_000Z (filled yn yd q)))
        (Real.mul (Real.of_fraction yn yd) (Real.of_bigint (unfilled yn yd q)))} =
  ghost_ (given_def (Real.of_fraction yn yd) q; filled_def yn yd q; unfilled_def yn yd q;
    match q with
    | [] -> ()
    | h :: t -> given_split yn yd t; full_is yn yd h.w; cut_def (Real.of_fraction yn yd) h.w)

(* At a higher level what is full stays full. *)
let (full_grows @ total) (yn : Bigint.t) (yd : positive) (zn : Bigint.t)
    (zd : {zd : positive | Bigint.mul yn zd <= Bigint.mul zn yd}) (w : {w : Bigint.t | 0Z <= w}) :
    {u : unit | not (full yn yd w) || full zn zd w} =
  ghost_ (full_def yn yd w; full_def zn zd w;
    if full yn yd w then begin
      let a = Bigint.mul 625_000_000Z yd in
      let b = Bigint.mul w yn in
      let c = Bigint.mul w zn in
      let _ : {u : unit | Bigint.mul a zd <= Bigint.mul b zd} = () in
      let _ : {u : unit | Bigint.mul b zd <= Bigint.mul c yd} = () in
      let _ : {u : unit | Bigint.mul (Bigint.mul 625_000_000Z zd) yd <= Bigint.mul c yd} = () in
      ()
    end else ())

let rec (filled_grows @ total) (yn : Bigint.t) (yd : positive) (zn : Bigint.t)
    (zd : {zd : positive | Bigint.mul yn zd <= Bigint.mul zn yd}) (q : weight list) :
    {u : unit | 0Z <= filled yn yd q && filled yn yd q <= filled zn zd q && filled zn zd q <= pixels_in q
      && (if filled yn yd q = filled zn zd q then unfilled yn yd q = unfilled zn zd q else true)} =
  ghost_ (filled_def yn yd q; filled_def zn zd q; unfilled_def yn yd q; unfilled_def zn zd q; pixels_in_def q;
    match q with
    | [] -> ()
    | h :: t ->
      let c = h.count in
      let _ : {u : unit | 1Z <= c} = () in
      filled_grows yn yd zn zd t; full_grows yn yd zn zd h.w)

(* {1 The rounds} *)

let (zero_level @ total) (yd : positive) (w : Bigint.t) : {u : unit | not (full 0Z yd w)} =
  ghost_ (full_def 0Z yd w)

let rec (none_filled @ total) (yd : positive) (q : weight list) : {u : unit | filled 0Z yd q = 0Z} =
  ghost_ (filled_def 0Z yd q; match q with [] -> () | h :: t -> zero_level yd h.w; none_filled yd t)

(* When no region that is not full has a weight, the full ones are all that can hold anything. *)
let rec (all_filled @ total) (yn : Bigint.t) (yd : positive) (q : weight list) :
    {u : unit | 0Z <= unfilled yn yd q
      && (if unfilled yn yd q = 0Z then Bigint.mul 625_000_000Z (filled yn yd q) = holds q else true)} =
  ghost_ (filled_def yn yd q; unfilled_def yn yd q; holds_def q;
    match q with
    | [] -> ()
    | h :: t ->
      let c = h.count in
      let w = h.w in
      let _ : {u : unit | 1Z <= c && 0Z <= w} = () in
      let _ : {u : unit | 0Z <= Bigint.mul c w && (w = 0Z || 0Z < Bigint.mul c w)} = () in
      full_def yn yd w; all_filled yn yd t)

(* At a level from y up, a region gives at most its share at y stretched to the new level. *)
let rec (raised @ total) (yn : {n : Bigint.t | 0Z <= n}) (yd : positive) (zn : Bigint.t)
    (zd : {zd : positive | Bigint.mul yn zd <= Bigint.mul zn yd}) (q : weight list) :
    {u : unit | Real.le (given (Real.of_fraction zn zd) q)
      (Real.add (Real.of_bigint (Bigint.mul 625_000_000Z (filled yn yd q)))
        (Real.mul (Real.of_fraction zn zd) (Real.of_bigint (unfilled yn yd q))))} =
  ghost_ (given_def (Real.of_fraction zn zd) q; filled_def yn yd q; unfilled_def yn yd q;
    match q with
    | [] -> ()
    | h :: t ->
      let c = h.count in
      let _ : {u : unit | 1Z <= c} = () in
      raised yn yd zn zd t; full_grows yn yd zn zd h.w; full_is zn zd h.w; cut_def (Real.of_fraction zn zd) h.w)

let rec (nothing_given @ total) (yd : positive) (q : weight list) : {u : unit | given (Real.of_fraction 0Z yd) q === Real.of_bigint 0Z} =
  ghost_ (given_def (Real.of_fraction 0Z yd) q;
    match q with [] -> () | h :: t -> cut_def (Real.of_fraction 0Z yd) h.w; nothing_given yd t)

(* A level, with what it gives. *)
type fraction = { yn : Bigint.t; yd : positive }

type parts = { f : Bigint.t; o : Bigint.t }

let[@inline] (is_full @ total) (yn : Bigint.t) (top : Bigint.t) (yd : {yd : positive | top = Bigint.mul 625_000_000Z yd}) (w : Bigint.t) :
    {b : bool | b = full yn yd w} =
  ghost_ (full_def yn yd w); top <= Bigint.mul w yn

let rec (measure @ total) (yn : Bigint.t) (yd : positive) (top : {top : Bigint.t | top = Bigint.mul 625_000_000Z yd}) (q : weight list) :
    {p : parts | p.f = filled yn yd q && p.o = unfilled yn yd q} =
  ghost_ (filled_def yn yd q; unfilled_def yn yd q);
  match q with
  | [] -> { f = 0Z; o = 0Z }
  | h :: t ->
    let { f; o } = measure yn yd top t in
    if is_full yn top yd h.w then { f = Bigint.add h.count f; o } else { f; o = Bigint.add (Bigint.mul h.count h.w) o }

(* One round. The regions that are full at y keep P, and the others share the rest [r] by their
   weights. That gives the next level [r / o]. It is not below y, and it gives at most the amount.
   When no further region is full there, it gives exactly the amount. *)
let (next @ total) (t : {t : Bigint.t | 0Z < t}) (q : weight list) (yn : {n : Bigint.t | 0Z <= n})
    (yd : {d : positive | Real.le (given (Real.of_fraction yn d) q) (Real.of_bigint t)})
    (r : {r : Bigint.t | r = Bigint.sub t (Bigint.mul 625_000_000Z (filled yn yd q))})
    (o : {o : positive | o = unfilled yn yd q}) :
    {u : unit | 0Z < r && Bigint.mul yn o <= Bigint.mul r yd
      && Real.le (given (Real.of_fraction r o) q) (Real.of_bigint t)
      && (if filled r o q = filled yn yd q then given (Real.of_fraction r o) q === Real.of_bigint t else true)} =
  ghost_ (
    given_split yn yd q;
    let y = Real.of_fraction yn yd in
    let z = Real.of_fraction r o in
    let ro = Real.of_bigint o in
    let rr = Real.of_bigint r in
    let _ : {u : unit | Real.le (Real.mul y ro) rr} = () in
    let _ : {u : unit | Real.mul y (Real.of_bigint yd) === Real.of_bigint yn} = () in
    let _ : {u : unit | Real.mul z ro === rr} = () in
    let _ : {u : unit | Real.le (Real.mul (Real.mul y ro) (Real.of_bigint yd)) (Real.mul rr (Real.of_bigint yd))} = () in
    let _ : {u : unit | Bigint.mul yn o <= Bigint.mul r yd} = () in
    (if yn = 0Z then none_filled yd q else ());
    let _ : {u : unit | 0Z < r} = () in
    filled_grows yn yd r o q; raised yn yd r o q; given_split r o q)

(* [p] is what y gives. *)
let rec (rounds @ total) (t : {t : Bigint.t | 0Z < t}) (q : {q : weight list | t <= holds q}) (yn : {n : Bigint.t | 0Z <= n})
    (yd : {d : positive | Real.le (given (Real.of_fraction yn d) q) (Real.of_bigint t)})
    (p : {p : parts | p.f = filled yn yd q && p.o = unfilled yn yd q}) :
    {y : fraction | 0Z < y.yn && given (Real.of_fraction y.yn y.yd) q === Real.of_bigint t} =
  let { f; o } = p in
  ghost_ (all_filled yn yd q; given_split yn yd q; if yn = 0Z then none_filled yd q else ());
  if o = 0Z then { yn; yd }
  else begin
    let r = Bigint.sub t (Bigint.mul 625_000_000Z f) in
    ghost_ (next t q yn yd r o; filled_grows yn yd r o q);
    let after = measure r o (Bigint.mul 625_000_000Z o) q in
    if after.f = f then { yn = r; yd = o } else rounds t q r o after
  end
[@@decreases Bigint.sub (pixels_in q) (filled yn yd q)]

(* {1 From weights to rates} *)

let (exact_is_cut @ total) (y : Real.t) (d : {d : Bigint.t | 0Z < d}) (l : int) (a : {a : int | 1 <= a})
    (w : {w : Bigint.t | Bigint.mul w (Bigint.of_int a) = Bigint.mul (Bigint.of_int l) d}) :
    {u : unit | exact (Real.mul y (Real.of_bigint d)) l a === cut y w} =
  ghost_ (exact_def (Real.mul y (Real.of_bigint d)) l a; cut_def y w;
    let f = Real.of_fraction (Bigint.of_int l) (Bigint.of_int a) in
    let ra = Real.of_bigint (Bigint.of_int a) in
    let _ : {u : unit | Real.mul f ra === Real.of_bigint (Bigint.of_int l)} = () in
    let g = Real.mul f (Real.of_bigint d) in
    let _ : {u : unit | Real.mul g ra === Real.mul (Real.of_bigint w) ra} = () in
    let _ : {u : unit | g === Real.of_bigint w} = () in
    ())

let rec (sum_is_given @ total) (y : Real.t) (d : {d : Bigint.t | 0Z < d}) (p : share list) (q : {q : weight list | weighed d p q}) :
    {u : unit | exact_sum (Real.mul y (Real.of_bigint d)) p === given y q} =
  ghost_ (weighed_def d p q; exact_sum_def (Real.mul y (Real.of_bigint d)) p; given_def y q;
    match p, q with
    | h :: t, g :: u -> let a = h.a in let _ : {u : unit | 1 <= a} = () in exact_is_cut y d h.l a g.w; sum_is_given y d t u
    | _ -> ())

let rec (holds_room @ total) (d : {d : Bigint.t | 0Z < d}) (p : {p : share list | fair p}) (q : {q : weight list | weighed d p q}) :
    {u : unit | holds q = room p} =
  ghost_ (weighed_def d p q; fair_def p; holds_def q; room_def p;
    match p, q with
    | h :: t, g :: u ->
      let a = Bigint.of_int h.a in
      let l = Bigint.of_int h.l in
      let w = g.w in
      let _ : {u : unit | 1Z <= a && 0Z <= w && Bigint.mul w a = Bigint.mul l d} = () in
      let _ : {u : unit | (0Z < w) = (0Z < l)} =
        if 0Z < w then begin let _ : {u : unit | 0Z < Bigint.mul w a} = () in () end
        else begin let _ : {u : unit | Bigint.mul w a = 0Z} = () in if 0Z < l then let _ : {u : unit | 0Z < Bigint.mul l d} = () in () else () end in
      holds_room d t u
    | _ -> ())

(* The number x for the amount [t], when the regions have room for it. *)
let (level @ total) (p : {p : share list | fair p}) (t : {t : int | 0 <= t && Bigint.of_int t <= room p}) :
    {x : fraction | 0Z <= x.yn && is_level p t (Real.of_fraction x.yn x.yd)} =
  let one : {o : positive | o = 1Z} = 1Z in
  if t = 0 then begin
    ghost_ (is_level_def p t (Real.of_fraction 0Z one));
    { yn = 0Z; yd = one }
  end else begin
    let d = common p in
    let q = weigh d p in
    let b = Bigint.of_int t in
    ghost_ (holds_room d p q; none_filled one q; nothing_given one q);
    let { yn; yd } = rounds b q 0Z one (measure 0Z one 625_000_000Z q) in
    let n = Bigint.mul yn d in
    ghost_ (
      let y = Real.of_fraction yn yd in
      let x = Real.of_fraction n yd in
      sum_is_given y d p q; is_level_def p t x;
      let ry = Real.of_bigint yd in
      let _ : {u : unit | Real.mul x ry === Real.mul (Real.mul y (Real.of_bigint d)) ry} = () in
      let _ : {u : unit | x === Real.mul y (Real.of_bigint d)} = () in
      let _ : {u : unit | 0Z < n} = () in
      ());
    { yn = n; yd }
  end

(* {1 A density} *)

(* [q] is [top / bottom] rounded down, or P when that is smaller. *)
let[@def] floors (top : Bigint.t) (bottom : Bigint.t) (q : int) =
  if Bigint.mul 625_000_000Z bottom <= top then q = 625_000_000
  else 0 <= q && q < 625_000_000 && Bigint.mul (Bigint.of_int q) bottom <= top && top < Bigint.mul (Bigint.add (Bigint.of_int q) 1Z) bottom

let rec (halve @ total) (top : Bigint.t) (bottom : {b : Bigint.t | 0Z < b}) (low : {l : int | 0 <= l && Bigint.mul (Bigint.of_int l) bottom <= top})
    (high : {h : int | low < h && h <= 625_000_000 && top < Bigint.mul (Bigint.of_int h) bottom}) :
    {q : int | 0 <= q && q < 625_000_000 && Bigint.mul (Bigint.of_int q) bottom <= top && top < Bigint.mul (Bigint.add (Bigint.of_int q) 1Z) bottom} =
  if high - low = 1 then low
  else begin
    let mid = low + Int.Refined.div (high - low) 2 in
    if Bigint.mul (Bigint.of_int mid) bottom <= top then halve top bottom mid high else halve top bottom low mid
  end
[@@decreases let low : int = low in let high : int = high in high - low]

let (product @ total) (yn : Bigint.t) (yd : positive) (l : Bigint.t) (a : positive) :
    {u : unit | Real.mul (Real.mul (Real.of_fraction yn yd) (Real.of_fraction l a)) (Real.of_bigint (Bigint.mul yd a))
      === Real.of_bigint (Bigint.mul yn l)} =
  ghost_ (
    let y = Real.of_fraction yn yd in
    let f = Real.of_fraction l a in
    let _ : {u : unit | Real.mul y (Real.of_bigint yd) === Real.of_bigint yn} = () in
    let _ : {u : unit | Real.mul f (Real.of_bigint a) === Real.of_bigint l} = () in
    let _ : {u : unit | Real.mul (Real.mul y (Real.of_bigint yd)) (Real.mul f (Real.of_bigint a)) === Real.of_bigint (Bigint.mul yn l)} = () in
    ())

(* That is the smaller of P and x * l / a, rounded down. *)
let (floors_down @ total) (x : {x : fraction | 0Z <= x.yn}) (l : int) (a : {a : int | 1 <= a})
    (q : {q : int | floors (Bigint.mul x.yn (Bigint.of_int l)) (Bigint.mul x.yd (Bigint.of_int a)) q}) :
    {u : unit | 0 <= q && q <= 625_000_000 && down (exact (Real.of_fraction x.yn x.yd) l a) q} =
  ghost_ (exact_def (Real.of_fraction x.yn x.yd) l a; product x.yn x.yd (Bigint.of_int l) (Bigint.of_int a);
    floors_def (Bigint.mul x.yn (Bigint.of_int l)) (Bigint.mul x.yd (Bigint.of_int a)) q;
    down_def (exact (Real.of_fraction x.yn x.yd) l a) q)

let (density @ total) (x : {x : fraction | 0Z <= x.yn}) (l : {l : int | 0 <= l}) (a : {a : int | 1 <= a}) :
    {d : int | floors (Bigint.mul x.yn (Bigint.of_int l)) (Bigint.mul x.yd (Bigint.of_int a)) d} =
  let top = Bigint.mul x.yn (Bigint.of_int l) in
  let bottom = Bigint.mul x.yd (Bigint.of_int a) in
  if Bigint.mul 625_000_000Z bottom <= top then begin ghost_ (floors_def top bottom 625_000_000); 625_000_000 end
  else begin
    let q = halve top bottom 0 625_000_000 in
    ghost_ (floors_def top bottom q);
    q
  end

(* {1 Only one answer}  Two numbers that share out the same sum give every region the same. *)

let[@def] rec same_shares (x : Real.t) (z : Real.t) (p : share list) : bool @ ghost = ghost_ (
  match p with [] -> true | h :: t -> exact x h.l h.a === exact z h.l h.a && same_shares x z t)

let (exact_grows @ total) (x : Real.t) (z : {z : Real.t | Real.le x z}) (l : {l : int | 0 <= l}) (a : {a : int | 1 <= a}) :
    {u : unit | Real.le (exact x l a) (exact z l a)} =
  ghost_ (exact_def x l a; exact_def z l a;
    let f = Real.of_fraction (Bigint.of_int l) (Bigint.of_int a) in
    let _ : {u : unit | Real.le (Real.of_bigint 0Z) f} = () in
    let _ : {u : unit | Real.le (Real.mul x f) (Real.mul z f)} = () in
    ())

let rec (sum_grows @ total) (x : Real.t) (z : {z : Real.t | Real.le x z}) (p : {p : share list | fair p}) :
    {u : unit | Real.le (exact_sum x p) (exact_sum z p)
      && (if exact_sum x p === exact_sum z p then same_shares x z p && same_shares z x p else true)} =
  ghost_ (exact_sum_def x p; exact_sum_def z p; fair_def p; same_shares_def x z p; same_shares_def z x p;
    match p with
    | [] -> ()
    | h :: t ->
      let a = h.a in
      let _ : {u : unit | 1 <= a} = () in
      let n = Real.of_bigint (Bigint.of_int h.n) in
      let e = exact x h.l a in
      let g = exact z h.l a in
      exact_grows x z h.l a; sum_grows x z t;
      let _ : {u : unit | Real.le (Real.mul n e) (Real.mul n g) && (e === g || Real.lt (Real.mul n e) (Real.mul n g))} = () in
      ())

let (one_answer @ total) (p : {p : share list | fair p}) (t : int) (x : {x : Real.t | is_level p t x})
    (z : {z : Real.t | is_level p t z}) : {u : unit | same_shares x z p} =
  ghost_ (is_level_def p t x; is_level_def p t z;
    if t = 0 then sum_grows x z p else if Real.le x z then sum_grows x z p else sum_grows z x p)

let (one_down @ total) (y : Real.t) (d : {d : int | down y d}) (e : {e : int | down y e}) : {u : unit | d = e} =
  ghost_ (down_def y d; down_def y e; if d < e then () else if e < d then () else ())
