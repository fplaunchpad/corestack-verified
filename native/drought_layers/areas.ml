(* The areas of outlines: the code for section 1 of the questions. Area_spec.area adds exact fractions, whose numbers get long: for a ring of some hundred
   corners nearly all of its time goes into their lowest terms. Here each part of the sum is put between two whole numbers of square units, of which a
   hundredth of a square metre has 10^28. When both ends of the whole sum round to the same hundredth, that is the area. Else the definition is used as
   it is, as for an area that lies just at a half. *)
open Bigint
open Area_spec

(* [a] is [b] with both numbers taken [k] times. *)
let[@def] is_times (k : t) (a : fraction) (b : fraction) : bool = 0Z < k && a.n = k * b.n && a.d = k * b.d && 0Z <= a.d

(* {1 Lowest terms} *)

let (exactly @ total) (g : {g : t | 0Z < g}) (z : t) : {u : unit | (g * z) / g = z} = ()
let (added_up @ total) (g : {g : t | 0Z < g}) (x : t) (y : t) (m : t) (a : {a : t | a = (g * x) * m + g * y}) : {u : unit | a = g * (a / g)} =
  let z = x * m + y in let _ : {u : unit | (g * x) * m + g * y = g * z} = () in exactly g z
let rec (divides @ total) (a : {a : t | 0Z <= a}) (b : {b : t | 0Z <= b}) : {u : unit | let g = divisor a b in 0Z <= g && a = g * (a / g) && b = g * (b / g)} =
  divisor_def a b;
  if 0Z < b then begin
    let c = a mod b in divides b c; let g = divisor b c in let x = b / g in let y = c / g in
    if 0Z < g then begin let _ : {u : unit | a = b * (a / b) + c} = () in added_up g x y (a / b) a end else ()
  end else if 0Z < a then exactly a 1Z else ()
[@@decreases if 0Z < b then b else 0Z]
let (signed @ total) (g : {g : t | 0Z < g}) (n : t) (z : {z : t | n = g * z || n = 0Z - g * z}) : {u : unit | n = g * (n / g)} =
  if n = g * z then exactly g z else begin let y = 0Z - z in let _ : {u : unit | n = g * y} = () in exactly g y end
let (lowest @ total) (f : {f : fraction | 0Z <= f.d}) : {k : t | is_times k f (reduced f)} =
  let a = if f.n < 0Z then 0Z - f.n else f.n in let g = divisor a f.d in
  if 1Z < g then begin ghost_ (reduced_def f; divides a f.d; signed g f.n (a / g); is_times_def g f { n = f.n / g; d = f.d / g }); g end
  else begin ghost_ (reduced_def f; is_times_def 1Z f f); 1Z end

let (product @ total) (k : {k : t | 0Z < k}) (v : t) : {u : unit | (k * v = 0Z) === (v = 0Z) && (0Z <= k * v) === (0Z <= v) && (0Z < k * v) === (0Z < v)} = ()
let (in_turn @ total) (k : t) (m : t) (a : fraction) (b : {b : fraction | is_times k a b}) (c : {c : fraction | is_times m b c}) : {u : unit | is_times (k * m) a c} =
  is_times_def k a b; is_times_def m b c; is_times_def (k * m) a c; product k m;
  let _ : {u : unit | k * (m * c.n) = (k * m) * c.n && k * (m * c.d) = (k * m) * c.d} = () in ()
(* {1 Between two whole numbers}  [f] times [c] / [d] is at least [low] and at most [high]. *)

type ends = { from : t; upto : t }
let[@def] lies (c : t) (d : t) (e : ends) (f : fraction) : bool = 0Z < f.d && e.from * (f.d * d) <= c * f.n && c * f.n <= e.upto * (f.d * d)
let[@def] join (a : ends) (b : ends) : ends = { from = a.from + b.from; upto = a.upto + b.upto }

let (grows @ total) (k : {k : t | 0Z < k}) (a : t) (b : t) : {u : unit | (a <= b) === (k * a <= k * b)} = product k (b - a); let _ : {u : unit | k * (b - a) = k * b - k * a} = () in ()
(* One side of a sum: [v] is at most a / x and [w] at most b / y, each with [z] below the line. *)
let (one_side @ total) (x : {x : t | 0Z < x}) (y : {y : t | 0Z < y}) (z : t) (v : t) (w : t) (a : {a : t | v * (x * z) <= a}) (b : {b : t | w * (y * z) <= b}) :
    {u : unit | (v + w) * ((x * y) * z) <= y * a + x * b} =
  grows y (v * (x * z)) a; grows x (w * (y * z)) b;
  let _ : {u : unit | y * (v * (x * z)) = v * ((x * y) * z)} = () in let _ : {u : unit | x * (w * (y * z)) = w * ((x * y) * z)} = () in ()
let (plus_lies @ total) (c : t) (d : {d : t | 0Z < d}) (e : ends) (g : ends) (a : {a : fraction | lies c d e a}) (b : {b : fraction | lies c d g b}) : {u : unit | lies c d (join e g) (plus a b)} =
  lies_def c d e a; lies_def c d g b; join_def e g; plus_def a b; lies_def c d (join e g) (plus a b); product a.d b.d; product a.d d; product b.d d;
  if a.n = 0Z then begin
    let x = a.d * d in product x e.upto; product x (0Z - e.from);
    let y = b.d * d in product y e.upto; product y (0Z - e.from);
    let _ : {u : unit | (e.from + g.from) * y = e.from * y + g.from * y && (e.upto + g.upto) * y = e.upto * y + g.upto * y} = () in ()
  end else if b.n = 0Z then begin
    let x = b.d * d in product x g.upto; product x (0Z - g.from);
    let y = a.d * d in product y g.upto; product y (0Z - g.from);
    let _ : {u : unit | (e.from + g.from) * y = e.from * y + g.from * y && (e.upto + g.upto) * y = e.upto * y + g.upto * y} = () in ()
  end else begin
    one_side a.d b.d d e.from g.from (c * a.n) (c * b.n);
    one_side a.d b.d d (0Z - e.upto) (0Z - g.upto) (0Z - c * a.n) (0Z - c * b.n);
    let _ : {u : unit | c * (a.n * b.d + b.n * a.d) = b.d * (c * a.n) + a.d * (c * b.n)} = () in ()
  end
let (zero_lies @ total) (c : t) (d : t) : {u : unit | lies c d { from = 0Z; upto = 0Z } (zero ())} = zero_def (); lies_def c d { from = 0Z; upto = 0Z } (zero ())
let (term @ total) (c : t) (d : {d : t | 0Z < d}) (f : {f : fraction | 0Z < f.d}) : {e : ends | lies c d e f} =
  let y = f.d * d in let x = c * f.n in ghost_ (product f.d d);
  let q = x / y in let e = { from = q; upto = (if q * y = x then q else q + 1Z) } in ghost_ (lies_def c d e f); e
(* The same number with a factor taken out. *)
let (less @ total) (k : t) (c : t) (d : {d : t | 0Z < d}) (e : ends) (f : {f : fraction | lies c d e f}) (g : {g : fraction | is_times k f g}) : {u : unit | lies c d e g} =
  lies_def c d e f; lies_def c d e g; is_times_def k f g; product k g.d;
  grows k (e.from * (g.d * d)) (c * g.n); grows k (c * g.n) (e.upto * (g.d * d));
  let _ : {u : unit | e.from * ((k * g.d) * d) = k * (e.from * (g.d * d)) && e.upto * ((k * g.d) * d) = k * (e.upto * (g.d * d)) && c * (k * g.n) = k * (c * g.n)} = () in ()
let (reduced_lies @ total) (c : t) (d : {d : t | 0Z < d}) (e : ends) (f : {f : fraction | lies c d e f}) : {u : unit | lies c d e (reduced f)} = lies_def c d e f; less (lowest f) c d e f (reduced f)

(* {1 Sums} *)

let[@def] rec lie (es : ends list) (l : fraction list) : bool = match es, l with [], [] -> true | e :: es, f :: l -> lies 1Z 1Z e f && lie es l | _ -> false
let[@def] rec joined_ends (es : ends list) : ends = match es with [] -> { from = 0Z; upto = 0Z } | e :: rest -> join e (joined_ends rest)
let rec (one_by_one_lies @ total) (es : ends list) (l : {l : fraction list | lie es l}) : {u : unit | lies 1Z 1Z (joined_ends es) (one_by_one l)} =
  lie_def es l; joined_ends_def es; one_by_one_def l; zero_lies 1Z 1Z;
  match es, l with e :: es, f :: l -> one_by_one_lies es l; plus_lies 1Z 1Z e (joined_ends es) f (one_by_one l) | _ -> ()
let rec (by_two_lies @ total) (es : ends list) (l : {l : fraction list | lie es l}) : {r : ends list | lie r (by_two l) && joined_ends r === joined_ends es} =
  ghost_ (lie_def es l; by_two_def l; joined_ends_def es);
  match es, l with
  | e :: es, f :: l ->
    ghost_ (lie_def es l; joined_ends_def es);
    (match es, l with
     | e2 :: es, f2 :: l ->
       let r = by_two_lies es l in let g = join e e2 in
       ghost_ (plus_lies 1Z 1Z e e2 f f2; reduced_lies 1Z 1Z g (plus f f2); lie_def (g :: r) (reduced (plus f f2) :: by_two l); joined_ends_def (g :: r); let j = joined_ends es in join_def e e2; join_def g j; join_def e2 j; join_def e (join e2 j)); g :: r
     | _ -> ghost_ (lie_def [ e ] [ f ]; lie_def [] []; joined_ends_def [ e ]); [ e ])
  | _ -> ghost_ (lie_def [] []; joined_ends_def []); []
let rec (sum_lies @ total) (rounds : t) (es : ends list) (l : {l : fraction list | lie es l}) : {u : unit | lies 1Z 1Z (joined_ends es) (sum rounds l)} =
  sum_def rounds l; if 0Z < rounds then sum_lies (rounds - 1Z) (by_two_lies es l) (by_two l) else one_by_one_lies es l
[@@decreases if 0Z < rounds then rounds else 0Z]

(* {1 A slab}  None when a number below the line is not above 0. The program looks, so nothing has to be proved of the edges and heights. *)

let rec (quick_length @ total) (c : t) (d : {d : t | 0Z < d}) (was : bool) (odd : t list) (l : place list) :
    {r : ends option | match r with None -> true | Some e -> lies c d e (length_inside true was odd l)} =
  ghost_ (length_inside_def true was odd l; zero_lies c d);
  match l with
  | [] -> Some { from = 0Z; upto = 0Z }
  | p :: later ->
    let next = toggled p.of_part odd in let is = inside true next in
    (match quick_length c d is next later with
     | None -> None
     | Some e ->
       if (if is then was else not was) then Some e
       else if 0Z < p.below then begin
         let f = { n = (if is then 0Z - p.above else p.above); d = p.below } in let g = term c d f in ghost_ (plus_lies c d g e f (length_inside true is next later)); Some (join g e)
       end else None)
let (quick_slab @ total) (l : edge list) (a : place) (b : place) : {r : ends option | match r with None -> true | Some e -> lies 1Z 1Z e (slab true l a b)} =
  ghost_ (slab_def true l a b; zero_lies 1Z 1Z);
  let high = b.above * a.below - a.above * b.below in
  if high <= 0Z then Some { from = 0Z; upto = 0Z }
  else begin
    let below = a.below * b.below in
    if below <= 0Z then None
    else begin
      let m = a.above * b.below + b.above * a.below in let d = 2Z * below in let z = d * below in ghost_ (product d below);
      let places = sorted (at_height m d l) in
      match quick_length high z false [] places with
      | None -> None
      | Some e ->
        ghost_ (let f = length_inside true false [] places in let g = { n = f.n * high; d = (f.d * d) * below } in
          lies_def high z e f; lies_def 1Z 1Z e g; product f.d z; let _ : {u : unit | (f.d * d) * below = f.d * z} = () in reduced_lies 1Z 1Z e g);
        Some e
    end
  end
let rec (quick_slabs @ total) (l : edge list) (a : place) (heights : place list) : {r : ends list option | match r with None -> true | Some es -> lie es (slabs true l a heights)} =
  ghost_ (slabs_def true l a heights; lie_def [] []);
  match heights with
  | [] -> Some []
  | b :: later ->
    (match quick_slab l a b with
     | None -> None
     | Some e -> (match quick_slabs l b later with None -> None | Some es -> ghost_ (lie_def (e :: es) (slab true l a b :: slabs true l b later)); Some (e :: es)))
(* The strips from the height [low] on. *)
let rec (quick_strips @ total) (u : t) (l : edge list) (top : t) (j : t @ ghost) (low : t) : {r : ends list option | match r with None -> true | Some es -> lie es (strips Degrees u true l top j low)} =
  ghost_ (strips_def Degrees u true l top j low; lie_def [] []);
  if 0Z < u && low < top then begin
    let high = low + u in let here = within low high l in let last = { above = high; below = 1Z; of_part = 0Z } in
    let heights = sorted (ends low high here (crossings low high here [ last ])) in let a = { above = low; below = 1Z; of_part = 0Z } in
    match quick_slabs here a heights with
    | None -> None
    | Some es ->
      (match quick_strips u l top (ghost_ (j + 1Z)) high with
       | None -> None
       | Some later ->
         let e = joined_ends es in
         ghost_ (let f = strip true l low high in strip_def true l low high; sum_lies 24Z es (slabs true here a heights); cell_def Degrees j; times_def 1Z f; lie_def (e :: later) (f :: strips Degrees u true l top (j + 1Z) high));
         Some (e :: later))
  end else Some []
[@@decreases if low < top then top - low else 0Z]

(* {1 A hundredth of a square metre} *)

let (squared @ total) (u : t) : {u' : unit | 0Z <= u * u} = ()
(* The same factor above and below the line does not change a whole quotient. *)
let (between @ total) (y : {y : t | 0Z < y}) (x : t) (q : t) (r : {r : t | 0Z <= r && r < y && x = y * q + r}) : {u : unit | x / y = q} = ()
let (no_factor @ total) (k : {k : t | 0Z < k}) (x : t) (y : {y : t | 0Z <= y}) : {u : unit | (k * x) / (k * y) = x / y} =
  if y = 0Z then () else begin
    let q = x / y in let r = x mod y in product k y; product k r; product k (y - r);
    let _ : {u : unit | k * (y - r) = k * y - k * r && k * (y * q + r) = (k * y) * q + k * r} = () in between (k * y) (k * x) q (k * r)
  end
let (rounded_alike @ total) (k : t) (a : fraction) (b : {b : fraction | is_times k a b}) : {u : unit | Map_spec.hundredths a = Map_spec.hundredths b} =
  is_times_def k a b; Map_spec.hundredths_def a; Map_spec.hundredths_def b; product k b.d;
  let c = 10_000_000_000_000_000_000_000_000_000Z in let x = 2Z * b.n + c * b.d in let y = 2Z * (c * b.d) in
  let _ : {u : unit | 2Z * a.n + c * a.d = k * x && 2Z * (c * a.d) = k * y} = () in no_factor k x y
(* From the sum [s] of area_spec.ml to its area, and from there to the area in square units. *)
let (in_units @ total) (k : t) (u : t) (f : fraction) (s : {s : fraction | is_times k f s}) :
    {m : t | let w = u * u in let g = reduced { n = 10Z * s.n; d = s.d * w } in is_times m { n = (10Z * f.n) * w; d = 10Z * (f.d * w) } { n = g.n * w; d = 10Z * g.d }} =
  let w = u * u in let a = { n = 10Z * f.n; d = f.d * w } in let b = { n = 10Z * s.n; d = s.d * w } in
  ghost_ (is_times_def k f s; squared u; product k s.d; let sign (x : {x : t | 0Z <= x}) (y : {y : t | 0Z <= y}) : {u : unit | 0Z <= x * y} = () in sign s.d w; sign f.d w;
    let _ : {u : unit | 10Z * (k * s.n) = k * (10Z * s.n) && (k * s.d) * w = k * (s.d * w)} = () in is_times_def k a b);
  let m = lowest b in let g = ghost_ (reduced b) in
  ghost_ (in_turn k m a b (reduced b); is_times_def (k * m) a g; let r = k * m in
    let _ : {u : unit | (r * g.n) * w = r * (g.n * w) && 10Z * (r * g.d) = r * (10Z * g.d)} = () in is_times_def r { n = (10Z * f.n) * w; d = 10Z * (f.d * w) } { n = g.n * w; d = 10Z * g.d });
  k * m

(* What both ends round to is what every number between them rounds to. *)
let (squeezed @ total) (y : {y : t | 0Z < y}) (a : t) (b : t) (k : {k : t | 0Z < k}) (x : {x : t | a * k <= x && x <= b * k && a / y = b / y}) : {u : unit | x / (k * y) = a / y} =
  let q = a / y in product k y; grows k (q * y) a; grows k b (q * y + y - 1Z);
  let _ : {u : unit | k * (q * y) = q * (k * y) && k * (q * y + y - 1Z) = q * (k * y) + k * y - k} = () in ()
let[@def] nearest_ (v : t) : t = let c = 10_000_000_000_000_000_000_000_000_000Z in (2Z * v + c) / (2Z * c)
let (rounds_to @ total) (e : ends) (f : {f : fraction | lies 1Z 1Z e f && nearest_ e.from = nearest_ e.upto}) : {u : unit | Map_spec.hundredths f = nearest_ e.from} =
  let c = 10_000_000_000_000_000_000_000_000_000Z in
  lies_def 1Z 1Z e f; nearest__def e.from; nearest__def e.upto; Map_spec.hundredths_def f;
  let _ : {u : unit | (2Z * e.from + c) * f.d <= 2Z * f.n + c * f.d && 2Z * f.n + c * f.d <= (2Z * e.upto + c) * f.d} = () in
  squeezed (2Z * c) (2Z * e.from + c) (2Z * e.upto + c) f.d (2Z * f.n + c * f.d); let _ : {u : unit | f.d * (2Z * c) = 2Z * (c * f.d)} = () in ()
(* The sum [s] of area_spec.ml is the area in square units: its way through square centimetres takes out what it has put in. *)
let (as_it_is @ total) (u : {u : t | 0Z < u}) (s : {s : fraction | 0Z < s.d}) : {u' : unit | let w = u * u in let g = reduced { n = 10Z * s.n; d = s.d * w } in Map_spec.hundredths { n = g.n * w; d = 10Z * g.d } = Map_spec.hundredths s} =
  let w = u * u in let a = { n = (10Z * s.n) * w; d = 10Z * (s.d * w) } in let g = reduced { n = 10Z * s.n; d = s.d * w } in
  is_times_def 1Z s s; let m = in_units 1Z u s s in rounded_alike m a { n = g.n * w; d = 10Z * g.d };
  product u u; let k = 10Z * w in product k s.d; let _ : {u : unit | (10Z * s.n) * w = k * s.n && 10Z * (s.d * w) = k * s.d} = () in is_times_def k a s; rounded_alike k a s

let (quick_area @ total) (o : Geometry_spec.outline) : {v : t | v = Map_spec.hundredths (Map_spec.area_fraction o)} =
  match shape_box o Nothing with
  | Nothing -> Map_spec.hundredths (Map_spec.area_fraction o)
  | Box (_, _, south, north) ->
    let u = (north - south) / 32Z + 1Z in let l = edges 0Z 1Z o [] in let j = south / u in
    (match quick_strips u l north (ghost_ j) (j * u) with
     | None -> Map_spec.hundredths (Map_spec.area_fraction o)
     | Some es ->
       let e = joined_ends es in let v = nearest_ e.from in
       if 0Z < u && v = nearest_ e.upto then begin
         ghost_ (Map_spec.area_fraction_def o; area_def Degrees u o; measured_def Degrees u true l south north;
           let all = strips Degrees u true l north j (j * u) in let s = sum 24Z all in sum_lies 24Z es all; lies_def 1Z 1Z e s; in_cm2_def u s; as_it_is u s; rounds_to e s); v
       end else Map_spec.hundredths (Map_spec.area_fraction o))
let rec (quick_areas @ total) (l : Geometry_spec.outline list) : {r : t list | r === Map_spec.areas l} =
  ghost_ (Map_spec.areas_def l); match l with [] -> [] | o :: rest -> let v = quick_area o in v :: quick_areas rest
