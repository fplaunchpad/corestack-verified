(* The growth of a month in machine numbers, with the proof that it is [Air.close].

   Each factor of the rule is a fraction, and is written with 16 decimal places. [near] keeps how far the
   number is from its fraction, and [joined] what becomes of this in a product. *)
open Scaled
open Vapour

(* The numbers of a class of land. *)
type land_class = { e : int; tlow : int; thigh : int; vlow : int; vhigh : int }

let[@def] sane (c : land_class) =
  0 <= c.e && c.e <= 1281 && -1000 <= c.tlow && c.tlow <= 1000 && c.tlow + 100 <= c.thigh && c.thigh <= 2000
  && 0 <= c.vlow && c.vlow <= 5_000 && c.vlow + 1000 <= c.vhigh && c.vhigh <= 10_000 && c.vhigh - c.vlow <= 9_000

(* {1 Laws} *)

module Near = struct
  open Bigint
  open Order

  (* [a] / 10^16 is [x] / [y], but for [off] in the last place. *)
  let[@def] near (a : t) (x : t) (y : t) (off : t) = a * y - off * y <= 10_000_000_000_000_000Z * x && 10_000_000_000_000_000Z * x <= a * y + off * y

  let (scale @ total) (x : whole) (a : t) (b : t) (d : {d : t | b - d <= a && a <= b + d}) : {u : unit | x * b - x * d <= x * a && x * a <= x * b + x * d} =
    larger x a (b + d); larger x (b - d) a

  (* [a y] is near [o x], and [b k] near [o z]. So their product is near [o o x z]. *)
  let (both @ total) (ay : whole) (ox : t) (dy : {d : whole | ay - d <= ox && ox <= ay + d}) (bk : t) (oz : whole) (dk : {d : whole | bk - d <= oz && oz <= bk + d}) :
      {u : unit | ay * bk - ay * dk - oz * dy <= oz * ox && oz * ox <= ay * bk + ay * dk + oz * dy} =
    ghost_ (scale ay oz bk dk; scale oz ox ay dy; let _ : {u : unit | ay * oz = oz * ay} = () in ())

  let (four @ total) (a : t) (b : t) (c : t) (d : t) : {u : unit | (a * b) * (c * d) = (a * c) * (b * d)} =
    ghost_ (let _ : {u : unit | (a * b) * (c * d) = a * (b * (c * d))} = () in let _ : {u : unit | b * (c * d) = c * (b * d)} = () in ())

  let (last @ total) (s : {s : t | 0Z < s}) (ab : t) (p : {p : t | p = ab / 10_000_000_000_000_000Z}) (off : t) (more : t) (xz : t)
      (r : {r : t | ab * s - r <= 100_000_000_000_000_000_000_000_000_000_000Z * xz && 100_000_000_000_000_000_000_000_000_000_000Z * xz <= ab * s + r
        && r <= 10_000_000_000_000_000Z * (more * s) + 10_000_000_000_000_000Z * (off * s)}) : {u : unit | near p xz s (off + more + 1Z)} =
    ghost_ (near_def p xz s (off + more + 1Z);
      let o = 10_000_000_000_000_000Z in
      larger s (o * p) ab; larger s ab (o * p + o);
      let _ : {u : unit | s * (o * p) = o * (p * s)} = () in
      let _ : {u : unit | s * ab = ab * s} = () in
      let _ : {u : unit | s * (o * p + o) = o * (p * s) + o * s} = () in
      let _ : {u : unit | (off + more + 1Z) * s = off * s + more * s + s} = () in
      ())

  let (joined @ total) (a : {a : t | 0Z <= a && a <= 10_000_000_000_000_000Z}) (x : t) (y : {y : t | 0Z < y && 0Z <= x && x <= y}) (off : whole)
      (b : {b : t | 0Z <= b && b <= 10_000_000_000_000_000Z}) (z : t) (k : {k : t | 0Z < k && 0Z <= z && z <= k}) (more : whole)
      (p : {p : t | near a x y off && near b z k more && p = a * b / 10_000_000_000_000_000Z}) :
      {u : unit | near p (x * z) (y * k) (off + more + 1Z) && 0Z <= p && p <= 10_000_000_000_000_000Z && 0Z < y * k && 0Z <= x * z && x * z <= y * k} =
    ghost_ (
      near_def a x y off; near_def b z k more;
      let o = 10_000_000_000_000_000Z in
      within x z y k; within a b o o; within a y o y; larger k 0Z y; within off y off y; within more k more k;
      let s : {s : t | 0Z < s && s = y * k} = y * k in
      let ay : whole = a * y in let oz : whole = o * z in
      both ay (o * x) (off * y) (b * k) oz (more * k);
      four a y b k; four o z o x; larger (more * k) ay (o * y); larger (off * y) oz (o * k);
      let _ : {u : unit | ay * (more * k) = (more * k) * ay} = () in
      let _ : {u : unit | oz * (off * y) = (off * y) * oz} = () in
      let _ : {u : unit | (more * k) * (o * y) = o * (more * s)} = () in
      let _ : {u : unit | (off * y) * (o * k) = o * (off * s)} = () in
      let _ : {u : unit | z * x = x * z} = () in
      last s (a * b) p off more (x * z) (ay * (more * k) + oz * (off * y)))

  (* A number between 0 and [top], times [h]. *)
  let (clamp_scaled @ total) (x : t) (top : whole) (h : {h : t | 0Z < h}) : {u : unit | Air.clamp (h * x) (h * top) = h * Air.clamp x top} =
    Air.clamp_def (h * x) (h * top); Air.clamp_def x top;
    if x < 0Z then larger h x (~- 1Z) else larger h 0Z x;
    if top < x then larger h (top + 1Z) x else larger h x top

  (* Moving a number by at most [d] moves its cut by at most [d]. *)
  let (clamp_near @ total) (x : t) (y : t) (top : whole) (d : {d : t | y - d <= x && x <= y + d}) :
      {u : unit | Air.clamp y top - d <= Air.clamp x top && Air.clamp x top <= Air.clamp y top + d} =
    Air.clamp_def x top; Air.clamp_def y top
end

(* {1 The factors} *)

(* Millionths. *)
type index = {v : int | -1_000_000 <= v && v <= 1_000_000}
type rays = {v : int | -100_000 <= v && v <= 2_000_000}
type kelvin = {v : int | 180_000 <= v && v <= 340_000}
type damp = {v : int | 0 <= v && v <= 10_000_000}
type press = {v : int | 40_000 <= v && v <= 110_000}
type good_class = {c : land_class | sane c}

type share = {s : int | 0 <= s && s <= 10_000_000_000_000_000}

let[@inline] (cut @ total) (x : int) (top : {t : int | 0 <= t}) : {c : int | 0 <= c && c <= top && whole c = Air.clamp (whole x) (whole top)} =
  ghost_ (Air.clamp_def (whole x) (whole top); whole_def x; whole_def top);
  let c = if x < 0 then 0 else if top < x then top else x in
  ghost_ (whole_def c);
  c

let[@inline] (leaf @ total) (n : index) :
    {s : share | Near.near (whole s) (Air.leaf (whole n)) 25_000_000Z 0Z && Bigint.( <= ) 0Z (Air.leaf (whole n)) && Bigint.( <= ) (Air.leaf (whole n)) 25_000_000Z} =
  let l = cut (31 * n - 4_200_000) 25_000_000 in
  let s = 400_000_000 * l in
  ghost_ (Air.leaf_def (whole n); whole_def n; whole_def (31 * n - 4_200_000); whole_def 25_000_000; whole_def l; whole_def s;
    Near.near_def (whole s) (Air.leaf (whole n)) 25_000_000Z 0Z);
  s

let[@inline] (mild @ total) (cold : kelvin) (c : good_class) :
    {s : share | Near.near (whole s) (Air.mild (whole cold) (whole c.tlow) (whole c.thigh)) (Bigint.mul 10Z (Bigint.sub (whole c.thigh) (whole c.tlow))) 100Z
      && Bigint.( <= ) 0Z (Air.mild (whole cold) (whole c.tlow) (whole c.thigh))
      && Bigint.( <= ) (Air.mild (whole cold) (whole c.tlow) (whole c.thigh)) (Bigint.mul 10Z (Bigint.sub (whole c.thigh) (whole c.tlow)))} =
  ghost_ (sane_def c);
  let d = 10 * (c.thigh - c.tlow) in
  let l = cut (cold - 273_150 - 10 * c.tlow) d in
  let q = Int.Refined.div (100_000_000_000_000 * l) d in
  let s = 100 * q in
  ghost_ (
    let bd = whole d in let bq = whole q in
    Air.mild_def (whole cold) (whole c.tlow) (whole c.thigh); whole_def cold; whole_def c.tlow; whole_def c.thigh; whole_def d; whole_def q; whole_def l; whole_def s;
    whole_def (cold - 273_150 - 10 * c.tlow);
    let _ : {u : unit | Bigint.( <= ) (Bigint.mul bd bq) (Bigint.mul 100_000_000_000_000Z (whole l))
      && Bigint.( < ) (Bigint.mul 100_000_000_000_000Z (whole l)) (Bigint.add (Bigint.mul bd bq) bd)} = () in
    if 100_000_000_000_000 < q then Order.larger bd 100_000_000_000_001Z bq;
    let _ : {u : unit | Bigint.mul (whole s) bd = Bigint.mul 100Z (Bigint.mul bd bq)} = () in
    Near.near_def (whole s) (whole l) bd 100Z);
  s

(* The dryness of the air is that of [es] up to 2 more and 2 less. *)
let[@def] dry_width (d : int) (c : land_class) =
  Bigint.mul (Bigint.mul (Bigint.sub (whole c.vhigh) (whole c.vlow)) 1_000_000_000Z) (Air.moist (whole d))

let[@def] dry_near (s : int) (es : Bigint.t) (d : int) (p : int) (c : land_class) =
  Near.near (whole s) (Air.damp_air es (whole d) (whole p) (whole c.vlow) (whole c.vhigh)) (dry_width d c) 40_000Z
  && Bigint.( <= ) 0Z (Air.damp_air es (whole d) (whole p) (whole c.vlow) (whole c.vhigh))
  && Bigint.( <= ) (Air.damp_air es (whole d) (whole p) (whole c.vlow) (whole c.vhigh)) (dry_width d c)

type vapour = {e : int | 0 <= e && e <= 50_000_000_000_000}

(* [cut] is what the code has, [s] is it as a fraction, and [other] is at most 2 from [es]. *)
let (dry_law @ total) (es : vapour) (d : damp) (p : press) (c : good_class) (h : {h : int | whole h = Air.moist (whole d) && 62_200_000_000 <= h && h <= 66_000_000_000})
    (ea : {e : int | 0 <= e && whole e = Bigint.div (Bigint.mul (Bigint.mul 1_000_000_000_000Z (whole p)) (whole d)) (whole h)})
    (top : {t : int | t = 1_000_000_000 * (c.vhigh - c.vlow)})
    (l : {l : int | whole l = Air.clamp (whole (1_000_000_000 * c.vhigh - (if es < ea then 0 else es - ea))) (whole top)})
    (s : {s : int | Near.near (whole s) (whole l) (whole top) 100Z})
    (other : {e : Bigint.t | Bigint.( <= ) (whole es) (Bigint.add e 2Z) && Bigint.( <= ) e (Bigint.add (whole es) 2Z)}) :
    {u : unit | dry_near s other d p c} =
  ghost_ (
    sane_def c; dry_near_def s other d p c; dry_width_def d c;
    whole_def es; whole_def d; whole_def p; whole_def h; whole_def ea; whole_def top; whole_def l; whole_def s; whole_def c.vlow; whole_def c.vhigh;
    let v = if es < ea then 0 else es - ea in
    whole_def (1_000_000_000 * c.vhigh - v); whole_def v;
    let open Bigint in
    let bh = whole h in let be = whole es in let ba = whole ea in
    let wet = 1_000_000_000_000Z * whole p * whole d in
    Air.damp_air_def other (whole d) (whole p) (whole c.vlow) (whole c.vhigh);
    let _ : {u : unit | bh * ba <= wet && wet < bh * ba + bh} = () in
    let _ : {u : unit | 1_000_000_000_000Z * whole p * whole d = wet} = () in
    let lack = other * bh - wet in
    Order.larger bh (be - 2Z) other; Order.larger bh other (be + 2Z);
    let _ : {u : unit | other * bh = bh * other} = () in
    let _ : {u : unit | bh * (be - 2Z) = bh * be - 2Z * bh && bh * (be + 2Z) = bh * be + 2Z * bh} = () in
    let some = if lack < 0Z then 0Z else lack in
    let bv = whole v in
    if Stdlib.( < ) es ea then Order.larger bh be ba else Order.larger bh ba be;
    let _ : {u : unit | bh * bv = (if Stdlib.( < ) es ea then 0Z else bh * be - bh * ba)} = () in
    let _ : {u : unit | bh * bv - 3Z * bh <= some && some <= bh * bv + 3Z * bh} = () in
    let high = whole c.vhigh * 1_000_000_000Z in
    let x = high * bh - some in
    let y = bh * (high - bv) in
    let _ : {u : unit | y = high * bh - bh * bv} = () in
    let bt = whole top in
    let _ : {u : unit | bt * bh = bh * bt} = () in
    let width = bh * bt in
    Order.within bh bt bh bt;
    Near.clamp_near x y width (3Z * bh);
    Near.clamp_scaled (high - bv) bt bh;
    let f = Air.clamp x width in
    Air.clamp_def x width;
    let bl = whole l in
    let bs = whole s in
    Near.near_def bs bl bt 100Z;
    Near.near_def bs f width 40_000Z;
    let o = 10_000_000_000_000_000Z in
    Order.larger bh (bs * bt - 100Z * bt) (o * bl); Order.larger bh (o * bl) (bs * bt + 100Z * bt);
    let _ : {u : unit | bh * (bs * bt - 100Z * bt) = bs * width - 100Z * width && bh * (bs * bt + 100Z * bt) = bs * width + 100Z * width} = () in
    let _ : {u : unit | bh * (o * bl) = o * (bh * bl)} = () in
    Order.larger bh 1_000_000_000_000Z bt;
    ())

let[@inline] (dry @ total) (es : vapour) (d : damp) (p : press) (c : good_class) :
    {s : share | dry_near s (Bigint.add (whole es) 2Z) d p c && dry_near s (Bigint.sub (whole es) 2Z) d p c} =
  ghost_ (sane_def c; whole_def d; whole_def p; whole_def es; Air.moist_def (whole d);
    Product.fits_def p d; Order.within (whole p) (whole d) 110_000Z 10_000_000Z);
  let h = 62_200_000_000 + 378 * d in
  let pd = Product.times p d in
  ghost_ (whole_def h; Product.fits_def pd 1_000_000; Product.fits_def h 1_000_000; product_def pd 1_000_000; product_def h 1_000_000_000_000_000_000);
  let ea = long pd 1_000_000 h (ghost_ 1_000_000_000_000_000_000) in
  let top = 1_000_000_000 * (c.vhigh - c.vlow) in
  let v = if es < ea then 0 else es - ea in
  let l = cut (1_000_000_000 * c.vhigh - v) top in
  let w = c.vhigh - c.vlow in
  let q = Int.Refined.div (100_000 * l) w in
  let s = 100 * q in
  ghost_ (
    whole_def ea; whole_def l; whole_def top; whole_def q; whole_def s; whole_def w;
    let bw = whole w in let bq = whole q in
    let _ : {u : unit | Bigint.( <= ) (Bigint.mul bw bq) (Bigint.mul 100_000Z (whole l))
      && Bigint.( < ) (Bigint.mul 100_000Z (whole l)) (Bigint.add (Bigint.mul bw bq) bw)} = () in
    if 100_000_000_000_000 < q then Order.larger bw 100_000_000_000_001Z bq;
    let _ : {u : unit | Bigint.mul (whole s) (whole top) = Bigint.mul 100_000_000_000Z (Bigint.mul bw bq)} = () in
    Near.near_def (whole s) (whole l) (whole top) 100Z;
    let _ : {u : unit | Bigint.mul (Bigint.mul (Bigint.of_int pd) 1_000_000Z) 1_000_000Z = Bigint.mul (Bigint.mul 1_000_000_000_000Z (whole p)) (whole d)} = () in
    dry_law es d p c h ea top l s (Bigint.add (whole es) 2Z);
    dry_law es d p c h ea top l s (Bigint.sub (whole es) 2Z));
  s

(* {1 The growth} *)

let[@def] is_close (sun : int) (ndvi : int) (warm : int) (cold : int) (d : int) (p : int) (c : land_class) (g : int) =
  Air.close (whole sun) (whole ndvi) (whole warm) (whole cold) (whole d) (whole p) (whole c.e) (whole c.tlow) (whole c.thigh) (whole c.vlow) (whole c.vhigh) (whole g)

module Whole = struct
  open Bigint
  open Order

  (* [b] times [p] places, rounded to a whole, and what is left of the 1 that is allowed. *)
  let (rounded @ total) (p : whole) (x : t) (y : {y : t | 0Z < y && 0Z <= x && x <= y && Near.near p x y 40_102Z}) (b : {b : t | 0Z <= b && b <= 9_961_056_000_000Z})
      (q : {q : t | q = p * b / 10_000_000_000_000_000Z}) (g : {g : t | 100_000Z * g <= q + 50_000Z && q + 50_000Z < 100_000Z * g + 100_000Z}) :
      {u : unit | b * x <= (g + 1Z) * (100_000Z * y) && (g - 1Z) * (100_000Z * y) <= b * x && (0Z < b * x || g = 0Z || b * x < 0Z)} =
    ghost_ (
      let o = 10_000_000_000_000_000Z in
      Near.near_def p x y 40_102Z;
      let py = p * y in
      Near.scale b (o * x) py (40_102Z * y);
      let _ : {u : unit | b * (o * x) = o * (b * x)} = () in
      within b y 9_961_056_000_000Z y;
      let _ : {u : unit | b * (40_102Z * y) = 40_102Z * (b * y)} = () in
      let _ : {u : unit | b * py = (p * b) * y} = () in
      let pb = p * b in
      larger y (o * q) pb; larger y pb (o * q + o);
      let qy = q * y in
      let _ : {u : unit | y * (o * q) = o * qy && y * (o * q + o) = o * qy + o * y && y * pb = pb * y} = () in
      let _ : {u : unit | b * x <= qy + 42Z * y && qy - 42Z * y <= b * x} = () in
      larger y (100_000Z * g) (q + 50_000Z); larger y (q + 50_000Z) (100_000Z * g + 100_000Z);
      let gy = g * y in
      let _ : {u : unit | y * (100_000Z * g) = 100_000Z * gy && y * (q + 50_000Z) = qy + 50_000Z * y && y * (100_000Z * g + 100_000Z) = 100_000Z * gy + 100_000Z * y} = () in
      let _ : {u : unit | (g + 1Z) * (100_000Z * y) = 100_000Z * gy + 100_000Z * y && (g - 1Z) * (100_000Z * y) = 100_000Z * gy - 100_000Z * y} = () in
      let _ : {u : unit | y * g = gy} = () in
      if 0Z < g then larger y 1Z g else if g < 0Z then larger y g (~- 1Z) else ())
end

let[@def] base (sun : int) (c : land_class) = Air.light (whole sun) (whole c.e)

let (grams_law @ total) (n : index) (cold : kelvin) (d : damp) (p : press) (c : good_class) (es : Bigint.t)
    (f1 : {s : share | Near.near (whole s) (Air.leaf (whole n)) 25_000_000Z 0Z && Bigint.( <= ) 0Z (Air.leaf (whole n)) && Bigint.( <= ) (Air.leaf (whole n)) 25_000_000Z})
    (f2 : {s : share | Near.near (whole s) (Air.mild (whole cold) (whole c.tlow) (whole c.thigh)) (Bigint.mul 10Z (Bigint.sub (whole c.thigh) (whole c.tlow))) 100Z
      && Bigint.( <= ) 0Z (Air.mild (whole cold) (whole c.tlow) (whole c.thigh))
      && Bigint.( <= ) (Air.mild (whole cold) (whole c.tlow) (whole c.thigh)) (Bigint.mul 10Z (Bigint.sub (whole c.thigh) (whole c.tlow)))})
    (f3 : {s : share | dry_near s es d p c})
    (f12 : {m : int | whole m = Bigint.div (Bigint.mul (whole f1) (whole f2)) 10_000_000_000_000_000Z})
    (f123 : {m : int | whole m = Bigint.div (Bigint.mul (whole f12) (whole f3)) 10_000_000_000_000_000Z})
    (sun : rays) (b : {b : int | whole b = base sun c && 0 <= b && b <= 9_961_056_000_000})
    (q : {q : int | whole q = Bigint.div (Bigint.mul (whole f123) (whole b)) 10_000_000_000_000_000Z})
    (g : {g : int | Bigint.( <= ) (Bigint.mul 100_000Z (whole g)) (Bigint.add (whole q) 50_000Z)
      && Bigint.( < ) (Bigint.add (whole q) 50_000Z) (Bigint.add (Bigint.mul 100_000Z (whole g)) 100_000Z)}) :
    {u : unit | let above = Air.above es (whole sun) (whole n) (whole cold) (whole d) (whole p) (whole c.e) (whole c.tlow) (whole c.thigh) (whole c.vlow) (whole c.vhigh) in
      let below = Air.below (whole d) (whole c.tlow) (whole c.thigh) (whole c.vlow) (whole c.vhigh) in
      Bigint.( <= ) above (Bigint.mul (Bigint.add (whole g) 1Z) below) && Bigint.( <= ) (Bigint.mul (Bigint.sub (whole g) 1Z) below) above
      && (Bigint.( < ) 0Z above || whole g = 0Z)} =
  ghost_ (
    sane_def c; base_def sun c; dry_near_def f3 es d p c; dry_width_def d c;
    Air.above_def es (whole sun) (whole n) (whole cold) (whole d) (whole p) (whole c.e) (whole c.tlow) (whole c.thigh) (whole c.vlow) (whole c.vhigh);
    Air.below_def (whole d) (whole c.tlow) (whole c.thigh) (whole c.vlow) (whole c.vhigh);
    Air.moist_def (whole d); whole_def d; whole_def b; whole_def f1; whole_def f2; whole_def f3; whole_def c.thigh; whole_def c.tlow; whole_def c.vlow; whole_def c.vhigh;
    let open Bigint in
    let x1 = Air.leaf (whole n) in
    let x2 = Air.mild (whole cold) (whole c.tlow) (whole c.thigh) in let y2 = 10Z * (whole c.thigh - whole c.tlow) in
    let x3 = Air.damp_air es (whole d) (whole p) (whole c.vlow) (whole c.vhigh) in
    let w = (whole c.vhigh - whole c.vlow) * 1_000_000_000Z in let h = Air.moist (whole d) in
    Order.within 1Z 1Z w h;
    let y3 : {y : t | 0Z < y && y = dry_width d c && y = w * h} = w * h in
    Near.joined (whole f1) x1 25_000_000Z 0Z (whole f2) x2 y2 100Z (whole f12);
    let x12 = x1 * x2 in let y12 = 25_000_000Z * y2 in
    Near.joined (whole f12) x12 y12 101Z (whole f3) x3 y3 40_000Z (whole f123);
    let x = x12 * x3 in let y = y12 * y3 in
    Whole.rounded (whole f123) x y (whole b) (whole q) (whole g);
    let l = whole b in
    let _ : {u : unit | l * x1 * x2 = l * x12} = () in
    let _ : {u : unit | l * x12 * x3 = l * x} = () in
    let _ : {u : unit | 100_000Z * 25_000_000Z * y2 * y3 = 100_000Z * y} = () in
    Order.within l x 9_961_056_000_000Z y;
    ())

let (grams @ total) (t : table) (sun : rays) (n : index) (warm : kelvin) (cold : kelvin) (d : damp) (p : press) (c : good_class) :
    {g : int | 0 <= g && g <= 99_610_560 && is_close sun n warm cold d p c g} =
  let es = read t warm in
  let f1 = leaf n in
  let f2 = mild cold c in
  let f3 = dry es d p c in
  ghost_ (whole_def f1; whole_def f2; whole_def f3; product_def f1 f2; Order.within (whole f1) (whole f2) 10_000_000_000_000_000Z 10_000_000_000_000_000Z);
  let f12 = mul f1 f2 in
  ghost_ (whole_def f12; product_def f12 f3; Order.within (whole f12) (whole f3) 10_000_000_000_000_000Z 10_000_000_000_000_000Z);
  let f123 = mul f12 f3 in
  let rays = if sun < 0 then 0 else sun in
  ghost_ (sane_def c; Product.fits_def rays c.e; Order.within (Bigint.of_int rays) (Bigint.of_int c.e) 2_000_000Z 1281Z);
  let e = c.e in
  let b = 3888 * Product.times rays e in
  ghost_ (whole_def f123; whole_def b; whole_def sun; whole_def e; base_def sun c; Air.light_def (whole sun) (whole e); product_def f123 b;
    Order.within (whole f123) (whole b) 10_000_000_000_000_000Z 9_961_056_000_000Z);
  let q = mul f123 b in
  let g = Int.Refined.div (q + 50_000) 100_000 in
  ghost_ (whole_def q; whole_def g; whole_def es; whole_def warm;
    is_close_def sun n warm cold d p c g;
    Air.close_def (whole sun) (whole n) (whole warm) (whole cold) (whole d) (whole p) (whole c.e) (whole c.tlow) (whole c.thigh) (whole c.vlow) (whole c.vhigh) (whole g);
    grams_law n cold d p c (Bigint.add (whole es) 2Z) f1 f2 f3 f12 f123 sun b q g;
    grams_law n cold d p c (Bigint.sub (whole es) 2Z) f1 f2 f3 f12 f123 sun b q g);
  g
