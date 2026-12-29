(* The polynomial of curve_spec.ml is the best one: what is left of the rings has the sum 0 with every polynomial of degree at most g, so every other one has a
   larger sum of squares or the same values. *)
open Bigint
open Curve_spec

(* {1 Values and sums are linear} *)

let rec (at_added @ total) (p : t list) (q : t list) (i : t) : {u : unit | at (added p q) i = at p i + at q i} =
  added_def p q; at_def p i; at_def q i; at_def (added p q) i;
  match p with [] -> () | c :: r -> (match q with [] -> () | d :: s -> at_added r s i; let _ : {u : unit | i * (at r i + at s i) = i * at r i + i * at s i} = () in ())
let rec (at_times @ total) (v : t) (p : t list) (i : t) : {u : unit | at (times v p) i = v * at p i} =
  times_def v p; at_def p i; at_def (times v p) i; match p with [] -> () | c :: r -> at_times v r i; let _ : {u : unit | v * (c + i * at r i) = v * c + i * (v * at r i)} = () in ()
let (twice @ total) (a : t) (b : t) (c : t) (x : t) (y : t) : {u : unit | (a + b) * c = a * c + b * c && x * a * c = x * (a * c) && x * (y + a) = x * y + x * a && a * c = c * a} = ()
let rec (sum_added @ total) (p : t list) (q : t list) (r : t list) (i : t) (n : t) : {u : unit | products (added p q) r i n = products p r i n + products q r i n} =
  products_def (added p q) r i n; products_def p r i n; products_def q r i n; at_added p q i; twice (at p i) (at q i) (at r i) 0Z 0Z; if n <= i then () else sum_added p q r (i + 1Z) n
[@@decreases if n <= i then 0Z else n - i]
let rec (sum_times @ total) (v : t) (p : t list) (r : t list) (i : t) (n : t) : {u : unit | products (times v p) r i n = v * products p r i n} =
  products_def (times v p) r i n; products_def p r i n; at_times v p i; twice (at p i) 0Z (at r i) v 0Z; if n <= i then () else begin sum_times v p r (i + 1Z) n; twice (products p r (i + 1Z) n) 0Z 0Z v (at p i * at r i) end
[@@decreases if n <= i then 0Z else n - i]
let rec (sum_turned @ total) (p : t list) (q : t list) (i : t) (n : t) : {u : unit | products p q i n = products q p i n} =
  products_def p q i n; products_def q p i n; twice (at p i) 0Z (at q i) 0Z 0Z; if n <= i then () else sum_turned p q (i + 1Z) n
[@@decreases if n <= i then 0Z else n - i]
let (moved @ total) (i : t) (p : t) (q : t) : {u : unit | i * p * q = p * (i * q)} = ()
(* The factor i can stand on either side. *)
let rec (sum_shifted @ total) (p : t list) (q : t list) (i : t) (n : t) : {u : unit | products (0Z :: p) q i n = products p (0Z :: q) i n} =
  products_def (0Z :: p) q i n; products_def p (0Z :: q) i n; at_def (0Z :: p) i; at_def (0Z :: q) i; moved i (at p i) (at q i); if n <= i then () else sum_shifted p q (i + 1Z) n
[@@decreases if n <= i then 0Z else n - i]
let rec (sum_none @ total) (p : t list) (i : t) (n : t) : {u : unit | products p [] i n = 0Z && products [] p i n = 0Z} =
  products_def p [] i n; products_def [] p i n; at_def [] i; if n <= i then () else sum_none p (i + 1Z) n
[@@decreases if n <= i then 0Z else n - i]
let rec (along_added @ total) (rings : t list) (p : t list) (q : t list) (i : t) : {u : unit | along rings (added p q) i = along rings p i + along rings q i} =
  along_def rings (added p q) i; along_def rings p i; along_def rings q i; at_added p q i; match rings with [] -> () | v :: r -> along_added r p q (i + 1Z); twice (at q i) 0Z 0Z v (at p i)
let rec (along_times @ total) (rings : t list) (v : t) (p : t list) (i : t) : {u : unit | along rings (times v p) i = v * along rings p i} =
  along_def rings (times v p) i; along_def rings p i; at_times v p i; match rings with [] -> () | w :: r -> along_times r v p (i + 1Z); moved v w (at p i); twice (along r p (i + 1Z)) 0Z 0Z v (w * at p i)

(* {1 Length and the last coefficient} *)

let[@def] rec last (p : t list) : t = match p with [] -> 0Z | c :: r -> (match r with [] -> c | _ :: _ -> last r)
let[@def] rec front (p : t list) : t list = match p with [] -> [] | c :: r -> (match r with [] -> [] | _ :: _ -> c :: front r)
let rec (long_up @ total) (p : t list) : {u : unit | 0Z <= long p && (long p = 0Z) === (p === [])} = long_def p; match p with [] -> () | _ :: r -> long_up r
let rec (long_added @ total) (p : t list) (q : t list) : {u : unit | long (added p q) = (if long p < long q then long q else long p) && last (added p q) = (if long p < long q then last q else if long q < long p then last p else last p + last q)} =
  added_def p q; long_def p; long_def q; long_def (added p q); last_def p; last_def q; last_def (added p q); long_up p; long_up q;
  match p with [] -> () | _ :: r -> (match q with [] -> () | _ :: s -> long_added r s; long_up r; long_up s; long_up (added r s); last_def r; last_def s)
let rec (long_times @ total) (v : t) (p : t list) : {u : unit | long (times v p) = long p && last (times v p) = v * last p} =
  times_def v p; long_def p; long_def (times v p); last_def p; last_def (times v p); match p with [] -> () | _ :: r -> long_times v r; long_up r; long_up (times v r)
(* A last coefficient of 0 can be left out. *)
let rec (at_front @ total) (p : {p : t list | last p = 0Z}) (i : t) : {u : unit | at p i = at (front p) i} =
  last_def p; front_def p; at_def p i; at_def (front p) i; at_def [] i; match p with [] -> () | _ :: r -> (match r with [] -> () | _ :: _ -> at_front r i)
let rec (long_front @ total) (p : t list) : {u : unit | long (front p) = (if long p <= 0Z then 0Z else long p - 1Z)} =
  front_def p; long_def p; long_def (front p); long_up p; match p with [] -> () | _ :: r -> long_up r; long_def r; (match r with [] -> () | _ :: _ -> long_front r)
let rec (sum_front @ total) (p : t list) (q : {q : t list | last q = 0Z}) (i : t) (n : t) : {u : unit | products p q i n = products p (front q) i n} =
  products_def p q i n; products_def p (front q) i n; at_front q i; if n <= i then () else sum_front p q (i + 1Z) n
[@@decreases if n <= i then 0Z else n - i]
let rec (along_front @ total) (rings : t list) (q : {q : t list | last q = 0Z}) (i : t) : {u : unit | along rings q i = along rings (front q) i} =
  along_def rings q i; along_def rings (front q) i; at_front q i; match rings with [] -> () | _ :: r -> along_front r q (i + 1Z)

(* {1 A polynomial of fewer coefficients than places is not 0 at all of them} *)

(* p(i) = (i - a) h(i) + p(a). *)
let[@def] rec without_root (p : t list) (a : t) : t list = match p with [] -> [] | _ :: r -> (match r with [] -> [] | _ :: _ -> at r a :: without_root r a)
let (root_step @ total) (c : t) (i : t) (a : t) (h : t) (ra : t) : {u : unit | c + i * ((i - a) * h + ra) = (i - a) * (ra + i * h) + (c + a * ra)} = ()
let rec (root_is @ total) (p : t list) (a : t) (i : t) : {u : unit | let h = without_root p a in at p i = (i - a) * at h i + at p a && long h = (if long p <= 0Z then 0Z else long p - 1Z) && (long p <= 1Z || last h = last p)} =
  let h = without_root p a in without_root_def p a; at_def p i; at_def p a; at_def h i; long_def p; long_def h; last_def p; last_def h;
  match p with
  | [] -> ()
  | c :: r ->
    root_is r a i; long_up r; long_def r;
    (match r with [] -> at_def r i; at_def r a; at_def [] i | _ :: _ -> let g = without_root r a in long_up g; root_step c i a (at g i) (at r a); at_def r a; at_def [] a; long_def r; (match r with _ :: s -> long_up s | [] -> ()))
let (square_up @ total) (x : t) : {u : unit | 0Z <= x * x && (x = 0Z || 0Z < x * x)} = ()
let (square_more @ total) (d : {d : t | 1Z <= d}) (x : t) : {u : unit | x * x <= (d * x) * (d * x)} =
  square_up x; let _ : {u : unit | (d * x) * (d * x) = (d * d) * (x * x) && 1Z <= d * d} = () in
  let _ : {u : unit | let y = x * x in let e = d * d in e * y = (e - 1Z) * y + y && 0Z <= (e - 1Z) * y} = () in ()
let rec (squares_up @ total) (p : t list) (i : t) (n : t) : {u : unit | 0Z <= products p p i n} = products_def p p i n; square_up (at p i); if n <= i then () else squares_up p (i + 1Z) n
[@@decreases if n <= i then 0Z else n - i]
(* When p is 0 at the place [a], its squares at later places are at least those of what is left without this root. *)
let rec (squares_more @ total) (p : t list) (a : {a : t | at p a = 0Z}) (i : {i : t | a < i}) (n : t) : {u : unit | let h = without_root p a in products h h i n <= products p p i n} =
  let h = without_root p a in products_def h h i n; products_def p p i n; root_is p a i; square_more (i - a) (at h i); if n <= i then () else squares_more p a (i + 1Z) n
[@@decreases if n <= i then 0Z else n - i]
let rec (not_all_0 @ total) (p : {p : t list | last p <> 0Z}) (i : t) (n : {n : t | long p <= n - i}) : {u : unit | 0Z < products p p i n} =
  products_def p p i n; long_def p; last_def p; at_def p i; square_up (at p i); squares_up p (i + 1Z) n;
  match p with
  | [] -> ()
  | c :: r -> long_up r;
    if at p i = 0Z then (match r with [] -> at_def r i | _ :: _ -> long_def r; (match r with _ :: s -> long_up s | [] -> ()); root_is p i i; let h = without_root p i in not_all_0 h (i + 1Z) n; squares_more p i (i + 1Z) n) else ()
[@@decreases long p]

(* {1 A smaller degree}  [split q b] is what is left of last b q - last q b, and one shorter. *)

let[@def] split (q : t list) (b : t list) : t list = front (added (times (last b) q) (times (0Z - last q) b))
let (split_long @ total) (q : t list) (b : {b : t list | long q = long b}) : {u : unit | let r = added (times (last b) q) (times (0Z - last q) b) in long (split q b) = (if long b <= 0Z then 0Z else long b - 1Z) && last r = 0Z} =
  split_def q b; let x = times (last b) q in let y = times (0Z - last q) b in long_times (last b) q; long_times (0Z - last q) b; long_added x y; long_front (added x y); long_up q; last_def []; last_def q; last_def b; let _ : {u : unit | last b * last q + (0Z - last q) * last b = 0Z} = () in ()
let (split_sum @ total) (p : t list) (q : t list) (b : {b : t list | long q = long b}) (n : t) : {u : unit | last b * products p q 0Z n = last q * products p b 0Z n + products p (split q b) 0Z n} =
  split_long q b; split_def q b; let x = times (last b) q in let y = times (0Z - last q) b in let r = added x y in sum_front p r 0Z n;
  sum_turned p r 0Z n; sum_added x y p 0Z n; sum_times (last b) q p 0Z n; sum_times (0Z - last q) b p 0Z n; sum_turned p q 0Z n; sum_turned p b 0Z n; twice 0Z (last q) (products b p 0Z n) 0Z 0Z;
  let _ : {u : unit | (0Z - last q) * products b p 0Z n = 0Z - last q * products b p 0Z n} = () in ()
let (split_along @ total) (rings : t list) (q : t list) (b : {b : t list | long q = long b}) : {u : unit | last b * along rings q 0Z = last q * along rings b 0Z + along rings (split q b) 0Z} =
  split_long q b; split_def q b; let x = times (last b) q in let y = times (0Z - last q) b in let r = added x y in along_front rings r 0Z; along_added rings x y 0Z; along_times rings (last b) q 0Z; along_times rings (0Z - last q) b 0Z;
  let _ : {u : unit | (0Z - last q) * along rings b 0Z = 0Z - last q * along rings b 0Z} = () in ()

(* {1 Small coefficients} *)

let rec (at_divided @ total) (v : {v : t | 0Z < v}) (p : {p : t list | divides v p}) (i : t) : {u : unit | let q = divided v p in at p i = v * at q i && long q = long p && last p = v * last q} =
  let q = divided v p in divides_def v p; divided_def v p; at_def p i; at_def q i; long_def p; long_def q; last_def p; last_def q;
  match p with [] -> () | c :: r -> let s = divided v r in at_divided v r i; long_up r; long_up s; let _ : {u : unit | c = v * (c / v)} = () in let _ : {u : unit | i * (v * at s i) = v * (i * at s i)} = () in
    let _ : {u : unit | v * (c / v + i * at s i) = v * (c / v) + v * (i * at s i)} = () in ()
let[@def] factor (p : t list) : t = let v = divisor_of p in if 1Z < v && divides v p then v else 1Z
let (at_lighter @ total) (p : t list) (i : t) : {u : unit | let q = lighter p in 0Z < factor p && at p i = factor p * at q i && long q = long p && last p = factor p * last q} =
  lighter_def p; factor_def p; let v = divisor_of p in if 1Z < v && divides v p then at_divided v p i else ()
let rec (sum_lighter @ total) (p : t list) (q : t list) (i : t) (n : t) : {u : unit | products p q i n = factor p * products (lighter p) q i n} =
  let r = lighter p in products_def p q i n; products_def r q i n; at_lighter p i; twice (at r i) 0Z (at q i) (factor p) 0Z; if n <= i then () else begin sum_lighter p q (i + 1Z) n; twice (products r q (i + 1Z) n) 0Z 0Z (factor p) (at r i * at q i) end
[@@decreases if n <= i then 0Z else n - i]

(* {1 The polynomials B0, B1, ...} *)

let (following_sum @ total) (s : stage) (q : t list) (n : t) :
    {u : unit | let m = products (0Z :: s.now) s.now 0Z n in let k = products (0Z :: s.now) s.was 0Z n in
      products (following s n) q 0Z n = (s.now_size * s.was_size) * products (0Z :: s.now) q 0Z n - (m * s.was_size) * products s.now q 0Z n - (k * s.now_size) * products s.was q 0Z n} =
  following_def s n; let m = products (0Z :: s.now) s.now 0Z n in let k = products (0Z :: s.now) s.was 0Z n in
  let x = times (s.now_size * s.was_size) (0Z :: s.now) in let y = times (0Z - m * s.was_size) s.now in let z = times (0Z - k * s.now_size) s.was in
  sum_added x (added y z) q 0Z n; sum_added y z q 0Z n; sum_times (s.now_size * s.was_size) (0Z :: s.now) q 0Z n; sum_times (0Z - m * s.was_size) s.now q 0Z n; sum_times (0Z - k * s.now_size) s.was q 0Z n;
  let _ : {u : unit | let e = m * s.was_size in let f = k * s.now_size in (0Z - e) * products s.now q 0Z n = 0Z - e * products s.now q 0Z n && (0Z - f) * products s.was q 0Z n = 0Z - f * products s.was q 0Z n} = () in ()
(* What is known of every stage but the sums with other polynomials. *)
let[@def] is_stage (s : stage) (n : t) (k : t) : bool @ ghost = ghost_ (
  long s.now = k + 1Z && last s.now <> 0Z && s.now_size = products s.now s.now 0Z n && 0Z < s.now_size && 0Z < s.was_size && long s.was = k && (if k = 0Z then s.was_size = 1Z else last s.was <> 0Z && s.was_size = products s.was s.was 0Z n)
  && long s.best <= k + 1Z && 0Z < s.under)
let (product_not_0 @ total) (x : {x : t | x <> 0Z}) (y : {y : t | y <> 0Z}) : {u : unit | x * y <> 0Z} = ()
let (product_up @ total) (x : {x : t | 0Z < x}) (y : {y : t | 0Z < y}) : {u : unit | 0Z < x * y} = ()
let rec (stage_told @ total) (rings : t list) (n : t) (k : {k : t | 0Z <= k && k < n}) : {u : unit | is_stage (stage rings n k) n k} =
  let s = stage rings n k in stage_def rings n k; is_stage_def s n k;
  if k <= 0Z then begin
    first_stage_def rings n; let one = [ 1Z ] in long_def one; long_def []; last_def one; long_def s.best; not_all_0 one 0Z n end
  else begin
    let p = stage rings n (k - 1Z) in stage_told rings n (k - 1Z); is_stage_def p n (k - 1Z);
    let raw = following p n in following_def p n; let m = products (0Z :: p.now) p.now 0Z n in let j = products (0Z :: p.now) p.was 0Z n in let up = 0Z :: p.now in
    long_def up; last_def up; long_def p.now; let x = times (p.now_size * p.was_size) up in let y = times (0Z - m * p.was_size) p.now in let z = times (0Z - j * p.now_size) p.was in
    long_times (p.now_size * p.was_size) up; long_times (0Z - m * p.was_size) p.now; long_times (0Z - j * p.now_size) p.was; long_added y z; long_added x (added y z);
    product_up p.now_size p.was_size; product_not_0 (p.now_size * p.was_size) (last p.now); at_lighter raw 0Z; let b = lighter raw in let _ : {u : unit | last b <> 0Z} = () in
    not_all_0 b 0Z n; product_up p.under s.now_size; let w = along rings b 0Z in long_times s.now_size p.best; long_times (w * p.under) b; long_added (times s.now_size p.best) (times (w * p.under) b) end
[@@decreases if k <= 0Z then 0Z else k]
let (nothing_left @ total) (g : {g : t | g <> 0Z}) (x : {x : t | g * x = 0Z}) : {u : unit | x = 0Z} = ()

(* The next one has the sum 0 with the last two. *)
let (three_products @ total) (a : t) (b : t) (m : t) (j : t) : {u : unit | a * b * m - m * b * a - j * a * 0Z = 0Z && a * b * j - m * b * 0Z - j * a * b = 0Z} = ()
let (next_apart @ total) (n : t) (k : t) (p : {p : stage | is_stage p n k && products p.now p.was 0Z n = 0Z}) : {u : unit | let b = lighter (following p n) in products b p.now 0Z n = 0Z && products b p.was 0Z n = 0Z} =
  is_stage_def p n k; let raw = following p n in let b = lighter raw in let m = products (0Z :: p.now) p.now 0Z n in let j = products (0Z :: p.now) p.was 0Z n in let a = p.now_size in let e = p.was_size in
  at_lighter raw 0Z; long_up p.was; sum_none (0Z :: p.now) 0Z n; sum_none raw 0Z n; sum_none b 0Z n; sum_turned p.now p.was 0Z n;
  sum_lighter raw p.now 0Z n; following_sum p p.now n; three_products a e m j; nothing_left (factor raw) (products b p.now 0Z n);
  if k = 0Z then () else begin sum_lighter raw p.was 0Z n; following_sum p p.was n; nothing_left (factor raw) (products b p.was 0Z n) end
(* B k has the sum 0 with every polynomial of a smaller degree. *)
let rec (apart @ total) (rings : t list) (n : t) (k : {k : t | 0Z <= k && k < n}) (q : {q : t list | long q <= k}) : {u : unit | products (stage rings n k).now q 0Z n = 0Z} =
  let s = stage rings n k in stage_def rings n k; stage_told rings n k; is_stage_def s n k; long_up q; sum_none s.now 0Z n;
  if k <= 0Z then ()
  else begin
    let p = stage rings n (k - 1Z) in stage_told rings n (k - 1Z); is_stage_def p n (k - 1Z); stage_def rings n (k - 1Z); long_up p.was; apart rings n (k - 1Z) p.was; next_apart n (k - 1Z) p;
    if long q = k then begin
      split_sum s.now q p.now n; split_long q p.now; apart rings n k (split q p.now); let _ : {u : unit | last p.now * products s.now q 0Z n = 0Z} = () in nothing_left (last p.now) (products s.now q 0Z n) end
    else if long q = k - 1Z then begin
      if k = 1Z then () else begin split_sum s.now q p.was n; split_long q p.was; apart rings n k (split q p.was); let _ : {u : unit | last p.was * products s.now q 0Z n = 0Z} = () in nothing_left (last p.was) (products s.now q 0Z n) end end
    else begin
      let raw = following p n in sum_lighter raw q 0Z n; at_lighter raw 0Z; following_sum p q n; sum_shifted p.now q 0Z n; long_def (0Z :: q); apart rings n (k - 1Z) (0Z :: q); apart rings n (k - 1Z) q;
      apart rings n (k - 2Z) q; let _ : {u : unit | factor raw * products s.now q 0Z n = 0Z} = () in nothing_left (factor raw) (products s.now q 0Z n) end
  end
[@@decreases k * (k + 3Z) + long q]

(* {1 What is left of the rings}  It has the sum 0 with every polynomial of degree at most k. *)

let (one_part @ total) (n : t) (w : t) (u_ : t) (x : t) : {u : unit | n * (u_ * x) = u_ * n * x && w * u_ * n = u_ * n * w} = Products.put_first n u_ x; Products.brackets u_ n x; Products.brackets w u_ n
let rec (nothing_more @ total) (rings : t list) (k : {k : t | 0Z <= k && k < long rings}) (q : {q : t list | long q <= k + 1Z}) :
    {u : unit | let n = long rings in let s = stage rings n k in s.under * along rings q 0Z = products s.best q 0Z n} =
  let n = long rings in let s = stage rings n k in stage_def rings n k; stage_told rings n k; is_stage_def s n k; long_up q;
  if long q = k + 1Z && k >= 1Z then begin
    let b = s.now in let p = stage rings n (k - 1Z) in stage_told rings n (k - 1Z); is_stage_def p n (k - 1Z);
    split_along rings q b; split_sum s.best q b n; split_long q b; nothing_more rings k (split q b);
    let w = along rings b 0Z in let x = times s.now_size p.best in let y = times (w * p.under) b in
    sum_added x y b 0Z n; sum_times s.now_size p.best b 0Z n; sum_times (w * p.under) b b 0Z n; sum_turned p.best b 0Z n; apart rings n k p.best;
    one_part s.now_size w p.under 0Z; let _ : {u : unit | s.under * w = products s.best b 0Z n} = () in
    let a = along rings q 0Z in let c = products s.best q 0Z n in let l = last b in let r = ghost_ (split q b) in
    let _ : {u : unit | s.under * (l * a) = s.under * (last q * w + along rings r 0Z)} = () in
    let _ : {u : unit | s.under * (last q * w + along rings r 0Z) = last q * (s.under * w) + s.under * along rings r 0Z} = () in
    let _ : {u : unit | l * (s.under * a - c) = 0Z} = () in nothing_left l (s.under * a - c) end
  else if k <= 0Z then begin
    let one = [ 1Z ] in first_stage_def rings n; long_def q; let w = along rings one 0Z in
    (match q with
      | [] -> sum_none s.best 0Z n; let z = times 0Z one in times_def 0Z one; times_def 0Z []; last_def z; front_def z; along_times rings 0Z one 0Z; along_front rings z 0Z
      | c :: r -> long_up r; times_def c one; times_def c []; times_def w one; times_def w []; along_times rings c one 0Z; sum_times w one q 0Z n; sum_turned one q 0Z n; sum_times c one one 0Z n; one_part n c w 0Z) end
  else begin
    let p = stage rings n (k - 1Z) in stage_told rings n (k - 1Z); is_stage_def p n (k - 1Z); nothing_more rings (k - 1Z) q; let b = s.now in let w = along rings b 0Z in
    sum_added (times s.now_size p.best) (times (w * p.under) b) q 0Z n; sum_times s.now_size p.best q 0Z n; sum_times (w * p.under) b q 0Z n; apart rings n k q; one_part s.now_size w p.under (along rings q 0Z) end
[@@decreases k * (k + 3Z) + long q]
