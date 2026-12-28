(* The code of section 2. Of the outline only the edges are looked at that reach the latitudes of an edge of a line, and lengths that are in with
   all of their edge are added up as whole numbers. *)
open Bigint
open Fraction_spec
open Region_spec
open Stream_spec
open Real_laws

(* {1 The edges of the outline that matter} *)

let[@def] is_far (e : edge) (low : t) (high : t) : bool = (high < e.a.y && high < e.b.y) || (e.a.y <= low && e.b.y <= low)
let[@def] rec near (l : edge list) (low : t) (high : t) : edge list = match l with [] -> [] | e :: rest -> if is_far e low high then near rest low high else e :: near rest low high
let[@def] rec near_parts (l : edge list list) (low : t) (high : t) : edge list list =
  match l with [] -> [] | p :: rest -> (match near p low high with [] -> near_parts rest low high | m -> m :: near_parts rest low high)

(* A place of the edge from [p] to [q] is between its two latitudes. *)
let (between_ends @ total) (a : t) (b : t) (k : {k : t | 0Z < k}) (n : {n : t | 0Z <= n && n <= k}) (low : {l : t | l <= a && l <= b}) (high : {h : t | a <= h && b <= h}) : {u : unit | let y = a * k + n * (b - a) in low * k <= y && y <= high * k} =
  let _ : {u : unit | 0Z <= (a - low) * (k - n) && 0Z <= (b - low) * n && 0Z <= (high - a) * (k - n) && 0Z <= (high - b) * n} = () in ()
let (above_or_not @ total) (y : t) (k : {k : t | 0Z < k}) (low : {l : t | l * k <= y}) (high : {h : t | y <= h * k}) (c : t) : {u : unit | (not (high < c) || y < c * k) && (not (c <= low) || not (y < c * k))} =
  let _ : {u : unit | (not (high < c) || 0Z < (c - high) * k) && (not (c <= low) || 0Z <= (low - c) * k)} = () in ()
let (far_counts @ total) (p : point) (q : point) (s : {s : fraction | let d : t = s.d in 0Z <= s.n && s.n <= d}) (low : {l : t | l <= p.y && l <= q.y}) (high : {h : t | p.y <= h && q.y <= h}) (e : {e : edge | is_far e low high}) :
    {u : unit | not (counts e (at_share p q s))} =
  let z = at_share p q s in let k : t = s.d in is_far_def e low high; at_share_def p q s; way_def p q; counts_def e z; is_north_def e.a z; is_north_def e.b z;
  between_ends p.y q.y k s.n low high; above_or_not z.sy k low high e.a.y; above_or_not z.sy k low high e.b.y
let rec (near_same @ total) (p : point) (q : point) (s : {s : fraction | let d : t = s.d in 0Z <= s.n && s.n <= d}) (low : {l : t | l <= p.y && l <= q.y}) (high : {h : t | p.y <= h && q.y <= h}) (l : edge list) :
    {u : unit | odd_edges (near l low high) (at_share p q s) === odd_edges l (at_share p q s)} =
  let z = at_share p q s in near_def l low high; odd_edges_def l z; odd_edges_def (near l low high) z;
  match l with [] -> () | e :: rest -> near_same p q s low high rest; if is_far e low high then far_counts p q s low high e else ()
let rec (near_parts_same @ total) (p : point) (q : point) (s : {s : fraction | let d : t = s.d in 0Z <= s.n && s.n <= d}) (low : {l : t | l <= p.y && l <= q.y}) (high : {h : t | p.y <= h && q.y <= h}) (l : edge list list) :
    {u : unit | in_some (near_parts l low high) (at_share p q s) === in_some l (at_share p q s)} =
  let z = at_share p q s in near_parts_def l low high; in_some_def l z; in_some_def (near_parts l low high) z; odd_edges_def [] z;
  match l with [] -> () | m :: rest -> near_same p q s low high m; near_parts_same p q s low high rest

(* {1 The share} *)

let[@def transparent] same_value (a : fraction) (b : fraction) : bool @ ghost = ghost_ (value a === value b)
(* 0 and 1 are written as whole numbers, and another fraction in lowest terms. *)
let (reduced @ total) (f : fraction) : {g : fraction | same_value g f} =
  let n = f.n in let d : t = f.d in
  ghost_ (value_is f);
  if n = 0Z then begin let g = whole 0Z in ghost_ (whole_is 0Z; by_times (value f) (value g) (real d)); g end
  else if n = d then begin let g = whole 1Z in ghost_ (whole_is 1Z; by_times (value f) (value g) (real d)); g end
  else if n < 0Z then f
  else begin
    let c = Clart_spec.common d n in
    ghost_ (Clart_laws.common_goes d n; Clart_laws.goes_def c d; Clart_laws.goes_def c n);
    if c <= 1Z then f else begin
      let m = n / c in let e = d / c in
      let _ : {u : unit | n = c * m && d = c * e} = () in let _ : {u : unit | 0Z < e} = () in
      let g = { n = m; d = e } in
      ghost_ (value_is g; times_is c m; times_is c e; let x = value g in
        let _ : {u : unit | R.mul x (real d) === real n} = (let _ : {u : unit | R.mul x (R.mul (real c) (real e)) === R.mul (real c) (R.mul x (real e))} = () in ()) in by_times x (value f) (real d));
      g end end

let (share_of @ total) (r : edge list list) (p : point) (q : point) : {f : fraction | same_value f (share r p q)} =
  let low = if p.y <= q.y then p.y else q.y in let high = if p.y <= q.y then q.y else p.y in
  let m = near_parts r low high in
  let f = share m p q in
  ghost_ (Share_laws.share_pieces m p q;
    Share_laws.cut_alike r p q (Share_laws.cutting m p q) (fun s ->
      Share_laws.ends_are (); Share_laws.zero_def (); Share_laws.one_def (); whole_def 0Z; whole_def 1Z; less_def (Share_laws.zero ()) s; less_def s (Share_laws.one ());
      Share_laws.share_right m p q s; near_parts_same p q s low high r));
  reduced f

(* {1 Sums} *)

type sum = { sure : t; parts : fraction }
let[@def] worth (a : sum) : R.t @ ghost = ghost_ (R.add (real a.sure) (value a.parts))
let (put_on @ total) (a : sum) (length : t) (f : fraction) : {b : sum | worth b === R.add (worth a) (R.mul (real length) (value f))} =
  let d : t = f.d in
  if d = 1Z then begin
    let b = { sure = a.sure + length * f.n; parts = a.parts } in
    ghost_ (worth_def a; worth_def b; value_is f; times_is length f.n; let _ : {u : unit | value f === real f.n} = () in ()); b end
  else begin
    let b = { sure = a.sure; parts = plus a.parts (scaled length f) } in ghost_ (worth_def a; worth_def b; plus_is a.parts (scaled length f); scaled_is length f); b end

let rec (along @ total) (g : ground) (r : edge list list) (from : point) (l : path) (a : sum) (onto : fraction @ ghost) : {b : sum | R.add (worth b) (value onto) === R.add (worth a) (value (path_sum g r from l onto))} =
  ghost_ (path_sum_def g r from l onto);
  match l with
  | [] -> a
  | next :: rest ->
    let f = share_of r from next in let k = length_of g.kx g.ky from next in let b = put_on a k f in
    ghost_ (amount_of_def g r from next; scaled_is k (share r from next); plus_is (amount_of g r from next) (path_sum g r next rest onto));
    along g r next rest b onto
let rec (along_all @ total) (g : ground) (r : edge list list) (l : path list) (a : sum) (onto : fraction @ ghost) : {b : sum | R.add (worth b) (value onto) === R.add (worth a) (value (paths_sum g r l onto))} =
  ghost_ (paths_sum_def g r l onto);
  match l with
  | [] -> a
  | [] :: rest -> along_all g r rest a onto
  | (first :: p) :: rest -> let b = along g r first p a (ghost_ (paths_sum g r rest onto)) in along_all g r rest b onto
let rec (sum_all @ total) (g : ground) (r : edge list list) (w : wanted) (l : stream list) (a : sum) : {b : sum | worth b === R.add (worth a) (value (sum_of g r w l))} =
  ghost_ (sum_of_def g r w l; whole_is 0Z);
  match l with
  | [] -> a
  | s :: rest -> if is_wanted w s.order then begin let b = along_all g r s.paths a (ghost_ (sum_of g r w rest)) in sum_all g r w rest b end else sum_all g r w rest a
let (total_of @ total) (g : ground) (r : edge list list) (w : wanted) (l : stream list) : {f : fraction | same_value f (sum_of g r w l)} =
  let z = { sure = 0Z; parts = whole 0Z } in let b = sum_all g r w l z in
  ghost_ (worth_def z; worth_def b; whole_is 0Z; whole_is b.sure; plus_is (whole b.sure) b.parts);
  plus (whole b.sure) b.parts

(* {1 The figures}  They depend on the value of a fraction and not on how it is written. *)

let[@def] rec alike (a : fraction list) (b : fraction list) : bool @ ghost = ghost_ (match a, b with [], [] -> true | f :: a, g :: b -> same_value f g && alike a b | _ -> false)
let (nearest_same @ total) (a : fraction) (b : {b : fraction | same_value a b}) : {u : unit | nearest a = nearest b} @ ghost = ghost_ (nearest_is a; nearest_is b; one_nearest (value a) (nearest a) (nearest b))
let (over_same @ total) (a : fraction) (b : {b : fraction | same_value a b}) (k : above) : {u : unit | same_value (over a k) (over b k)} @ ghost = ghost_ (over_is a k; over_is b k; by_times (value (over a k)) (value (over b k)) (real k))
let (scaled_same @ total) (k : t) (a : fraction) (b : {b : fraction | same_value a b}) : {u : unit | same_value (scaled k a) (scaled k b)} @ ghost = ghost_ (scaled_is k a; scaled_is k b)
let (density_same @ total) (g : ground) (k : t) (d : above) (a : fraction) (b : {b : fraction | same_value a b}) : {u : unit | density g k d a = density g k d b} @ ghost = ghost_ (
  density_def g k d a; density_def g k d b;
  if 0Z < g.area then begin let e = times d g.area in times_def d g.area; let c = 10_000_000Z * k in scaled_same c a b; over_same (scaled c a) (scaled c b) e; nearest_same (over (scaled c a) e) (over (scaled c b) e) end else ())
let rec (in_mm_same @ total) (a : fraction list) (b : {b : fraction list | alike a b}) (onto : t list) : {u : unit | in_mm a onto === in_mm b onto} @ ghost = ghost_ (
  alike_def a b; in_mm_def a onto; in_mm_def b onto; match a, b with f :: a, g :: b -> over_same f g 1_000Z; nearest_same (over f 1_000Z) (over g 1_000Z); in_mm_same a b onto | _ -> ())
let rec (densities_same @ total) (g : ground) (a : fraction list) (b : {b : fraction list | alike a b}) (onto : t list) : {u : unit | densities g a onto === densities g b onto} @ ghost = ghost_ (
  alike_def a b; densities_def g a onto; densities_def g b onto; match a, b with x :: a, y :: b -> density_same g g.times 385Z x y; densities_same g a b onto | _ -> ())
let rec (added_same @ total) (a : fraction list) (b : {b : fraction list | alike a b}) : {u : unit | same_value (added a) (added b)} @ ghost = ghost_ (
  alike_def a b; added_def a; added_def b; match a, b with x :: a, y :: b -> added_same a b; plus_is x (added a); plus_is y (added b) | _ -> ())
let rec (weighed_same @ total) (a : fraction list) (b : {b : fraction list | alike a b}) (k : t) : {u : unit | alike (weighed a k) (weighed b k)} @ ghost = ghost_ (
  alike_def a b; weighed_def a k; weighed_def b k; alike_def (weighed a k) (weighed b k); match a, b with x :: a, y :: b -> scaled_same (65Z - 5Z * k) x y; weighed_same a b (k + 1Z) | _ -> ())

let rec (sums_of @ total) (g : ground) (r : edge list list) (l : stream list) (k : t) : {a : fraction list | alike a (sums_from g r l k)} =
  ghost_ (sums_from_def g r l k);
  if k <= 11Z then begin let f = total_of g r (Order k) l in let more = sums_of g r l (k + 1Z) in ghost_ (alike_def (f :: more) (sums_from g r l k)); f :: more end else begin ghost_ (alike_def [] []); [] end
[@@decreases if k <= 11Z then 12Z - k else 0Z]
let (figures @ total) (g : ground) (r : region) (l : stream list) : {a : t list | a === stream_figures g r l} =
  let e = edges_of r in
  let sums = sums_of g e l 1Z in let other = total_of g e Other l in let w = weighed sums 1Z in
  ghost_ (stream_figures_def g r l;
    let sums' = sums_from g e l 1Z in let other' = sum_of g e Other l in let w' = weighed sums' 1Z in
    weighed_same sums sums' 1Z; added_same w w'; added_same sums sums';
    over_same other other' 1_000Z; nearest_same (over other 1_000Z) (over other' 1_000Z); density_same g 1Z 1Z (added sums) (added sums'); density_same g g.times 385Z (added w) (added w');
    let last = [ density g g.times 385Z (added w) ] in densities_same g w w' last;
    in_mm_same sums sums' (nearest (over other 1_000Z) :: density g 1Z 1Z (added sums) :: densities g w last));
  in_mm sums (nearest (over other 1_000Z) :: density g 1Z 1Z (added sums) :: densities g w [ density g g.times 385Z (added w) ])
