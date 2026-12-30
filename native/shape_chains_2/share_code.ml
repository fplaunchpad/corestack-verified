(* How long the lines are in an outline, sooner than in the definition. Of the outline only the edges are looked at that reach the latitudes of an edge of a line, a share is put into
   lowest terms, and lengths that are in with all of their edge are added up as whole numbers. The lemmas on edges that are far are those of native/recharge/stream.ml, which cannot
   be linked here without its reader of files. Two fractions are taken for the same when they are the same real number. *)
open Bigint
open In_streams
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
(* The two numbers as products with their greatest common divisor, found by division with a remainder again and again. *)
type parts = { common : t; m : t; e : t }
let rec (split @ total) (n : {n : t | 0Z <= n}) (d : {d : t | 0Z <= d}) : {r : parts | n = r.common * r.m && d = r.common * r.e && 0Z <= r.common && 0Z <= r.m && 0Z <= r.e && (r.common <> 0Z || (n = 0Z && d = 0Z))} =
  if d = 0Z then { common = n; m = 1Z; e = 0Z }
  else begin
    let q = n / d in let left = n - q * d in let _ : {u : unit | 0Z <= left && left < d && 0Z <= q} = () in
    let r = split d left in ghost_ (let _ : {u : unit | r.common * (q * r.m + r.e) = q * (r.common * r.m) + r.common * r.e} = () in let _ : {u : unit | 0Z <= q * r.m} = () in ());
    { common = r.common; m = q * r.m + r.e; e = r.m } end
[@@decreases d]
let (lowest @ total) (f : fraction) : {g : fraction | same_value g f} =
  let n = f.n in let d : t = f.d in
  ghost_ (value_is f);
  if d = 1Z || n < 0Z then f
  else begin
    let r = split n d in let g = r.common in let m = r.m in let e = r.e in
    let _ : {u : unit | 0Z < g && 0Z < e} = (let _ : {u : unit | e <> 0Z || g * e = 0Z} = () in ()) in
    let h = { n = m; d = e } in
    ghost_ (value_is h; times_is g m; times_is g e; let x = value h in
      let _ : {u : unit | R.mul x (real d) === real n} = (let _ : {u : unit | R.mul x (R.mul (real g) (real e)) === R.mul (real g) (R.mul x (real e))} = () in ()) in by_times x (value f) (real d));
    h end
let (share_of @ total) (r : edge list list) (p : point) (q : point) : {f : fraction | same_value f (share r p q)} =
  let low = if p.y <= q.y then p.y else q.y in let high = if p.y <= q.y then q.y else p.y in
  let m = near_parts r low high in
  let f = share m p q in
  ghost_ (Share_laws.share_pieces m p q;
    Share_laws.cut_alike r p q (Share_laws.cutting m p q) (fun s ->
      Share_laws.ends_are (); Share_laws.zero_def (); Share_laws.one_def (); whole_def 0Z; whole_def 1Z; less_def (Share_laws.zero ()) s; less_def s (Share_laws.one ());
      Share_laws.share_right m p q s; near_parts_same p q s low high r));
  lowest f

(* {1 Sums}  A whole number of thousandths of a mm and a fraction. *)

type sum = { sure : t; rest : fraction }
let[@def] worth (a : sum) : R.t @ ghost = ghost_ (R.add (real a.sure) (value a.rest))
let (empty @ total) (u : unit) : {a : sum | worth a === real 0Z} = let a = { sure = 0Z; rest = whole 0Z } in ghost_ (worth_def a; whole_is 0Z); a
let (put_on @ total) (a : sum) (f : fraction) : {b : sum | worth b === R.add (worth a) (value f)} =
  let d : t = f.d in
  if d = 1Z then begin let b = { sure = a.sure + f.n; rest = a.rest } in ghost_ (worth_def a; worth_def b; value_is f); b end
  else begin let b = { sure = a.sure; rest = plus a.rest f } in ghost_ (worth_def a; worth_def b; plus_is a.rest f); b end
let (closed @ total) (a : sum) : {f : fraction | value f === worth a} = let f = plus (whole a.sure) a.rest in ghost_ (worth_def a; whole_is a.sure; plus_is (whole a.sure) a.rest); f

let rec (along @ total) (g : ground) (r : edge list list) (from : point) (l : path) (a : sum) (onto : fraction @ ghost) : {b : sum | R.add (worth b) (value onto) === R.add (worth a) (value (path_sum g r from l onto))} =
  ghost_ (path_sum_def g r from l onto);
  match l with
  | [] -> a
  | next :: more ->
    let f = share_of r from next in
    ghost_ (let k = length_of g.kx g.ky from next in amount_of_def g r from next; scaled_is k (share r from next); scaled_is k f; value_is f; plus_is (amount_of g r from next) (path_sum g r next more onto));
    let b = if f.n = 0Z then a else put_on a (scaled (length_of g.kx g.ky from next) f) in along g r next more b onto
let rec (along_all @ total) (g : ground) (r : edge list list) (l : path list) (a : sum) (onto : fraction @ ghost) : {b : sum | R.add (worth b) (value onto) === R.add (worth a) (value (paths_sum g r l onto))} =
  ghost_ (paths_sum_def g r l onto);
  match l with
  | [] -> a
  | [] :: more -> along_all g r more a onto
  | (first :: p) :: more -> let b = along g r first p a (ghost_ (paths_sum g r more onto)) in along_all g r more b onto

(* A length in whole mm depends on the number and not on how it is written. *)
let (nearest_same @ total) (a : fraction) (b : {b : fraction | same_value a b}) : {u : unit | nearest a = nearest b} @ ghost = ghost_ (nearest_is a; nearest_is b; one_nearest (value a) (nearest a) (nearest b))
let (over_same @ total) (a : fraction) (b : {b : fraction | same_value a b}) (k : above) : {u : unit | same_value (over a k) (over b k)} @ ghost = ghost_ (over_is a k; over_is b k; by_times (value (over a k)) (value (over b k)) (real k))
