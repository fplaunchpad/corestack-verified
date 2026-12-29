(* The edges, the curve and the index of one month are right, and no other index is. *)
open Bigint
open Asked_spec
open Curve_of_spec
open Index_spec
open Plain_range
open Plain_curve
open Plain_index
open Pair_laws
open Sum_laws

(* What a question that is not refused has, as far as the figures need it. *)
let[@def] is_sound (q : question) : bool =
  let y = years q in 1Z <= y && y <= 200Z && amount_of q.balance = 12Z * y + 6Z && not (bad_balance q.balance) && 4Z <= q.least && 1Z <= q.scale.a && 1Z <= q.scale.b && 1Z <= q.far && q.far * q.scale.b <= 8Z * q.scale.a
let[@def] is_span (k : t) : bool = k = 1Z || k = 3Z || k = 12Z

(* {1 Edges} *)

(* [l] are the edges from that of [k] to that of [top]. *)
let[@def] rec edges_told (s : scale) (k : t) (top : t) (l : t list) : bool = match l with [] -> k = top + 1Z | g :: r -> k <= top && g = edge s k && edges_told s (k + 1Z) top r
let rec (none_behind @ total) (l : t list) (i : {i : t | 0Z <= i && entry_in l i === None}) : {u : unit | entry_in l (i + 1Z) === None} = entry_in_def l i; entry_in_def l (i + 1Z); match l with [] -> () | _ :: r -> if i = 0Z then () else none_behind r (i - 1Z)
let rec (summed_are @ total) (s : scale) (k : {k : t | 1Z <= k}) (n : {n : t | k <= n + 1Z}) (none : {u : unit | s.a <> 100Z * s.b || entry_in (Table_spec.known_edges ()) (k - 1Z) === None}) : {u : unit | edges_told s k n (summed_edges s k n)} =
  summed_edges_def s k n; edges_told_def s k n (summed_edges s k n);
  if n < k then () else begin edge_def s k; edge_above_def s k; if s.a = 100Z * s.b then none_behind (Table_spec.known_edges ()) (k - 1Z) else (); summed_are s (k + 1Z) n () end
[@@decreases n + 1Z - k]
(* [l] is what [table] has from place [i] on. *)
let[@def] rec behind_entry (table : t list) (i : t) (l : t list) : bool = match l with [] -> (match entry_in table i with None -> true | Some _ -> false) | v :: r -> (match entry_in table i with Some w -> w = v | None -> false) && behind_entry table (i + 1Z) r
let rec (table_moves @ total) (x : t) (table : t list) (i : {i : t | 0Z <= i}) (l : {l : t list | behind_entry table i l}) : {u : unit | behind_entry (x :: table) (i + 1Z) l} =
  behind_entry_def table i l; behind_entry_def (x :: table) (i + 1Z) l; entry_in_def (x :: table) (i + 1Z); match l with [] -> () | _ :: r -> table_moves x table (i + 1Z) r
let rec (whole_table @ total) (table : t list) : {u : unit | behind_entry table 0Z table} =
  behind_entry_def table 0Z table; entry_in_def table 0Z; match table with [] -> () | x :: r -> whole_table r; table_moves x r 0Z r
let rec (table_is @ total) (s : {s : scale | s.a = 100Z * s.b}) (k : {k : t | 1Z <= k}) (n : {n : t | k <= n + 1Z}) (l : {l : t list | behind_entry (Table_spec.known_edges ()) (k - 1Z) l}) : {u : unit | edges_told s k n (from_table s k n l)} =
  from_table_def s k n l; edges_told_def s k n (from_table s k n l); behind_entry_def (Table_spec.known_edges ()) (k - 1Z) l;
  if n < k then () else match l with [] -> summed_are s k n () | v :: r -> edge_def s k; edge_above_def s k; table_is s (k + 1Z) n r
let rec (turned_are @ total) (s : scale) (n : t) (k : {k : t | 1Z <= k && k <= n + 1Z}) (l : {l : t list | edges_told s k n l}) (rest : {rest : t list | edges_told s (2Z - k) n rest}) : {u : unit | edges_told s (1Z - n) n (turned l rest)} =
  turned_def l rest; edges_told_def s k n l;
  match l with [] -> () | g :: r -> edge_def s k; edge_def s (1Z - k); edges_told_def s (1Z - k) n ((0Z - g) :: rest); turned_are s n (k + 1Z) r ((0Z - g) :: rest)
let (edges_are @ total) (q : {q : question | 1Z <= q.far}) : {u : unit | edges_told q.scale (0Z - q.far) (q.far + 1Z) (edges_of q)} =
  let s = q.scale in let n = q.far + 1Z in edges_of_def q; edges_above_def s n;
  (if s.a = 100Z * s.b then begin whole_table (Table_spec.known_edges ()); table_is s 1Z n (Table_spec.known_edges ()) end else summed_are s 1Z n ());
  turned_are s n 1Z (edges_above s n) (edges_above s n)

(* {1 Going through the edges} *)

let rec (one_reached @ total) (s : scale) (e : t) (j : t) (k : {k : t | all_reached s e j k}) (i : {i : t | j <= i && i <= k}) : {u : unit | Curve_spec.is_reached (edge s i) e} =
  all_reached_def s e j k; if i = k then () else one_reached s e j (k - 1Z) i
[@@decreases k - i]
let (not_both @ total) (g : t) (e : t) : {u : unit | not (Curve_spec.is_reached g e && Curve_spec.is_missed g e)} = Curve_spec.is_reached_def g e; Curve_spec.is_missed_def g e; Curve_spec.margin_def ()
(* The last edge that is reached: all up to it are, and the next one is missed or behind the end. *)
let[@def] is_last (q : question) (e : t) (z : t) : bool = 0Z - q.far - 1Z <= z && z <= q.far + 1Z && all_reached q.scale e (0Z - q.far) z && (z = q.far + 1Z || Curve_spec.is_missed (edge q.scale (z + 1Z)) e)
let rec (none_open @ total) (q : question) (e : t) (z : {z : t | is_last q e z}) (j : {j : t | 0Z - q.far <= j}) : {u : unit | not (some_open q e j)} =
  some_open_def q e j; is_last_def q e z;
  if q.far + 1Z < j then () else begin
    is_open_def q.scale e j; not_both (edge q.scale j) e;
    (if j <= z then one_reached q.scale e (0Z - q.far) z j else if z + 1Z < j && all_reached q.scale e (0Z - q.far) (j - 1Z) then begin one_reached q.scale e (0Z - q.far) (j - 1Z) (z + 1Z); not_both (edge q.scale (z + 1Z)) e end else ());
    none_open q e z (j + 1Z) end
[@@decreases if q.far + 1Z < j then 0Z else q.far + 2Z - j]
let rec (one_open @ total) (q : question) (e : t) (i : {i : t | i <= q.far + 1Z && all_reached q.scale e (0Z - q.far) (i - 1Z) && is_open q.scale e i}) (j : {j : t | j <= i}) : {u : unit | some_open q e j} =
  some_open_def q e j; if j = i then () else one_open q e i (j + 1Z)
[@@decreases i - j]
let rec (last_is @ total) (q : question) (e : t) (k : {k : t | 0Z - q.far <= k && k <= q.far + 2Z && all_reached q.scale e (0Z - q.far) (k - 1Z)}) (l : {l : t list | edges_told q.scale k (q.far + 1Z) l}) :
    {u : unit | match last_reached e k l with Some z -> is_last q e z | None -> some_open q e (0Z - q.far)} =
  last_reached_def e k l; edges_told_def q.scale k (q.far + 1Z) l; is_last_def q e (k - 1Z);
  match l with
  | [] -> ()
  | g :: r -> all_reached_def q.scale e (0Z - q.far) k; is_open_def q.scale e k; if Curve_spec.is_reached g e then last_is q e (k + 1Z) r else if Curve_spec.is_missed g e then () else one_open q e k (0Z - q.far)

(* {1 The curve of a calendar month} *)

let[@def] curve_right (q : question) (k : t) (c : t) (v : curve) : bool =
  let l = reference q k c in
  v.many_ = amount_of l && v.all = sum_all l && v.apart = pairs l && v.bent = 2Z * threes l
  && v.no = (if amount_of l < q.least then 2Z else if all_equal l then 3Z else if all_but_one l then 4Z else 0Z) && (v.no <> 0Z || v.sine = Curve_spec.sine_for v.many_ v.apart v.bent)
let (curve_is @ total) (q : {q : question | is_sound q}) (k : {k : t | is_span k}) (c : {c : t | 0Z <= c && c < 12Z}) : {u : unit | curve_right q k c (curve_of q c (sums_of k [] q.balance))} =
  let l = reference q k c in
  is_sound_def q; is_span_def k; reference_is q k c; curve_of_def q c (sums_of k [] q.balance); curve_from_def q.least l; curve_right_def q k c (curve_from q.least l); means_are l; many_is l; never_beyond l; pairs_up l;
  let m = amount_of l in reason_of_def q.least m (pairs l) (2Z * threes l); Curve_spec.size_of_def (2Z * threes l); Curve_spec.under_def m (pairs l); if m < q.least then () else if all_equal l then () else ends_are l

(* What a month with a curve has: these are the premises of the statements in Lean. *)
let[@def] for_lean (n : month) : bool =
  3Z <= n.m && 0Z < n.two && n.two <= 1_000_000_000_000_000Z && (n.m - 2Z) * n.two <= 100_000_000_000_000_000Z && Curve_spec.size_of n.three < (n.m - 2Z) * n.two
  && Curve_spec.size_of ((n.m * n.s - n.together) * (n.m - 1Z)) <= 10_000_000_000_000_000Z
let[@def] has_curve (q : question) (k : t) (i : t) : bool = let l = reference q k (i mod 12Z) in not (amount_of l < q.least || all_equal l || all_but_one l)
let (premises_met @ total) (q : {q : question | is_sound q}) (k : {k : t | is_span k}) (i : {i : t | has_curve q k i}) : {u : unit | for_lean (month_at q k i)} =
  let c = i mod 12Z in let l = reference q k c in let n = month_at q k i in let m = amount_of l in
  is_sound_def q; is_span_def k; has_curve_def q k i; month_at_def q k i; for_lean_def n; at_most_201 q k c; reference_def q k c; years_within q k c q.since; means_within 12_000_000_000Z l; run_within q.balance i k; never_beyond l; pairs_up l; ends_are l;
  Curve_spec.size_of_def n.three; Curve_spec.size_of_def ((m * n.s - n.together) * (m - 1Z));
  let _ : {u : unit | m * (m - 1Z) <= 201Z * 200Z} = () in let _ : {u : unit | pairs l <= 40_200Z * 12_000_000_000Z} = () in let _ : {u : unit | (m - 2Z) * pairs l <= 199Z * pairs l} = () in
  let _ : {u : unit | 0Z - 12_000_000_000Z * m <= m * n.s && m * n.s <= 12_000_000_000Z * m} = () in
  let _ : {u : unit | let d = m * n.s - sum_all l in -4_824_000_000_000Z <= d && d <= 4_824_000_000_000Z} = () in
  let _ : {u : unit | let d = m * n.s - sum_all l in -4_824_000_000_000Z * (m - 1Z) <= d * (m - 1Z) && d * (m - 1Z) <= 4_824_000_000_000Z * (m - 1Z)} = () in ()

(* {1 One entry} *)

let[@def] entry_right (q : question) (k : t) (i : t) (e : entry) : bool =
  e.why = reason q k i && e.known = amount_of (reference q k (i mod 12Z)) && (match e.index with Some z -> e.why = 0Z && is_index q (month_at q k i) z e.cut | None -> e.why <> 0Z && e.cut = 0Z)
let (entry_is @ total) (q : {q : question | is_sound q}) (k : {k : t | is_span k}) (i : t) (v : {v : curve | curve_right q k (i mod 12Z) v}) : {u : unit | entry_right q k i (entry_of q (edges_of q) v (sum_at q.balance k i))} =
  let c = i mod 12Z in let n = month_at q k i in let x = sum_at q.balance k i in
  is_sound_def q; curve_right_def q k c v; entry_of_def q (edges_of q) v x; sum_at_def q.balance k i; reason_def q k i; month_at_def q k i; entry_right_def q k i (entry_of q (edges_of q) v x);
  without_def 1Z v.many_; without_def v.no v.many_; without_def 5Z v.many_;
  match x with
  | None -> ()
  | Some s ->
    if v.no <> 0Z then ()
    else begin
      beyond_def n; height_def n; let e = height n in
      if beyond n then begin let z = if 0Z < v.bent then 0Z - q.far - 1Z else q.far + 1Z in cut_at_def q z v.many_; is_index_def q n (if 0Z < v.bent then 0Z - q.far else q.far) 1Z end
      else begin
        edges_are q; all_reached_def q.scale e (0Z - q.far) (0Z - q.far - 1Z); last_is q e (0Z - q.far) (edges_of q);
        match last_reached e (0Z - q.far) (edges_of q) with
        | None -> ()
        | Some z -> none_open q e z (0Z - q.far); is_last_def q e z; cut_at_def q z v.many_; is_index_def q n z 0Z; is_index_def q n (0Z - q.far) 1Z; is_index_def q n q.far 1Z
      end
    end

(* There is one right index. *)
let (index_one @ total) (q : {q : question | is_sound q}) (n : month) (y : t) (c : {c : t | is_index q n y c}) (z : t) (d : {d : t | is_index q n z d}) : {u : unit | y = z && c = d} =
  is_index_def q n y c; is_index_def q n z d; is_sound_def q;
  if beyond n then ()
  else begin
    let s = q.scale in let e = height n in let low = 0Z - q.far in let high = q.far + 1Z in
    not_both (edge s low) e; not_both (edge s (y + 1Z)) e; not_both (edge s (z + 1Z)) e;
    (if all_reached s e low y && low <= y then begin one_reached s e low y low; if low <= z + 1Z && z + 1Z <= y then one_reached s e low y (z + 1Z) else () end else ());
    (if all_reached s e low z && low <= z then begin one_reached s e low z low; if low <= y + 1Z && y + 1Z <= z then one_reached s e low z (y + 1Z) else () end else ());
    if all_reached s e low high then begin one_reached s e low high low; (if low <= y + 1Z && y + 1Z <= high then one_reached s e low high (y + 1Z) else ()); if low <= z + 1Z && z + 1Z <= high then one_reached s e low high (z + 1Z) else () end else ()
  end

(* Reason 5 is given only for a month within the curve, and there is an edge at which the bounds do not decide. In Lean such an edge is within 10^-14 of E. *)
let rec (which_open @ total) (q : question) (e : t) (j : {j : t | some_open q e j}) : {i : t | j <= i && i <= q.far + 1Z && is_open q.scale e i} =
  some_open_def q e j; if is_open q.scale e j then j else which_open q e (j + 1Z)
[@@decreases if q.far + 1Z < j then 0Z else q.far + 2Z - j]
let (five_is_open @ total) (q : question) (k : t) (i : {i : t | reason q k i = 5Z}) : {j : t | has_curve q k i && not (beyond (month_at q k i)) && 0Z - q.far <= j && j <= q.far + 1Z && is_open q.scale (height (month_at q k i)) j} =
  reason_def q k i; has_curve_def q k i; which_open q (height (month_at q k i)) (0Z - q.far)
