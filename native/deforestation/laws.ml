(* Laws about the results. They follow from the definition alone, for any result that satisfies it,
   whichever program gives it. *)
open Values
open Risk_spec
open Tables

(* {1 No pixel gets more than P} *)

let (exact_range @ total) (x : Real.t) (l : {l : int | 0 <= l}) (a : {a : int | 1 <= a && Real.le (Real.of_bigint 0Z) x}) :
    {u : unit | Real.le (Real.of_bigint 0Z) (exact x l a) && Real.le (exact x l a) (Real.of_bigint 625_000_000Z)} =
  ghost_ (exact_def x l a;
    let f = Real.of_fraction (Bigint.of_int l) (Bigint.of_int a) in
    let _ : {u : unit | Real.le (Real.of_bigint 0Z) f} = () in
    let _ : {u : unit | Real.le (Real.of_bigint 0Z) (Real.mul x f)} = () in
    ())

let (region_limit @ total) (s : ready) (x : {x : Real.t | Real.le (Real.of_bigint 0Z) x}) (r : region) (d : {d : int | density_of s x r d}) :
    {u : unit | 0 <= d && d <= 625_000_000} =
  ghost_ (density_of_def s x r d; fraction s r; is_fraction_def (rate_of s r);
    match rate_of s r with
    | Some f -> exact_range x f.hit f.out_of; down_def (exact x f.hit f.out_of) d
    | None -> ())

let rec (pixel_at @ total) (s : stage) (x : Real.t) (v : column) (n : int) (i : {i : int | 0 <= i && i < n && pixel_densities s x v n}) :
    {u : unit | pixel_density s x i (item v i)} =
  ghost_ (pixel_densities_def s x v n; if i = n - 1 then () else pixel_at s x v (n - 1) i)
[@@decreases let n : int = n in if 0 < n then n else 0]

let (level_sign @ total) (p : share list) (t : int) (x : {x : Real.t | is_level p t x}) : {u : unit | Real.le (Real.of_bigint 0Z) x} =
  ghost_ (is_level_def p t x)

(* The density of a pixel is from 0 to P, or -1 where there is nothing to say. *)
let (pixel_limit @ total) (s : ready) (p : {p : spread | is_spread s p}) (i : {i : int | 0 <= i && i < Iarray.length s.within}) :
    {u : unit | -1 <= item p.densities i && item p.densities i <= 625_000_000
      && (0 <= item p.densities i) = (item s.within i = 1 && (item s.now i = 1 || item s.now i = 0))} =
  ghost_ (let x = p.level in
    is_spread_def s p; level_sign (shares s 0) s.amount x;
    pixel_at s x p.densities (Iarray.length s.within) i; pixel_density_def s x i (item p.densities i); Stage.place_range s i;
    if 0 <= place s i then region_limit s x (place s i) (item p.densities i) else ())

(* {1 The densities and [rest] add up to T} *)

(* How many of the first [n] pixels can lose forest. *)
let[@def] rec movable (s : stage) (n : int) = if 0 < n then movable s (n - 1) + (if 0 <= place s (n - 1) then 1 else 0) else 0
[@@decreases let n : int = n in if 0 < n then n else 0]

let[@def] rate_exact (s : stage) (x : Real.t) (r : int) : Real.t @ ghost = ghost_ (
  match rate_of s r with Some f -> exact x f.hit f.out_of | None -> Real.of_bigint 0Z)

type size = {n : int | 0 <= n && n <= 16_777_216}

(* The densities of the pixels of one region: each is less than 1 below the exact one. *)
let rec (region_sum @ total) (s : ready) (x : {x : Real.t | Real.le (Real.of_bigint 0Z) x}) (v : column) (r : region)
    (n : {n : size | n <= Iarray.length s.within && pixel_densities s x v n}) :
    {u : unit | (let c = By_key.sum (place s) By_key.one r n in
      let d = By_key.sum (place s) (item v) r n in
      let e = Real.mul (Real.of_bigint (Bigint.of_int c)) (rate_exact s x r) in
      0 <= c && c <= n && 0 <= d && d <= 625_000_000 * c && Real.le (Real.of_bigint (Bigint.of_int d)) e
      && (c = 0 || Real.lt (Real.sub e (Real.of_bigint (Bigint.of_int c))) (Real.of_bigint (Bigint.of_int d))))} =
  ghost_ (pixel_densities_def s x v n; By_key.sum_def (place s) By_key.one r n; By_key.sum_def (place s) (item v) r n;
    if n = 0 then () else begin
      let i = n - 1 in
      region_sum s x v r i; By_key.one_def i; Stage.place_range s i; pixel_density_def s x i (item v i);
      if place s i = r then begin
        region_limit s x r (item v i); density_of_def s x r (item v i); rate_exact_def s x r;
        match rate_of s r with Some f -> down_def (exact x f.hit f.out_of) (item v i) | None -> ()
      end else ()
    end)
[@@decreases let n : int = n in n]

let (one_region @ total) (s : {s : ready | not (no_rate s 0)}) (x : Real.t) (r : region) :
    {u : unit | exact_sum x (shares s r) ===
      Real.add (Real.mul (Real.of_bigint (Bigint.of_int (pixels_of s r))) (rate_exact s x r)) (exact_sum x (shares s (r + 1)))} =
  ghost_ (shares_def s r; rate_exact_def s x r; fraction s r; is_fraction_def (rate_of s r); region_range s r;
    exact_sum_def x (shares s r);
    if 1 <= pixels_of s r then Stage.has_rate s 0 r else ())

let rec (with_range @ total) (s : stage) (m : int) (n : {n : int | 0 <= n}) :
    {u : unit | 0 <= By_key.with_key (place s) By_key.one m n && By_key.with_key (place s) By_key.one m n <= n} =
  ghost_ (By_key.with_key_def (place s) By_key.one m n;
    if n = 0 then () else begin By_key.one_def (n - 1); with_range s m (n - 1) end)
[@@decreases let n : int = n in n]

(* The regions before [m] together, against the exact densities from [m] on. *)
let rec (regions_sum @ total) (s : {s : ready | not (no_rate s 0)}) (x : {x : Real.t | Real.le (Real.of_bigint 0Z) x})
    (v : {v : column | pixel_densities s x v (Iarray.length s.within)}) (m : {m : int | 0 <= m && m <= 30_000}) :
    {u : unit | (let n = Iarray.length s.within in
      let c = By_key.all_keys (place s) By_key.one m n in
      let d = By_key.all_keys (place s) (item v) m n in
      let e = Real.sub (exact_sum x (shares s 0)) (exact_sum x (shares s m)) in
      0 <= c && c <= n && 0 <= d && d <= 625_000_000 * c
      && Real.le (Real.of_bigint (Bigint.of_int d)) e
      && (if c = 0 then e === Real.of_bigint 0Z else Real.lt (Real.sub e (Real.of_bigint (Bigint.of_int c))) (Real.of_bigint (Bigint.of_int d))))} =
  ghost_ (let n = Iarray.length s.within in
    ready_def s; By_key.kept (place s) By_key.one m n; with_range s m n; By_key.all_keys_def (place s) By_key.one m n; By_key.all_keys_def (place s) (item v) m n;
    if m = 0 then () else begin
      let r = m - 1 in
      regions_sum s x v r; region_sum s x v r n; one_region s x r;
      pixels_of_def s r; By_key.count_def (place s) r n
    end)
[@@decreases let m : int = m in m]

let rec (all_places @ total) (s : ready) (v : column) (n : {n : size | n <= Iarray.length s.within}) :
    {u : unit | By_key.with_key (place s) By_key.one 30_000 n = movable s n && By_key.with_key (place s) (item v) 30_000 n = handed_out s v n
      && 0 <= movable s n && movable s n <= n} =
  ghost_ (By_key.with_key_def (place s) By_key.one 30_000 n; By_key.with_key_def (place s) (item v) 30_000 n; movable_def s n; handed_out_def s v n;
    if n = 0 then () else begin By_key.one_def (n - 1); Stage.place_range s (n - 1); all_places s v (n - 1) end)
[@@decreases let n : int = n in n]

let rec (no_level @ total) (p : {p : share list | Spreading.fair p}) : {u : unit | exact_sum (Real.of_bigint 0Z) p === Real.of_bigint 0Z} =
  ghost_ (exact_sum_def (Real.of_bigint 0Z) p; Spreading.fair_def p;
    match p with [] -> () | h :: t -> exact_def (Real.of_bigint 0Z) h.l h.a; no_level t)

let rec (shares_fair @ total) (s : ready) (r : {r : int | 0 <= r && r <= 30_000}) : {u : unit | Spreading.fair (shares s r)} =
  ghost_ (shares_def s r; Spreading.fair_def (shares s r);
    if r = 30_000 then () else begin fraction s r; is_fraction_def (rate_of s r); shares_fair s (r + 1) end)
[@@decreases let r : int = r in 30_000 - r]

(* Together they are T, and [rest] is 0 or less than one square millimetre for each pixel that can
   lose forest. *)
let (adds_up @ total) (s : {s : ready | not (no_rate s 0)}) (p : {p : spread | is_spread s p}) :
    {u : unit | handed_out s p.densities (Iarray.length s.within) + p.rest = s.amount
      && 0 <= p.rest && (p.rest = 0 || p.rest < movable s (Iarray.length s.within))} =
  ghost_ (let x = p.level in
    let v = p.densities in
    let n = Iarray.length s.within in
    is_spread_def s p; ready_def s; level_sign (shares s 0) s.amount x; is_level_def (shares s 0) s.amount x;
    shares_fair s 0; (if s.amount = 0 then no_level (shares s 0) else ());
    regions_sum s x v 30_000; shares_def s 30_000; exact_sum_def x (shares s 30_000);
    By_key.kept (place s) By_key.one 30_000 n; By_key.kept (place s) (item v) 30_000 n; all_places s v n)

(* {1 There is only one answer} *)

let rec (share_at @ total) (s : ready) (x : Real.t) (z : Real.t) (r : {r : int | 0 <= r && r <= 30_000 && Spreading.same_shares x z (shares s r)})
    (q : {q : region | r <= q && 1 <= pixels_of s q}) : {u : unit | rate_exact s x q === rate_exact s z q} =
  ghost_ (shares_def s r; Spreading.same_shares_def x z (shares s r); rate_exact_def s x q; rate_exact_def s z q;
    fraction s r; is_fraction_def (rate_of s r);
    if r = q then () else share_at s x z (r + 1) q)
[@@decreases let r : int = r in 30_000 - r]

let (one_density @ total) (s : stage) (x : Real.t) (z : Real.t) (r : {r : int | rate_exact s x r === rate_exact s z r})
    (d : {d : int | density_of s x r d}) (e : {e : int | density_of s z r e}) : {u : unit | d = e} =
  ghost_ (rate_exact_def s x r; rate_exact_def s z r; density_of_def s x r d; density_of_def s z r e;
    match rate_of s r with Some f -> Spreading.one_down (exact x f.hit f.out_of) d e | None -> ())

let rec (one_list @ total) (s : ready) (x : Real.t) (z : {z : Real.t | Spreading.same_shares x z (shares s 0)}) (r : {r : int | 0 <= r && r <= 30_000})
    (l : {l : outcome list | are_outcomes s x r l}) (k : {k : outcome list | are_outcomes s z r k}) : {u : unit | l === k} =
  ghost_ (are_outcomes_def s x r l; are_outcomes_def s z r k;
    if r = 30_000 then ()
    else if 1 <= pixels_of s r then
      match l, k with
      | h :: t, g :: u -> share_at s x z 0 r; one_density s x z r h.o_density g.o_density; one_list s x z (r + 1) t u
      | _ -> ()
    else one_list s x z (r + 1) l k)
[@@decreases let r : int = r in 30_000 - r]

let (one_pixel @ total) (s : ready) (x : Real.t) (z : {z : Real.t | Spreading.same_shares x z (shares s 0)}) (i : {i : int | 0 <= i && i < Iarray.length s.within})
    (d : {d : int | pixel_density s x i d}) (e : {e : int | pixel_density s z i e}) : {u : unit | d = e} =
  ghost_ (pixel_density_def s x i d; pixel_density_def s z i e; Stage.place_range s i;
    if 0 <= place s i then begin Stage.has_pixel s i; share_at s x z 0 (place s i); one_density s x z (place s i) d e end else ())

let (one_spread @ total) (s : ready) (p : {p : spread | is_spread s p}) (q : {q : spread | is_spread s q}) :
    {u : unit | p.outcomes === q.outcomes && p.densities === q.densities && p.rest = q.rest} =
  ghost_ (let x = p.level in
    let z = q.level in
    let a = p.densities in
    let b = q.densities in
    let n = Iarray.length s.within in
    is_spread_def s p; is_spread_def s q; shares_fair s 0; Spreading.one_answer (shares s 0) s.amount x z;
    one_list s x z 0 p.outcomes q.outcomes;
    Vox_iarray.extensional a b (fun i ->
      Vox_iarray.at_outside a i; Vox_iarray.at_outside b i;
      if 0 <= i && i < n then begin
        pixel_at s x a n i; pixel_at s z b n i; one_pixel s x z i (item a i) (item b i);
        Vox_iarray.at_get a i; Vox_iarray.at_get b i; item_def a i; item_def b i
      end else ()))

(* Equal in everything but [level], which is not kept when the program runs. *)
let[@def] same_answer (a : answer) (b : answer) : bool @ ghost = ghost_ (
  match a, b with
  | No_rate, No_rate -> true
  | No_room, No_room -> true
  | Spread p, Spread q -> p.outcomes === q.outcomes && p.densities === q.densities && p.rest = q.rest
  | _ -> false)

let[@def] same_stage (a : stage_result) (b : stage_result) : bool @ ghost = ghost_ (
  a.fitted === b.fitted && a.asked === b.asked && a.total = b.total && same_answer a.answer b.answer)

let[@def] same_result (a : result) (b : result) : bool @ ghost = ghost_ (
  match a, b with
  | Bad_input, Bad_input -> true
  | No_loss, No_loss -> true
  | Risk v, Risk w -> v.threshold === w.threshold && same_stage v.test w.test && same_stage v.application w.application
  | _ -> false)

let (one_stage @ total) (s : ready) (a : {a : stage_result | is_stage s a}) (b : {b : stage_result | is_stage s b}) : {u : unit | same_stage a b} =
  ghost_ (is_stage_def s a; is_stage_def s b; same_stage_def a b; same_answer_def a.answer b.answer;
    match a.answer, b.answer with Spread p, Spread q -> one_spread s p q | _ -> ())

let rec (not_before @ total) (m : maps) (low : int) (k : int) (j : {j : int | 0 <= j && j < k && none_before m low k}) : {u : unit | not (enough m low j)} =
  ghost_ (none_before_def m low k; if j = k - 1 then () else not_before m low (k - 1) j)
[@@decreases let k : int = k in if 0 < k then k else 0]

let (one_threshold @ total) (m : maps) (a : {a : threshold | is_threshold m a}) (b : {b : threshold | is_threshold m b}) : {u : unit | a === b} =
  ghost_ (is_threshold_def m a; is_threshold_def m b;
    if a.k < b.k then not_before m a.low b.k a.k else if b.k < a.k then not_before m a.low a.k b.k else ())

(* The two stages of a valid map have what the laws above ask for. *)
let (stages_ready @ total) (m : {m : maps | valid m}) (far : {far : int | 0 <= far && far <= 200_000}) (t : int) :
    {u : unit | ready (test_stage m far t) && ready (application_stage m far t)} =
  ghost_ (valid_def m; test_stage_def m far t; application_stage_def m far t;
    Risk.test_clean m far t (size m); Risk.application_clean m far t (size m);
    ready_def (test_stage m far t); ready_def (application_stage m far t))

(* N is at least 37, and small enough for every step, and the bin is one of 4,000. *)
let (threshold_range @ total) (m : {m : maps | valid m && losses m.inside m.s1 m.s3 (size m) <> 0}) (a : {a : threshold | is_threshold m a}) :
    {u : unit | 37 <= a.far && a.far <= 200_000 && a.k < 4_000} =
  ghost_ (is_threshold_def m a; valid_def m; Threshold.losses_range m.inside m.s1 m.s3 (size m); Threshold.least_range m (size m);
    if a.k < 4_000 then () else begin
      not_before m a.low a.k 3_999; enough_def m a.low 3_999; up_to_def m a.low 3_999;
      Threshold.all_in_bins m a.low (size m); By_key.kept ((bin m) a.low) By_key.one 4_000 (size m)
    end)

let (one_result @ total) (m : maps) (a : {a : result | is_result m a}) (b : {b : result | is_result m b}) : {u : unit | same_result a b} =
  ghost_ (is_result_def m a; is_result_def m b; same_result_def a b;
    match a, b with
    | Risk v, Risk w ->
      one_threshold m v.threshold w.threshold; threshold_range m v.threshold;
      is_seen_def m v.test.total; is_seen_def m w.test.total; is_expected_def m v.application.total; is_expected_def m w.application.total;
      let far = v.threshold.far in
      let t = v.test.total in
      let u = v.application.total in
      stages_ready m far t; stages_ready m far u;
      one_stage (test_stage m far t) v.test w.test; one_stage (application_stage m far u) v.application w.application
    | _ -> ())

(* {1 For the whole result}  The sum and the limit for each of the two stages. *)

(* For a stage with status 0: its densities and [rest] add up to its T, [rest] is as small as the
   rule says, and pixel [i] gets at most P. *)
let[@def] shared_out (s : stage) (r : stage_result) (i : int) =
  match r.answer with
  | Spread p ->
    handed_out s p.densities (Iarray.length s.within) + p.rest = r.total
    && 0 <= p.rest && (p.rest = 0 || p.rest < movable s (Iarray.length s.within))
    && -1 <= item p.densities i && item p.densities i <= 625_000_000
  | No_rate | No_room -> true

let (stage_shared_out @ total) (s : ready) (r : {r : stage_result | is_stage s r}) (i : {i : int | 0 <= i && i < Iarray.length s.within}) :
    {u : unit | shared_out s r i} =
  ghost_ (is_stage_def s r; shared_out_def s r i;
    match r.answer with Spread p -> adds_up s p; pixel_limit s p i | No_rate -> () | No_room -> ())

let (result_shared_out @ total) (m : maps) (w : {w : whole | is_result m (Risk w)}) (i : {i : int | 0 <= i && i < Risk_spec.size m}) :
    {u : unit | shared_out (test_stage m w.threshold.far w.test.total) w.test i
      && shared_out (application_stage m w.threshold.far w.application.total) w.application i} =
  ghost_ (is_result_def m (Risk w); threshold_range m w.threshold;
    let far = w.threshold.far in
    let t = w.test.total in
    let u = w.application.total in
    stages_ready m far t; stages_ready m far u; test_stage_def m far t; application_stage_def m far u;
    stage_shared_out (test_stage m far t) w.test i; stage_shared_out (application_stage m far u) w.application i)
