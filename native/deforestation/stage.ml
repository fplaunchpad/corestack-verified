(* Sections 6 to 8 for one stage: the lists, the refusals, and the densities of regions and pixels. *)
open Values
open Risk_spec
open Tables

type from = {r : int | 0 <= r && r <= 30_000}

(* {1 The lists, from the last region to the first} *)

let rec (make_table @ total) (t : tally) (r : from) (rest : {l : entry list | l === table t.s r}) : {l : entry list | l === table t.s 0} =
  if r = 0 then rest
  else begin
    let s = t.s in
    let q = r - 1 in
    ghost_ (table_def s q; class_in_def q; division_in_def q);
    let a = all_at t q in
    if 1 <= a then begin
      let c = Int.Refined.div q 1000 in
      make_table t q ({ cls = c + 1; div = q - 1000 * c; losses = lost_at t q; counted = a } :: rest)
    end else make_table t q rest
  end
[@@decreases let r : int = r in r]

let rec (make_spots @ total) (t : tally) (r : from) (rest : {l : spot list | l === spots t.s r}) : {l : spot list | l === spots t.s 0} =
  if r = 0 then rest
  else begin
    let s = t.s in
    let q = r - 1 in
    ghost_ (spots_def s q; class_in_def q; division_in_def q);
    let n = pixels_at t q in
    if 1 <= n then begin
      let c = Int.Refined.div q 1000 in
      make_spots t q ({ in_class = c + 1; in_division = q - 1000 * c; pixels = n } :: rest)
    end else make_spots t q rest
  end
[@@decreases let r : int = r in r]

(* One region without a rate is enough. *)
let rec (none_left @ total) (s : stage) (r : {r : int | 0 <= r && r < 30_000 && no_rate s r}) : {u : unit | no_rate s 0} =
  ghost_ (if r = 0 then () else begin no_rate_def s (r - 1); none_left s (r - 1) end)
[@@decreases let r : int = r in r]

let rec (has_rate @ total) (s : stage) (r : {r : int | 0 <= r && not (no_rate s r)}) (q : {q : int | r <= q && q < 30_000 && 1 <= pixels_of s q}) :
    {u : unit | match rate_of s q with None -> false | Some _ -> true} =
  ghost_ (no_rate_def s r; if r = q then () else has_rate s (r + 1) q)
[@@decreases let r : int = r in 30_000 - r]

(* The regions with their rates, or nothing when one has no rate. *)
let rec (make_shares @ total) (t : tally) (k : {k : sums | sums_of t.s k}) (r : from)
    (rest : {l : share list | l === shares t.s r && Spreading.fair l && not (no_rate t.s r)}) :
    {o : share list option | match o with None -> no_rate t.s 0 | Some l -> l === shares t.s 0 && Spreading.fair l && not (no_rate t.s 0)} =
  if r = 0 then Some rest
  else begin
    let s = t.s in
    let q = r - 1 in
    ghost_ (shares_def s q; no_rate_def s q);
    let n = pixels_at t q in
    if 1 <= n then
      match rate_at t k q with
      | None -> ghost_ (is_fraction_def None; none_left s q); None
      | Some f ->
        ghost_ (is_fraction_def (Some f));
        let l = { n; l = f.hit; a = f.out_of } :: rest in
        ghost_ (Spreading.fair_def l);
        make_shares t k q l
    else make_shares t k q rest
  end
[@@decreases let r : int = r in r]

(* {1 The densities of the regions} *)

(* [d] is the smaller of P and x * l / a, rounded down, in whole numbers. *)
let[@def] rounded (x : Spreading.fraction) (l : int) (a : int) (d : int) =
  Spreading.floors (Bigint.mul x.yn (Bigint.of_int l)) (Bigint.mul x.yd (Bigint.of_int a)) d

(* [d] is right for region [r], when it has pixels. *)
let[@def] region_gets : stage @ immutable total -> (Spreading.fraction @ immutable total -> (int -> int -> bool) @ total stateless) @ total stateless = fun s x r d ->
  if 1 <= pixels_of s r then (match rate_of s r with Some f -> rounded x f.hit f.out_of d | None -> false) else d = 0

type level = {x : Spreading.fraction | 0Z <= x.yn}

let (region_densities @ total) (t : {t : tally | not (no_rate t.s 0)}) (k : {k : sums | sums_of t.s k}) (x : level) (z : {z : column | Iarray.length z = 30_000}) :
    {d : column | Iarray.length d = 30_000 && Fill.every ((region_gets t.s) x) d 0 30_000} =
  let s = t.s in
  Fill.tabulate ((region_gets s) x) 30_000 (fun r ->
    let n = pixels_at t r in
    if 1 <= n then
      match rate_at t k r with
      | Some f ->
        ghost_ (is_fraction_def (Some f));
        let d = Spreading.density x f.hit f.out_of in
        ghost_ (rounded_def x f.hit f.out_of d; region_gets_def s x r d);
        d
      | None -> ghost_ (has_rate s 0 r); 0
    else begin ghost_ (region_gets_def s x r 0); 0 end) z

let (region_at @ total) (s : ready) (x : level) (d : {d : column | Iarray.length d = 30_000 && Fill.every ((region_gets s) x) d 0 30_000})
    (r : {r : region | 1 <= pixels_of s r}) :
    {v : int | v = item d r && density_of s (Real.of_fraction x.yn x.yd) r v && 0 <= v && v <= 625_000_000} =
  let v = get d r in
  ghost_ (item_def d r; Fill.every_at ((region_gets s) x) d r 0 30_000; region_gets_def s x r v; density_of_def s (Real.of_fraction x.yn x.yd) r v;
    fraction s r; is_fraction_def (rate_of s r);
    match rate_of s r with
    | Some f -> rounded_def x f.hit f.out_of v; Spreading.floors_down x f.hit f.out_of v
    | None -> ());
  v

(* {1 The lines of the result} *)

let rec (make_outcomes @ total) (t : {t : tally | not (no_rate t.s 0)}) (k : {k : sums | sums_of t.s k}) (x : level)
    (d : {d : column | Iarray.length d = 30_000 && Fill.every ((region_gets t.s) x) d 0 30_000}) (r : from)
    (rest : {l : outcome list | are_outcomes t.s (Real.of_fraction x.yn x.yd) r l}) :
    {l : outcome list | are_outcomes t.s (Real.of_fraction x.yn x.yd) 0 l} =
  if r = 0 then rest
  else begin
    let s = t.s in
    let q = r - 1 in
    let n = pixels_at t q in
    if 1 <= n then
      match rate_at t k q with
      | Some f ->
        let c = Int.Refined.div q 1000 in
        let l = { o_class = c + 1; o_division = q - 1000 * c; o_pixels = n; o_origin = f.origin; o_lost = f.hit; o_counted = f.out_of;
                  o_density = region_at s x d q } :: rest in
        ghost_ (class_in_def q; division_in_def q; are_outcomes_def s (Real.of_fraction x.yn x.yd) q l);
        make_outcomes t k x d q l
      | None -> ghost_ (has_rate s 0 q; are_outcomes_def s (Real.of_fraction x.yn x.yd) 0 []); make_outcomes t k x d q rest
    else begin
      ghost_ (are_outcomes_def s (Real.of_fraction x.yn x.yd) q rest);
      make_outcomes t k x d q rest
    end
  end
[@@decreases let r : int = r in r]

(* {1 The pixels} *)

(* The density of a pixel, when [d] has those of the regions. *)
let[@def] pixel_gets : stage @ immutable total -> (column @ immutable total -> (int -> int -> bool) @ total stateless) @ total stateless = fun s d i v ->
  v = (if item s.within i = 1 && item s.now i = 1 then item d (place s i)
       else if item s.within i = 1 && item s.now i = 0 then 0 else -1)

let (pixels @ total) (s : ready) (c : {c : column | knows s c}) (d : column) :
    {v : column | Iarray.length v = Iarray.length s.within && Fill.every ((pixel_gets s) d) v 0 (Iarray.length s.within)} =
  Fill.tabulate ((pixel_gets s) d) (Iarray.length s.within) (fun i ->
    let r = place_at s c i in
    ghost_ (place_def s i);
    let v = if get s.within i = 1 then (let w = get s.now i in if w = 1 then get d r else if w = 0 then 0 else -1) else -1 in
    ghost_ (pixel_gets_def s d i v);
    v) s.within

(* The region of a pixel that can lose forest is one of the 30,000, and has a pixel. *)
let (place_range @ total) (s : ready) (i : {i : int | 0 <= i && i < Iarray.length s.within}) :
    {u : unit | place s i < 30_000 && (0 <= place s i) = (item s.within i = 1 && item s.now i = 1)} =
  ghost_ (place_def s i; ready_def s; clean_at s (Iarray.length s.within) i; clean_def s i;
    Classes.class_range s.limit (item s.near_now i); number_def (class_of s.limit (item s.near_now i)) (item s.part i))

let rec (is_counted @ total) (s : stage) (i : int) (n : {n : int | 0 <= i && i < n}) : {u : unit | 1 <= By_key.sum (place s) By_key.one (place s i) n} =
  ghost_ (let r = place s i in
    By_key.sum_def (place s) By_key.one r n; By_key.one_def (n - 1);
    By_key.count_def (place s) r (n - 1); By_key.count_range (place s) r (n - 1);
    if i = n - 1 then () else is_counted s i (n - 1))
[@@decreases let n : int = n in if 0 < n then n else 0]

let (has_pixel @ total) (s : ready) (i : {i : int | 0 <= i && i < Iarray.length s.within && 0 <= place s i}) :
    {u : unit | 1 <= pixels_of s (place s i)} =
  ghost_ (is_counted s i (Iarray.length s.within); pixels_of_def s (place s i); By_key.count_def (place s) (place s i) (Iarray.length s.within))

type regions_of = {c : column | Iarray.length c = 30_000}

let rec (all_right @ total) (s : ready) (x : level) (d : {d : regions_of | Fill.every ((region_gets s) x) d 0 30_000})
    (v : {v : column | Iarray.length v = Iarray.length s.within && Fill.every ((pixel_gets s) d) v 0 (Iarray.length s.within)})
    (n : {n : int | 0 <= n && n <= Iarray.length s.within}) :
    {u : unit | pixel_densities s (Real.of_fraction x.yn x.yd) v n} =
  ghost_ (pixel_densities_def s (Real.of_fraction x.yn x.yd) v n;
    if n = 0 then () else begin
      let i = n - 1 in
      all_right s x d v i;
      Fill.every_at ((pixel_gets s) d) v i 0 (Iarray.length s.within);
      item_def v i; pixel_gets_def s d i (item v i); pixel_density_def s (Real.of_fraction x.yn x.yd) i (item v i);
      place_range s i;
      if 0 <= place s i then begin has_pixel s i; let _ = region_at s x d (place s i) in () end else ()
    end)
[@@decreases let n : int = n in n]

(* The sum of the densities. A density above 0 belongs to a pixel that can lose forest. *)
let rec (add_pixels @ total) (s : ready) (d : regions_of)
    (v : {v : column | Iarray.length v = Iarray.length s.within && Fill.every ((pixel_gets s) d) v 0 (Iarray.length s.within)})
    (ok : ((r : {r : region | 1 <= pixels_of s r}) -> {u : unit | 0 <= item d r}) @ total)
    (i : {i : int | 0 <= i && i <= Iarray.length s.within}) (a : {a : int | a = handed_out s v i}) :
    {a : int | a = handed_out s v (Iarray.length s.within)} =
  if i = Iarray.length s.within then a
  else begin
    let w = Iarray.Refined.get v i in
    ghost_ (Fill.every_at ((pixel_gets s) d) v i 0 (Iarray.length s.within); item_def v i; pixel_gets_def s d i w; place_range s i;
            handed_out_def s v (i + 1);
            if 0 <= place s i then begin has_pixel s i; ok (place s i) end else ());
    add_pixels s d v ok (i + 1) (if 0 < w then a + w else a)
  end
[@@decreases let i : int = i in Iarray.length s.within - i]

(* {1 The stage} *)

(* [c] has the classes of the distances, and [z] gives arrays. *)
let (stage @ total) (s : {s : ready | 0 <= s.amount}) (c : {c : column | knows s c}) (z : {z : column | Iarray.length z = 30_000})
    (y : {y : column | Iarray.length y = 30}) : {r : stage_result | is_stage s r} =
  let k = count s c z in
  let t = { s; k } in
  let k = add_up t y in
  ghost_ (table_def s 30_000; spots_def s 30_000; shares_def s 30_000; no_rate_def s 30_000; Spreading.fair_def []);
  let fitted = make_table t 30_000 [] in
  let asked = make_spots t 30_000 [] in
  let total = s.amount in
  match make_shares t k 30_000 [] with
  | None ->
    let r = { fitted; asked; total; answer = No_rate } in
    ghost_ (is_stage_def s r); r
  | Some p ->
    ghost_ (too_much_def s);
    if room p < Bigint.of_int total then begin
      let r = { fitted; asked; total; answer = No_room } in
      ghost_ (is_stage_def s r); r
    end else begin
      let x = Spreading.level p total in
      let d = region_densities t k x z in
      ghost_ (are_outcomes_def s (Real.of_fraction x.yn x.yd) 30_000 []);
      let outcomes = make_outcomes t k x d 30_000 [] in
      let densities = pixels s c d in
      ghost_ (all_right s x d densities (Iarray.length s.within); handed_out_def s densities 0);
      let sum = add_pixels s d densities (fun r -> let _ = region_at s x d r in ()) 0 0 in
      let q = { outcomes; densities; rest = total - sum; level = ghost_ (Real.of_fraction x.yn x.yd) } in
      ghost_ (is_spread_def s q);
      let r = { fitted; asked; total; answer = Spread q } in
      ghost_ (is_stage_def s r); r
    end
