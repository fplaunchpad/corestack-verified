(* Section 6: the counts of every region in one pass over the pixels each, the sums of a class over
   its divisions, and the rate of a region. *)
open Values
open Risk_spec

(* {1 What is needed of a stage} *)

let[@def] clean (s : stage) (i : int) =
  (item s.within i <> 1 || (0 <= item s.part i && item s.part i <= 999))
  && (not (counted s.within s.before s.after i) || 25 <= item s.near i)
  && (not (item s.within i = 1 && item s.now i = 1) || 25 <= item s.near_now i)

(* The first [n] pixels are clean. *)
let[@def] rec all_clean (s : stage) (n : int) = if 0 < n then all_clean s (n - 1) && clean s (n - 1) else true
[@@decreases let n : int = n in if 0 < n then n else 0]

let[@def] ready (s : stage) =
  Iarray.length s.within <= 16_777_216 && 0 <= s.limit && s.limit <= 200_000 && 0 <= s.choice && s.choice <= 2
  && all_clean s (Iarray.length s.within)

let rec (clean_at @ total) (s : stage) (n : int) (i : {i : int | 0 <= i && i < n && all_clean s n}) : {u : unit | clean s i} =
  ghost_ (all_clean_def s n; if i = n - 1 then () else clean_at s (n - 1) i)
[@@decreases let n : int = n in if 0 < n then n else 0]

type ready = {s : stage | ready s}
type line = {i : int | 0 <= i}
type region = {r : int | 0 <= r && r < 30_000}

(* {1 The number of a region} *)

let[@inline] (region @ total) (c : {c : int | 1 <= c && c <= 30}) (g : {g : int | 0 <= g && g <= 999}) :
    {r : region | r = number c g && class_in r = c && division_in r = g} =
  let r = 1000 * (c - 1) + g in
  ghost_ (number_def c g; class_in_def r; division_in_def r);
  r

let (region_back @ total) (r : region) :
    {u : unit | 1 <= class_in r && class_in r <= 30 && 0 <= division_in r && division_in r <= 999 && number (class_in r) (division_in r) = r} =
  ghost_ (class_in_def r; division_in_def r; number_def (class_in r) (division_in r))

(* {1 One pass for each count} *)

let[@def] knows (s : stage) (c : column) = Iarray.length c = s.limit && Fill.every (Classes.class_is s.limit) c 0 s.limit

let[@inline] (learnt_at @ total) (s : ready) (c : {c : column | knows s c}) (i : {i : int | 0 <= i && i < Iarray.length s.within}) :
    {r : int | r = learnt s i && r < 30_000} =
  ghost_ (learnt_def s i; ready_def s; knows_def s c; clean_at s (Iarray.length s.within) i; clean_def s i; counted_def s.within s.before s.after i);
  if get s.within i = 1 && get s.before i = 1 && (let v = get s.after i in v = 0 || v = 1) then begin
    let d = get s.near i in
    ghost_ (Classes.class_range s.limit d);
    region (Classes.class_at s.limit c d) (get s.part i)
  end else -1

let[@inline] (place_at @ total) (s : ready) (c : {c : column | knows s c}) (i : {i : int | 0 <= i && i < Iarray.length s.within}) :
    {r : int | r = place s i && r < 30_000} =
  ghost_ (place_def s i; ready_def s; knows_def s c; clean_at s (Iarray.length s.within) i; clean_def s i);
  if get s.within i = 1 && get s.now i = 1 then begin
    let d = get s.near_now i in
    ghost_ (Classes.class_range s.limit d);
    region (Classes.class_at s.limit c d) (get s.part i)
  end else -1

let[@inline] (loss_at @ total) (s : stage) (i : int) : {v : int | v = loss s i} =
  ghost_ (loss_def s i); if Threshold.is_lost s.within s.before s.after i then 1 else 0

(* [v] is the number of counted pixels, of lost ones, and of those that can lose forest, in region
   [r] among the first [n]. *)
let[@def] all_is : stage @ immutable total -> (int -> (int -> int -> bool) @ total) @ total stateless = fun s n r v ->
  v = By_key.sum (learnt s) By_key.one r n
let[@def] lost_is : stage @ immutable total -> (int -> (int -> int -> bool) @ total) @ total stateless = fun s n r v ->
  v = By_key.sum (learnt s) (loss s) r n
let[@def] pixels_is : stage @ immutable total -> (int -> (int -> int -> bool) @ total) @ total stateless = fun s n r v ->
  v = By_key.sum (place s) By_key.one r n

type counts = { all : column; hit : column; here : column }

let[@def] counts_of (s : stage) (c : counts) =
  Iarray.length c.all = 30_000 && Iarray.length c.hit = 30_000 && Iarray.length c.here = 30_000
  && Fill.every ((all_is s) (Iarray.length s.within)) c.all 0 30_000
  && Fill.every ((lost_is s) (Iarray.length s.within)) c.hit 0 30_000
  && Fill.every ((pixels_is s) (Iarray.length s.within)) c.here 0 30_000

let (count @ total) (s : ready) (c : {c : column | knows s c}) (t : {t : column | Iarray.length t = 30_000}) : {k : counts | counts_of s k} =
  let n = Iarray.length s.within in
  let all = Lines.sums (all_is s) (learnt s) By_key.one (fun n k v -> all_is_def s n k v) n (fun i -> learnt_at s c i) (fun i -> ghost_ (By_key.one_def i); 1) t in
  let hit = Lines.sums (lost_is s) (learnt s) (loss s) (fun n k v -> lost_is_def s n k v) n (fun i -> learnt_at s c i) (fun i -> loss_at s i) t in
  let here = Lines.sums (pixels_is s) (place s) By_key.one (fun n k v -> pixels_is_def s n k v) n (fun i -> place_at s c i) (fun i -> ghost_ (By_key.one_def i); 1) t in
  let k = { all; hit; here } in
  ghost_ (counts_of_def s k);
  k

type tally = { s : ready; k : {k : counts | counts_of s k} }

let[@inline] (all_at @ total) (t : tally) (r : region) : {v : int | v = all_of t.s r} =
  let s = t.s in let k = t.k in
  ghost_ (counts_of_def s k; all_of_def s r; By_key.count_def (learnt s) r (Iarray.length s.within);
          Fill.every_at ((all_is s) (Iarray.length s.within)) k.all r 0 30_000);
  let v = Iarray.Refined.get k.all r in
  ghost_ (all_is_def s (Iarray.length s.within) r v); v

let[@inline] (lost_at @ total) (t : tally) (r : region) : {v : int | v = lost_of t.s r} =
  let s = t.s in let k = t.k in
  ghost_ (counts_of_def s k; lost_of_def s r;
          Fill.every_at ((lost_is s) (Iarray.length s.within)) k.hit r 0 30_000);
  let v = Iarray.Refined.get k.hit r in
  ghost_ (lost_is_def s (Iarray.length s.within) r v); v

let[@inline] (pixels_at @ total) (t : tally) (r : region) : {v : int | v = pixels_of t.s r} =
  let s = t.s in let k = t.k in
  ghost_ (counts_of_def s k; pixels_of_def s r; By_key.count_def (place s) r (Iarray.length s.within);
          Fill.every_at ((pixels_is s) (Iarray.length s.within)) k.here r 0 30_000);
  let v = Iarray.Refined.get k.here r in
  ghost_ (pixels_is_def s (Iarray.length s.within) r v); v

(* {1 Bounds}  No count passes the number of pixels, and no rate is below 0 or above 1. *)

let rec (sum_range @ total) (s : stage) (r : int) (n : {n : int | 0 <= n}) :
    {u : unit | 0 <= By_key.sum (learnt s) (loss s) r n && By_key.sum (learnt s) (loss s) r n <= By_key.sum (learnt s) By_key.one r n
      && By_key.sum (learnt s) By_key.one r n <= n} =
  ghost_ (By_key.sum_def (learnt s) (loss s) r n; By_key.sum_def (learnt s) By_key.one r n;
    if n = 0 then () else begin By_key.one_def (n - 1); loss_def s (n - 1); sum_range s r (n - 1) end)
[@@decreases let n : int = n in n]

let (region_range @ total) (s : ready) (r : int) :
    {u : unit | 0 <= lost_of s r && lost_of s r <= all_of s r && all_of s r <= 16_777_216 && 0 <= pixels_of s r && pixels_of s r <= 16_777_216} =
  ghost_ (ready_def s; all_of_def s r; lost_of_def s r; pixels_of_def s r; By_key.count_def (learnt s) r (Iarray.length s.within);
          sum_range s r (Iarray.length s.within); By_key.count_range (place s) r (Iarray.length s.within))

let rec (class_sums @ total) (s : ready) (c : int) (g : {g : int | 0 <= g && g <= 1000}) :
    {u : unit | 0 <= class_lost s c g && class_lost s c g <= class_all s c g && class_all s c g <= 16_777_216 * g} =
  ghost_ (class_all_def s c g; class_lost_def s c g;
    if g = 0 then () else begin region_range s (number c (g - 1)); class_sums s c (g - 1) end)
[@@decreases let g : int = g in g]

(* {1 The sums of a class} *)

type cls = {c : int | 1 <= c && c <= 30}

let rec (add_all @ total) (t : tally) (c : cls) (g : {g : int | 0 <= g && g <= 1000}) (v : {v : int | v = class_all t.s c g}) :
    {v : int | v = class_all t.s c 1000} =
  if g = 1000 then v
  else begin
    let s = t.s in
    ghost_ (class_all_def s c (g + 1));
    add_all t c (g + 1) (v + all_at t (region c g))
  end
[@@decreases let g : int = g in 1000 - g]

let rec (add_lost @ total) (t : tally) (c : cls) (g : {g : int | 0 <= g && g <= 1000}) (v : {v : int | v = class_lost t.s c g}) :
    {v : int | v = class_lost t.s c 1000} =
  if g = 1000 then v
  else begin
    let s = t.s in
    ghost_ (class_lost_def s c (g + 1));
    add_lost t c (g + 1) (v + lost_at t (region c g))
  end
[@@decreases let g : int = g in 1000 - g]

(* Class [j + 1] stands at place [j]. *)
let[@def] class_all_is : stage @ immutable total -> (int -> int -> bool) @ total stateless = fun s j v -> v = class_all s (j + 1) 1000
let[@def] class_lost_is : stage @ immutable total -> (int -> int -> bool) @ total stateless = fun s j v -> v = class_lost s (j + 1) 1000

type sums = { c_all : column; c_lost : column }

let[@def] sums_of (s : stage) (c : sums) =
  Iarray.length c.c_all = 30 && Iarray.length c.c_lost = 30
  && Fill.every (class_all_is s) c.c_all 0 30 && Fill.every (class_lost_is s) c.c_lost 0 30

let (add_up @ total) (t : tally) (z : {z : column | Iarray.length z = 30}) : {c : sums | sums_of t.s c} =
  let s = t.s in
  let c_all = Fill.tabulate (class_all_is s) 30 (fun j ->
    ghost_ (class_all_def s (j + 1) 0); let v = add_all t (j + 1) 0 0 in ghost_ (class_all_is_def s j v); v) z in
  let c_lost = Fill.tabulate (class_lost_is s) 30 (fun j ->
    ghost_ (class_lost_def s (j + 1) 0); let v = add_lost t (j + 1) 0 0 in ghost_ (class_lost_is_def s j v); v) z in
  let c = { c_all; c_lost } in
  ghost_ (sums_of_def s c);
  c

let[@inline] (class_all_at @ total) (s : stage) (k : {k : sums | sums_of s k}) (c : cls) : {v : int | v = class_all s c 1000} =
  ghost_ (sums_of_def s k; Fill.every_at (class_all_is s) k.c_all (c - 1) 0 30);
  let v = Iarray.Refined.get k.c_all (c - 1) in
  ghost_ (class_all_is_def s (c - 1) v); v

let[@inline] (class_lost_at @ total) (s : stage) (k : {k : sums | sums_of s k}) (c : cls) : {v : int | v = class_lost s c 1000} =
  ghost_ (sums_of_def s k; Fill.every_at (class_lost_is s) k.c_lost (c - 1) 0 30);
  let v = Iarray.Refined.get k.c_lost (c - 1) in
  ghost_ (class_lost_is_def s (c - 1) v); v

(* {1 The rate of a region} *)

let[@inline] (known @ total) (s : stage) (k : {k : sums | sums_of s k}) (c : cls) : {b : bool | b = in_table s c} =
  ghost_ (in_table_def s c); 1 <= class_all_at s k c

let rec (up @ total) (s : stage) (k : {k : sums | sums_of s k}) (c : {c : int | 1 <= c && c <= 31}) : {e : int | e = upwards s c} =
  ghost_ (upwards_def s c);
  if c = 31 then 0 else if known s k c then c else up s k (c + 1)
[@@decreases let c : int = c in 31 - c]

let rec (downs @ total) (s : stage) (k : {k : sums | sums_of s k}) (c : {c : int | 0 <= c && c <= 30}) : {e : int | e = downwards s c} =
  ghost_ (downwards_def s c);
  if c = 0 then 0 else if known s k c then c else downs s k (c - 1)
[@@decreases let c : int = c in c]

let rec (upwards_is @ total) (s : stage) (c : {c : int | 1 <= c && c <= 31}) (e : int) :
    {u : unit | (upwards s c = 0 || (c <= upwards s c && upwards s c <= 30 && in_table s (upwards s c)))
      && (if c <= e && e <= 30 && in_table s e then 0 < upwards s c && upwards s c <= e else true)} =
  ghost_ (upwards_def s c; if c = 31 || in_table s c then () else upwards_is s (c + 1) e)
[@@decreases let c : int = c in 31 - c]

let rec (downwards_is @ total) (s : stage) (c : {c : int | 0 <= c && c <= 30}) (e : int) :
    {u : unit | (downwards s c = 0 || (1 <= downwards s c && downwards s c <= c && in_table s (downwards s c)))
      && (if 1 <= e && e <= c && in_table s e then e <= downwards s c else true)} =
  ghost_ (downwards_def s c; if c = 0 || in_table s c then () else downwards_is s (c - 1) e)
[@@decreases let c : int = c in c]

let (instead_at @ total) (s : stage) (k : {k : sums | sums_of s k}) (c : cls) :
    {e : int | e = instead s c && (e = 0 || (1 <= e && e <= 30 && in_table s e))} =
  ghost_ (instead_def s c; upwards_is s (c + 1) 0; downwards_is s (c - 1) 0);
  if s.choice = 0 then 0
  else begin
    let a = up s k (c + 1) in
    let b = downs s k (c - 1) in
    if a = 0 then b else if b = 0 || s.choice = 2 then a else if a - c <= c - b then a else b
  end

(* A rate is a fraction from 0 to 1, and comes from one of the 30 classes. *)
let[@def] is_fraction (o : rate option) =
  match o with None -> true | Some f -> 1 <= f.out_of && 0 <= f.hit && f.hit <= f.out_of && 1 <= f.origin && f.origin <= 30

let (fraction @ total) (s : ready) (r : region) : {u : unit | is_fraction (rate_of s r)} =
  ghost_ (rate_of_def s r; is_fraction_def (rate_of s r); region_range s r; region_back r;
    let c = class_in r in
    upwards_is s (c + 1) 0; downwards_is s (c - 1) 0; instead_def s c; in_table_def s c; in_table_def s (instead s c);
    class_sums s c 1000; class_sums s (instead s c) 1000)

let (rate_at @ total) (t : tally) (k : {k : sums | sums_of t.s k}) (r : region) : {o : rate option | o === rate_of t.s r && is_fraction o} =
  let s = t.s in
  let a = all_at t r in
  ghost_ (rate_of_def s r; region_range s r; region_back r);
  let own = Int.Refined.div r 1000 + 1 in
  ghost_ (class_in_def r);
  if 1 <= a then begin
    let o = Some { origin = own; hit = lost_at t r; out_of = a } in
    ghost_ (is_fraction_def o); o
  end else begin
    let c = if known s k own then own else instead_at s k own in
    if c = 0 then begin ghost_ (is_fraction_def None); None end
    else begin
      let o = Some { origin = c; hit = class_lost_at s k c; out_of = class_all_at s k c } in
      ghost_ (is_fraction_def o; class_sums s c 1000; in_table_def s c);
      o
    end
  end
