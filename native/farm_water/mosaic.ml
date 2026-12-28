(* The code of section 2: it reads the numbers of the file from its bytes, in numbers of the machine, and gives 9 bytes for one value after the
   other. *)
open Text_spec
open Mosaic_spec
module View = Vox_string_view

(* {1 Reading} *)

let[@inline] (byte @ total) (s : string) (i : {i : int | 0 <= i && i < Iarray.length (View.contents s)}) : {c : int | c = octet (View.contents s) i && 0 <= c && c <= 255} =
  ghost_ (at_def (View.contents s) i; octet_def (View.contents s) i); let c = Maps_spec.code_of (View.get s i) in if 0 <= c && c <= 255 then c else 0
let[@inline] (four_of @ total) (s : string) (i : {i : int | 0 <= i && i <= Iarray.length (View.contents s) - 4}) : {v : int | v = four (View.contents s) i && 0 <= v && v <= 4_294_967_295} =
  ghost_ (four_def (View.contents s) i); byte s i + 256 * byte s (i + 1) + 65_536 * byte s (i + 2) + 16_777_216 * byte s (i + 3)

(* A number of the file that can be a value of a map, and [strange] when it is another. *)
let[@def] strange (u : unit) : int = 2_000_000_000_000
let[@def] stands_for (v : int) (exact : Bigint.t) : bool = if is_allowed exact then Bigint.equal (Bigint.of_int v) exact else v = strange ()
let[@inline] (value_at @ total) (s : string) (n : {n : int | 0 <= n && n <= 2_000_000_000_000 && 8 * n <= Iarray.length (View.contents s) - 8}) : {v : int | stands_for v (word (View.contents s) n)} =
  let b = ghost_ (View.contents s) in
  let low = four_of s (8 * n) in let high = four_of s (8 * n + 4) in
  let high = if high < 2_147_483_648 then high else high - 4_294_967_296 in
  ghost_ (word_def b n; upper_def b (8 * n + 4); strange_def ();
    let w = word b n in is_allowed_def w; is_missing_def w; between_def (-1_000_000_000_000) w 1_000_000_000_000);
  if -500_000_000 <= high && high <= 500_000_000 then begin
    let v = 4_294_967_296 * high + low in
    let v = if (-1_000_000_000_000 <= v && v <= 1_000_000_000_000) || v = -1_000_000_000_000_000_000 then v else 2_000_000_000_000 in
    ghost_ (stands_for_def v (word b n)); v end
  else begin ghost_ (stands_for_def 2_000_000_000_000 (word b n)); 2_000_000_000_000 end

(* {1 Refusals} *)

let (word_of @ total) (s : string) (n : {n : int | 0 <= n && n <= 1_000 && 8 * n <= Iarray.length (View.contents s) - 8}) : {v : Bigint.t | v = word (View.contents s) n} =
  ghost_ (word_def (View.contents s) n; upper_def (View.contents s) (8 * n + 4));
  let low = four_of s (8 * n) in let high = four_of s (8 * n + 4) in let high = if high < 2_147_483_648 then high else high - 4_294_967_296 in
  Bigint.add (Bigint.of_int low) (Bigint.mul 4_294_967_296Z (Bigint.of_int high))
let[@inline] (is_between @ total) (low : int) (v : Bigint.t) (high : int) : {r : bool | r = between low v high} = ghost_ (between_def low v high); Bigint.( <= ) (Bigint.of_int low) v && Bigint.( <= ) v (Bigint.of_int high)

(* What the first five numbers say of a file that is not refused for them. *)
type sizes = { maps_ : int; bands_ : int; pixels_ : int; size_ : int }
let[@def] fits_in (b : characters) (z : sizes) : bool =
  z.maps_ = maps b && z.bands_ = bands b && z.pixels_ = pixels b && z.size_ = size b && 1 <= z.maps_ && z.maps_ <= 100 && 1 <= z.bands_ && z.bands_ <= 100 && 1 <= z.pixels_ && z.pixels_ <= 100_000_000
  && 1 <= z.size_ && z.size_ <= 10_000_000_000 && Bigint.equal (Bigint.of_int z.size_) (Bigint.mul (Bigint.of_int z.bands_) (Bigint.of_int z.pixels_))
let (sizes_of @ total) (s : string) (k : {v : Bigint.t | v = word (View.contents s) 2 && between 1 v 100}) (n : {v : Bigint.t | v = word (View.contents s) 3 && between 1 v 100})
    (p : {v : Bigint.t | v = word (View.contents s) 4 && between 1 v 100_000_000}) : {z : sizes | fits_in (View.contents s) z} =
  let area = Bigint.mul n p in
  let z = { maps_ = whole k; bands_ = whole n; pixels_ = whole p; size_ = whole area } in
  ghost_ (let b = View.contents s in between_def 1 k 100; between_def 1 n 100; between_def 1 p 100_000_000; whole_def k; whole_def n; whole_def p; whole_def area; maps_def b; bands_def b; pixels_def b; size_def b; fits_in_def b z;
    let _ : {u : unit | Bigint.( <= ) p (Bigint.mul n p) && Bigint.( <= ) (Bigint.mul n p) (Bigint.mul 100Z p)} =
      (let _ : {u : unit | Bigint.( <= ) 0Z (Bigint.mul (Bigint.sub n 1Z) p) && Bigint.( <= ) 0Z (Bigint.mul (Bigint.sub 100Z n) p)} = () in ()) in ());
  z

let rec (start_is @ total) (b : characters) (z : {z : sizes | fits_in b z}) (k : {k : int | 0 <= k && k <= 100}) : {u : unit | 5 + 2 * maps b + k <= start b k && start b k <= 205 + 10_000_000_000 * k} =
  fits_in_def b z; start_def b k; if k = 0 then () else start_is b z (k - 1)
[@@decreases let k : int = k in k]
let rec (start_of @ total) (s : string) (z : {z : sizes | fits_in (View.contents s) z}) (k : {k : int | 0 <= k && k <= z.maps_}) (here : {h : int | h = start (View.contents s) k}) : {e : int | e = start (View.contents s) z.maps_} =
  ghost_ (fits_in_def (View.contents s) z; start_def (View.contents s) (k + 1); start_is (View.contents s) z k);
  if k = z.maps_ then here else start_of s z (k + 1) (here + z.size_)
[@@decreases let k : int = k in z.maps_ - k]

let rec (fit_of @ total) (s : string) (z : {z : sizes | fits_in (View.contents s) z && 40 + 16 * z.maps_ <= Iarray.length (View.contents s)}) (k : {k : int | 0 <= k && k <= z.maps_}) : {r : bool | r = maps_fit (View.contents s) k} =
  ghost_ (fits_in_def (View.contents s) z; maps_fit_def (View.contents s) k);
  if k = z.maps_ then true else Bigint.equal (word_of s (5 + 2 * k)) (word_of s 3) && Bigint.equal (word_of s (6 + 2 * k)) (word_of s 4) && fit_of s z (k + 1)
[@@decreases let k : int = k in z.maps_ - k]

(* [all] is the answer for all numbers when it is the one for those from [n] on. *)
let rec (allowed_of @ total) (s : string) (stop : {e : int | 0 <= e && e <= 2_000_000_000_000 && 8 * e <= Iarray.length (View.contents s)}) (all : bool @ ghost) (n : {n : int | 0 <= n && n <= stop && all = all_allowed (View.contents s) n stop}) : {r : bool | r = all} =
  ghost_ (all_allowed_def (View.contents s) n stop);
  if n < stop then begin
    let v = value_at s n in
    ghost_ (let w = word (View.contents s) n in stands_for_def v w; strange_def (); is_allowed_def w; is_missing_def w; between_def (-1_000_000_000_000) w 1_000_000_000_000);
    if v = 2_000_000_000_000 then false else allowed_of s stop (ghost_ all) (n + 1) end
  else true
[@@decreases let n : int = n in let stop : int = stop in if n < stop then stop - n else 0]

(* The reason, and the sizes when there is none. *)
type judged = Bad of int | Good of sizes
let (judge @ total) (s : string) : {r : judged | match r with Bad why -> why <> 0 && refusal (View.contents s) = why | Good z -> refusal (View.contents s) = 0 && fits_in (View.contents s) z} =
  ghost_ (refusal_def (View.contents s));
  if View.length s < 40 then Bad 1
  else if not (is_between 0 (word_of s 0) 1 && is_between 0 (word_of s 1) 1) then Bad 1
  else begin
    let k = word_of s 2 in let n = word_of s 3 in let p = word_of s 4 in
    if not (is_between 1 k 100 && is_between 1 n 100 && is_between 1 p 100_000_000) then Bad 21
    else begin
      let z = sizes_of s k n p in
      ghost_ (fits_in_def (View.contents s) z; start_def (View.contents s) 0; start_is (View.contents s) z z.maps_; start_is (View.contents s) z 0);
      let first = 5 + 2 * z.maps_ in
      let stop = start_of s z 0 first in
      if View.length s <> 8 * stop || not (fit_of s z 0) then Bad 22
      else if not (allowed_of s stop (ghost_ (all_allowed (View.contents s) first stop)) first) then Bad 23
      else Good z
    end
  end

(* {1 One value after the other} *)

(* What is asked of a file that is not refused. *)
type job = { z : sizes; first : int; zero : bool; by_pixel : bool }
let[@def] is_job (b : characters) (j : job) : bool =
  refusal b = 0 && fits_in b j.z && j.first = start b 0 && j.zero = not (Bigint.equal (word b 0) 0Z) && j.by_pixel = not (Bigint.equal (word b 1) 0Z)
let (job_of @ total) (s : string) (z : {z : sizes | refusal (View.contents s) = 0 && fits_in (View.contents s) z}) : {j : job | is_job (View.contents s) j} =
  ghost_ (refusal_def (View.contents s); start_def (View.contents s) 0; fits_in_def (View.contents s) z);
  let j = { z; first = 5 + 2 * z.maps_; zero = not (Bigint.equal (word_of s 0) 0Z); by_pixel = not (Bigint.equal (word_of s 1) 0Z) } in ghost_ (is_job_def (View.contents s) j); j

let rec (allowed_at @ total) (b : characters) (n : {n : int | 0 <= n}) (stop : {e : int | all_allowed b n e}) (i : {i : int | n <= i && i < stop}) : {u : unit | is_allowed (word b i)} =
  all_allowed_def b n stop; if i = n then () else allowed_at b (n + 1) stop i
[@@decreases let n : int = n in let i : int = i in i - n]
let rec (start_grows @ total) (b : characters) (z : {z : sizes | fits_in b z}) (k : {k : int | 0 <= k}) (m : {m : int | k <= m && m <= 100}) : {u : unit | start b k <= start b m && (k = m || start b k + size b <= start b m)} =
  fits_in_def b z; start_is b z m; start_def b m; if k = m then () else begin start_is b z (m - 1); start_grows b z k (m - 1) end
[@@decreases let k : int = k in let m : int = m in m - k]

(* Value [i] of map [k], whose first value is number [from] of the file. *)
let[@inline] (value_of @ total) (s : string) (j : {j : job | is_job (View.contents s) j}) (k : {k : int | 0 <= k && k < maps (View.contents s)} @ ghost) (from : {f : int | f = start (View.contents s) k}) (i : {i : int | 0 <= i && i < size (View.contents s)}) :
    {v : int | Bigint.equal (Bigint.of_int v) (value (View.contents s) k i)} =
  ghost_ (let b = View.contents s in is_job_def b j; fits_in_def b j.z; refusal_def b; start_grows b j.z 0 k; start_grows b j.z k (maps b); start_is b j.z (maps b); start_is b j.z k; start_is b j.z 0;
    allowed_at b (start b 0) (start b (maps b)) (from + i); value_def b k i);
  let v = value_at s (from + i) in ghost_ (stands_for_def v (word (View.contents s) (from + i))); v
let[@inline] (there @ total) (s : string) (j : {j : job | is_job (View.contents s) j}) (v : int) : {r : bool | r = is_there (View.contents s) (Bigint.of_int v)} =
  ghost_ (is_job_def (View.contents s) j; is_there_def (View.contents s) (Bigint.of_int v); is_missing_def (Bigint.of_int v)); if j.zero then 0 <= v else -9_999_000_000 < v

(* The value of a pixel, and the place of its map. *)
type taken = { v : int; place : int }
let[@def] is_taken (b : characters) (k : int) (i : int) (r : taken) : bool = r.place = k && Bigint.equal (Bigint.of_int r.v) (if 0 < k then value b (k - 1) i else -1_000_000_000_000_000_000Z)

let rec (first_of @ total) (s : string) (j : {j : job | is_job (View.contents s) j}) (i : {i : int | 0 <= i && i < size (View.contents s)}) (k : {k : int | 0 <= k && k <= maps (View.contents s)}) (from : {f : int | f = start (View.contents s) k}) :
    {r : taken | is_taken (View.contents s) (first_there (View.contents s) k i) i r} =
  ghost_ (is_job_def (View.contents s) j; fits_in_def (View.contents s) j.z; first_there_def (View.contents s) k i);
  if k < j.z.maps_ then begin
    let v = value_of s j (ghost_ k) from i in
    if there s j v then begin let r = { v; place = k + 1 } in ghost_ (is_taken_def (View.contents s) (k + 1) i r); r end
    else begin ghost_ (start_def (View.contents s) (k + 1); start_is (View.contents s) j.z k); first_of s j i (k + 1) (from + j.z.size_) end
  end else begin let r = { v = -1_000_000_000_000_000_000; place = 0 } in ghost_ (is_taken_def (View.contents s) 0 i r); r end
[@@decreases let k : int = k in 100 - k]

let rec (some_of @ total) (s : string) (j : {j : job | is_job (View.contents s) j}) (k : {k : int | 0 <= k && k < maps (View.contents s)}) (from : {f : int | f = start (View.contents s) k}) (i : {i : int | 0 <= i && i <= 10_100_000_000}) : {r : bool | r = some_band (View.contents s) k i} =
  ghost_ (is_job_def (View.contents s) j; fits_in_def (View.contents s) j.z; some_band_def (View.contents s) k i);
  if i < j.z.size_ then (if there s j (value_of s j (ghost_ k) from i) then true else some_of s j k from (i + j.z.pixels_)) else false
[@@decreases let i : int = i in 10_100_000_000 - i]
type found = { which : int; its_start : int }
let[@def] is_found (b : characters) (k : int) (f : found) : bool = f.which = k && (k <= 0 || (k <= maps b && f.its_start = start b (k - 1)))
let rec (with_of @ total) (s : string) (j : {j : job | is_job (View.contents s) j}) (p : {p : int | 0 <= p && p <= 100_000_000}) (k : {k : int | 0 <= k && k <= maps (View.contents s)}) (from : {f : int | f = start (View.contents s) k}) :
    {f : found | is_found (View.contents s) (first_with (View.contents s) k p) f} =
  ghost_ (is_job_def (View.contents s) j; fits_in_def (View.contents s) j.z; first_with_def (View.contents s) k p);
  if k < j.z.maps_ then begin
    if some_of s j k from p then begin let f = { which = k + 1; its_start = from } in ghost_ (is_found_def (View.contents s) (k + 1) f); f end
    else begin ghost_ (start_def (View.contents s) (k + 1); start_is (View.contents s) j.z k); with_of s j p (k + 1) (from + j.z.size_) end
  end else begin let f = { which = 0; its_start = 0 } in ghost_ (is_found_def (View.contents s) 0 f); f end
[@@decreases let k : int = k in 100 - k]

let (take @ total) (s : string) (j : {j : job | is_job (View.contents s) j}) (p : {p : int | 0 <= p && p <= 100_000_000}) (i : {i : int | 0 <= i && i < size (View.contents s)}) : {r : taken | is_taken (View.contents s) (taken_from (View.contents s) p i) i r} =
  ghost_ (is_job_def (View.contents s) j; taken_from_def (View.contents s) p i);
  let nothing = { v = -1_000_000_000_000_000_000; place = 0 } in
  ghost_ (is_taken_def (View.contents s) 0 i nothing; fits_in_def (View.contents s) j.z);
  if not j.by_pixel then first_of s j i 0 j.first
  else begin
    let f = with_of s j p 0 j.first in
    ghost_ (is_found_def (View.contents s) (first_with (View.contents s) 0 p) f);
    if f.which <= 0 then nothing
    else begin
      let v = value_of s j (ghost_ (f.which - 1)) f.its_start i in
      if there s j v then begin let r = { v; place = f.which } in ghost_ (is_taken_def (View.contents s) f.which i r); r end else nothing end
  end

let rec (lowest_of @ total) (n : {n : int | 0 <= n}) (v : int) (k : int) : {t : text | t === lowest n (Bigint.of_int v) k} =
  ghost_ (lowest_def n (Bigint.of_int v) k; low_byte_def (Bigint.of_int v));
  if n = 0 then [ k ] else begin
    let q = Int.Refined.div v 256 in let r = Int.Refined.rem v 256 in
    if r < 0 then (let more = lowest_of (n - 1) (q - 1) k in (r + 256) :: more) else (let more = lowest_of (n - 1) q k in r :: more) end
[@@decreases let n : int = n in n]

(* A place is used up by asking for its record, and the record comes with the next place. *)
type spot = { p : int; i : int }
type step = Done | Nine of text @@ aliased * spot
let[@def transparent] is_spot (b : characters) (p : int) (i : int) : bool = 0 <= p && p <= 100_000_000 && 0 <= i && i <= size b
let (origin @ total) (s : string) (j : {j : job | is_job (View.contents s) j}) : {q : spot | is_spot (View.contents s) q.p q.i && q.p = 0 && q.i = 0} @ unique =
  ghost_ (is_job_def (View.contents s) j; fits_in_def (View.contents s) j.z); { p = 0; i = 0 }
let (next @ total) (s : string) (j : {j : job | is_job (View.contents s) j}) (q : {q : spot | is_spot (View.contents s) q.p q.i} @ unique) :
    {r : step | match r with
      | Done -> records (View.contents s) q.p q.i === []
      | Nine (t, later) -> records (View.contents s) q.p q.i === t :: records (View.contents s) later.p later.i && is_spot (View.contents s) later.p later.i && q.i < later.i} @ unique =
  let p = q.p in let i = q.i in
  ghost_ (is_job_def (View.contents s) j; fits_in_def (View.contents s) j.z; records_def (View.contents s) p i; record_def (View.contents s) p i);
  if i < j.z.size_ then begin
    let r = take s j p i in
    ghost_ (is_taken_def (View.contents s) (taken_from (View.contents s) p i) i r);
    let t = lowest_of 8 r.v r.place in
    Nine (t, { p = (if p + 1 < j.z.pixels_ then p + 1 else 0); i = i + 1 }) end
  else Done
