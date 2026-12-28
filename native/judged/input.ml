(* The code that reads an input file and says whether it is refused. The file is a string, and nothing of it is copied. *)
open Place
open Input_spec
module View = Vox_string_view

let[@inline] (byte_of @ total) (s : string) (i : int) : {v : int | v = Map_spec.byte (View.contents s) i} =
  ghost_ (Map_spec.byte_def (View.contents s) i; Vox_iarray.at_outside (View.contents s) i);
  if 0 <= i && i < View.length s then Map_spec.code (View.get s i) else -1

let[@inline] (four_bytes_of @ total) (s : string) (i : int) : {v : int | v = four_bytes (View.contents s) i} =
  ghost_ (four_bytes_def (View.contents s) i);
  byte_of s i + 256 * byte_of s (i + 1) + 65_536 * byte_of s (i + 2) + 16_777_216 * byte_of s (i + 3)
let[@inline] (small_of @ total) (s : string) (i : int) : {v : int | v = small (View.contents s) i} =
  ghost_ (small_def (View.contents s) i); let v = four_bytes_of s i in if v < 2_147_483_648 then v else v - 4_294_967_296

let (head_of @ total) (s : string) (k : int) : {v : Bigint.t | v = head (View.contents s) k} =
  ghost_ (head_def (View.contents s) k; long_def (View.contents s) (8 * k));
  let v = Bigint.add (Bigint.of_int (four_bytes_of s (8 * k))) (Bigint.mul 4_294_967_296Z (Bigint.of_int (four_bytes_of s (8 * k + 4)))) in
  if Bigint.( < ) v 9_223_372_036_854_775_808Z then v else Bigint.sub v 18_446_744_073_709_551_616Z

(* {1 The first numbers} *)

type job = { h : int; w : int; n : int; period : int; hectares : int; uncut : int }
let[@def] is_job (b : bytes) (j : job) = j.h = rows b && j.w = cols b && j.n = pixels b && j.period = period b && j.hectares = hectares b && j.uncut = uncut b
let (job_of @ total) (s : string) : {j : job | is_job (View.contents s) j} =
  let h = head_of s 0 in let w = head_of s 1 in
  let j = { h = whole h; w = whole w; n = whole (Bigint.mul h w); period = whole (head_of s 2); hectares = whole (head_of s 3); uncut = whole (head_of s 4) } in
  ghost_ (let b = View.contents s in rows_def b; cols_def b; pixels_def b; places_def b; period_def b; hectares_def b; uncut_def b; is_job_def b j); j

(* The number of a pixel. *)
let[@inline] (value_of @ total) (s : string) (j : {j : job | is_job (View.contents s) j}) (m : int) (p : int) : {v : int | v = value (View.contents s) m p} =
  ghost_ (value_def (View.contents s) m p; is_job_def (View.contents s) j; before_def j.n m);
  small_of s (136 + 4 * ((if m = 0 then 0 else if m = 1 then j.n else if m = 2 then 2 * j.n else if m = 3 then 3 * j.n else if m = 4 then 4 * j.n else 5 * j.n) + p))

(* {1 Refusals} *)

let rec (wrong_size_of @ total) (s : string) (m : int) : {k : int | k = wrong_size (View.contents s) m} =
  ghost_ (wrong_size_def (View.contents s) m; same_size_def (View.contents s) m);
  if 0 <= m && m < 6 then
    (if Bigint.equal (head_of s (5 + 2 * m)) (head_of s 0) && Bigint.equal (head_of s (6 + 2 * m)) (head_of s 1) then wrong_size_of s (m + 1) else m) else 6
[@@decreases let m : int = m in if 0 <= m && m < 6 then 6 - m else 0]

(* From the last pixel to the first: [all] is the answer for all when it is the one for the first [n]. *)
let rec (map_right_of @ total) (s : string) (j : {j : job | is_job (View.contents s) j}) (m : int) (all : bool @ ghost) (n : {n : int | all = map_right (View.contents s) m n}) : {t : bool | t = all} =
  ghost_ (map_right_def (View.contents s) m n; if 0 < n then allowed_def m (value (View.contents s) m (n - 1)) else ());
  if 0 < n then begin
    let v = value_of s j m (n - 1) in
    if (if m = 0 then v = 0 || v = 1 else if m = 5 then -2 <= v && v <= 625_000_000 else -1 <= v && v <= 1) then map_right_of s j m (ghost_ all) (n - 1) else false end
  else true
[@@decreases let n : int = n in if 0 < n then n else 0]
let rec (wrong_value_of @ total) (s : string) (j : {j : job | is_job (View.contents s) j}) (m : int) : {k : int | k = wrong_value (View.contents s) m} =
  ghost_ (wrong_value_def (View.contents s) m; is_job_def (View.contents s) j);
  if 0 <= m && m < 6 then (if map_right_of s j m (ghost_ (map_right (View.contents s) m (pixels (View.contents s)))) j.n then wrong_value_of s j (m + 1) else m) else 6
[@@decreases let m : int = m in if 0 <= m && m < 6 then 6 - m else 0]

let (refused_of @ total) (s : string) (j : {j : job | is_job (View.contents s) j}) : {r : reason option | r === refused (View.contents s)} =
  ghost_ (let b = View.contents s in refused_def b; places_def b; from_to_def 1Z (head b 2) 2Z; from_to_def 1Z (head b 3) 1_000_000Z; from_to_def 0Z (head b 4) 1Z);
  let length = View.length s in let h = head_of s 0 in let w = head_of s 1 in let places = Bigint.mul h w in
  let period = head_of s 2 in let hectares = head_of s 3 in let uncut = head_of s 4 in
  if length < 136 then Some Length
  else if Bigint.( < ) h 1Z then Some Rows
  else if Bigint.( < ) w 1Z then Some Columns
  else if Bigint.( < ) 16_777_216Z places then Some Pixels
  else if Bigint.( < ) period 1Z || Bigint.( < ) 2Z period then Some Period
  else if Bigint.( < ) hectares 1Z || Bigint.( < ) 1_000_000Z hectares then Some Hectares
  else if Bigint.( < ) uncut 0Z || Bigint.( < ) 1Z uncut then Some Whole
  else begin
    let size = wrong_size_of s 0 in
    if size < 6 then Some (Size size)
    else if not (Bigint.equal (Bigint.of_int length) (Bigint.add 136Z (Bigint.mul 24Z places))) then Some Length
    else let value = wrong_value_of s j 0 in if value < 6 then Some (Value value) else None end

(* {1 What an accepted file has} *)

let rec (size_up @ total) (b : bytes) (m : {m : int | 0 <= m}) : {u : unit | let k = wrong_size b m in k <= 6 && (6 < m || m <= k)} = wrong_size_def b m; if m < 6 then size_up b (m + 1) else ()
[@@decreases let m : int = m in if m < 6 then 6 - m else 0]
let rec (value_up @ total) (b : bytes) (m : {m : int | 0 <= m}) : {u : unit | let k = wrong_value b m in k <= 6 && (6 < m || m <= k)} = wrong_value_def b m; if m < 6 then value_up b (m + 1) else ()
[@@decreases let m : int = m in if m < 6 then 6 - m else 0]

type accepted = {b : bytes | refused b === None}
let (accepted_is @ total) (b : accepted) :
    {u : unit | 136 <= Iarray.length b && 0 < rows b && rows b <= 16_777_216 && 0 < cols b && cols b <= 16_777_216 && 0 < pixels b && pixels b <= 16_777_216
      && Bigint.equal (Bigint.of_int (pixels b)) (Bigint.mul (Bigint.of_int (rows b)) (Bigint.of_int (cols b))) && Bigint.of_int (rows b) = head b 0 && Bigint.of_int (cols b) = head b 1
      && (period b = 1 || period b = 2) && 1 <= hectares b && hectares b <= 1_000_000 && (uncut b = 0 || uncut b = 1) && Iarray.length b = 136 + 24 * pixels b
      && Bigint.of_int (period b) = head b 2 && Bigint.of_int (hectares b) = head b 3 && Bigint.of_int (uncut b) = head b 4 && wrong_size b 0 = 6 && wrong_value b 0 = 6} =
  refused_def b; places_def b; let h = head b 0 in let w = head b 1 in
  if Bigint.( <= ) 1Z h && Bigint.( <= ) 1Z w then begin Exact.inside (Bigint.sub h 1Z) h w; Exact.inside (Bigint.sub w 1Z) w h; Exact.inside 0Z h w end else ();
  from_to_def 1Z (head b 2) 2Z; from_to_def 1Z (head b 3) 1_000_000Z; from_to_def 0Z (head b 4) 1Z;
  rows_def b; cols_def b; pixels_def b; period_def b; hectares_def b; uncut_def b;
  whole_def h; whole_def w; whole_def (places b); whole_def (head b 2); whole_def (head b 3); whole_def (head b 4);
  size_up b 0; value_up b 0

(* What is known of the numbers of each map. *)
let rec (map_allows @ total) (b : bytes) (m : int) (n : {n : int | map_right b m n}) (p : {p : int | 0 <= p && p < n}) : {u : unit | allowed m (value b m p)} =
  map_right_def b m n; if p = n - 1 then () else map_allows b m (n - 1) p
[@@decreases let n : int = n in if 0 < n then n else 0]
(* The maps before the one that is said have no fault. *)
let rec (maps_before @ total) (b : bytes) (k : int) (m : {m : int | 0 <= k && k <= m && m < wrong_value b k && m < 6}) : {u : unit | map_right b m (pixels b)} =
  wrong_value_def b k; if k = m then () else maps_before b (k + 1) m
[@@decreases let k : int = k in if 0 <= k && k < 6 then 6 - k else 0]
let (allowed_is @ total) (b : accepted) (m : {m : int | 0 <= m && m < 6}) (p : {p : int | 0 <= p && p < pixels b}) :
    {u : unit | let v = value b m p in allowed m v && (if m = 0 then v = 0 || v = 1 else if m = 5 then -2 <= v && v <= 625_000_000 else -1 <= v && v <= 1)} =
  accepted_is b; maps_before b 0 m; map_allows b m (pixels b) p; allowed_def m (value b m p)
