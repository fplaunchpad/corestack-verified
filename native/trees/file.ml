(* The code that reads an input file and says whether it is refused. The file is a string, and nothing of it is copied. *)
open File_spec
module View = Vox_string_view

let[@inline] (byte_of @ total) (s : string) (i : int) : {v : int | v = Map_spec.byte (View.contents s) i} =
  ghost_ (Map_spec.byte_def (View.contents s) i; Vox_iarray.at_outside (View.contents s) i);
  if 0 <= i && i < View.length s then Map_spec.code (View.get s i) else -1

let[@inline] (small_of @ total) (s : string) (i : int) : {v : int | v = small (View.contents s) i} =
  ghost_ (small_def (View.contents s) i);
  let v = byte_of s i + 256 * byte_of s (i + 1) + 65_536 * byte_of s (i + 2) + 16_777_216 * byte_of s (i + 3) in
  if v < 2_147_483_648 then v else v - 4_294_967_296

let (large_of @ total) (s : string) (i : int) : {v : int | v = large (View.contents s) i} =
  ghost_ (large_def (View.contents s) i);
  if byte_of s (i + 7) <> 0 then -1
  else byte_of s i + 256 * byte_of s (i + 1) + 65_536 * byte_of s (i + 2) + 16_777_216 * byte_of s (i + 3)
    + 4_294_967_296 * byte_of s (i + 4) + 1_099_511_627_776 * byte_of s (i + 5) + 281_474_976_710_656 * byte_of s (i + 6)

(* {1 The first eight numbers} *)

(* [n] is the number of pixels, and [first] the byte where the maps begin. *)
type job = { e : int; h : int; d : int; x : int; y : int; z : int; least : int; far : int; n : int; first : int }
let[@def] is_job (b : bytes) (j : job) =
  j.e = entry b && j.h = rows b && j.d = cols b && j.x = arg b 1 && j.y = arg b 2 && j.z = arg b 3 && j.least = arg b 4 && j.far = arg b 5
  && j.n = pixels b && j.first = (if on_ground (entry b) then 64 + 24 * rows b else 64)

let (job_of @ total) (s : string) : {j : job | is_job (View.contents s) j} =
  let e = large_of s 0 in let h = large_of s 8 in let d = large_of s 16 in
  let n = Window_spec.whole (Bigint.( * ) (Bigint.of_int h) (Bigint.of_int d)) in
  let j = { e; h; d; x = large_of s 24; y = large_of s 32; z = large_of s 40; least = large_of s 48; far = large_of s 56; n;
            first = if on_ground e then 64 + 24 * h else 64 } in
  ghost_ (let b = View.contents s in entry_def b; rows_def b; cols_def b; arg_def b 1; arg_def b 2; arg_def b 3; arg_def b 4; arg_def b 5; pixels_def b; Size.places_def b; is_job_def b j);
  j

(* The number of a pixel. *)
let[@inline] (cell_of @ total) (s : string) (j : {j : job | is_job (View.contents s) j}) (m : int) (p : int) : {v : int | v = cell (View.contents s) m p} =
  ghost_ (cell_def (View.contents s) m p; is_job_def (View.contents s) j);
  small_of s (j.first + 4 * ((if m = 0 then 0 else if m = 1 then j.n else 2 * j.n) + p))

let[@inline] (width_of @ total) (s : string) (r : int) : {v : int | v = width (View.contents s) r} = ghost_ (width_def (View.contents s) r); large_of s (64 + 24 * r)
let[@inline] (height_of @ total) (s : string) (r : int) : {v : int | v = height (View.contents s) r} = ghost_ (height_def (View.contents s) r); large_of s (72 + 24 * r)
let[@inline] (area_of @ total) (s : string) (r : int) : {v : int | v = area (View.contents s) r} = ghost_ (area_def (View.contents s) r); large_of s (80 + 24 * r)

(* {1 Refusals} *)

let (arguments_ok @ total) (b : bytes @ ghost) (j : {j : job | is_job b j}) : {t : bool | t = arguments_right b} =
  ghost_ (arguments_right_def b; is_job_def b j);
  let e = j.e in let x = j.x in let y = j.y in let z = j.z in let least = j.least in let far = j.far in
  if e = 207 || e = 217 then
    (x = 4 || x = 8) && yes_no y && yes_no z && 1 <= least && least <= 10_000_000_000_000_000 && (if e = 207 then 1 <= far && far <= 1_000_000 else far = 0)
  else if e = 209 then x = 0 && yes_no y && yes_no z && least = 0 && 1 <= far && far <= 1_000_000
  else least = 0 && far = 0
    && (if e = 206 then yes_no x && (y = 0 || (y = 1 && x = 1)) && z = 0
        else if e = 216 then yes_no x && (y = 0 || (y = 1 && x = 0)) && z = 0
        else if e = 210 then yes_no x && y = 0 && z = 0
        else if e = 212 || e = 213 then yes_no x && yes_no y && yes_no z
        else x = 0 && y = 0 && z = 0)

(* From the last to the first: [all] is the answer for all when it is the one for the first [n]. *)
let rec (rows_ok @ total) (s : string) (all : bool @ ghost) (n : {n : int | all = rows_right (View.contents s) n}) : {t : bool | t = all} =
  ghost_ (rows_right_def (View.contents s) n);
  if 0 < n then begin
    let w = width_of s (n - 1) in let h = height_of s (n - 1) in let a = area_of s (n - 1) in
    if 1_000 <= w && w <= 1_000_000 && 1_000 <= h && h <= 1_000_000 && 1 <= a && a <= 100_000_000_000 then rows_ok s (ghost_ all) (n - 1) else false end
  else true
[@@decreases let n : int = n in if 0 < n then n else 0]
let rec (map_ok @ total) (s : string) (j : {j : job | is_job (View.contents s) j}) (m : int) (all : bool @ ghost) (n : {n : int | all = map_right (View.contents s) m n}) : {t : bool | t = all} =
  ghost_ (map_right_def (View.contents s) m n; is_job_def (View.contents s) j);
  if 0 < n then (if allowed j.e j.x j.y m (cell_of s j m (n - 1)) then map_ok s j m (ghost_ all) (n - 1) else false) else true
[@@decreases let n : int = n in if 0 < n then n else 0]
let rec (maps_ok @ total) (s : string) (j : {j : job | is_job (View.contents s) j}) (m : int) : {t : bool | t = maps_right (View.contents s) m} =
  ghost_ (maps_right_def (View.contents s) m; is_job_def (View.contents s) j);
  if 0 < m then map_ok s j (m - 1) (ghost_ (map_right (View.contents s) (m - 1) (pixels (View.contents s)))) j.n && maps_ok s j (m - 1) else true
[@@decreases let m : int = m in if 0 < m then m else 0]

let (refusal @ total) (s : string) (j : {j : job | is_job (View.contents s) j}) : {r : reason option | r === refused (View.contents s)} =
  ghost_ (let b = View.contents s in refused_def b; is_job_def b j; Size.grid_right_def b; Size.has_length_def b; Size.wanted_def b; Size.rows_bytes_def b; Size.places_def b);
  let length = View.length s in
  let places = Bigint.( * ) (Bigint.of_int j.h) (Bigint.of_int j.d) in
  if length < 64 then Some Length
  else if maps j.e = 0 then Some Entry
  else if not (1 <= j.h && 1 <= j.d && Bigint.( <= ) places 1_000_000_000Z) then Some Grid
  else if not (arguments_ok (ghost_ (View.contents s)) j) then Some Argument
  else if not (Bigint.( = ) (Bigint.of_int length)
    (Bigint.( + ) (Bigint.( + ) 64Z (if on_ground j.e then Bigint.( * ) 24Z (Bigint.of_int j.h) else 0Z)) (Bigint.( * ) (Bigint.( * ) 4Z (Bigint.of_int (maps j.e))) places))) then Some Length
  else if on_ground j.e && not (rows_ok s (ghost_ (rows_right (View.contents s) (rows (View.contents s)))) j.h) then Some Row
  else if not (maps_ok s j (maps j.e)) then Some Value
  else None
