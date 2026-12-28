(* The code for the figures of the pixels of a map: numbers, sums and smallest values. The file is the string [s], and nothing of it is copied. *)
open Number_spec
open Pixel_spec
module View = Vox_string_view

(* {1 Numbers} *)

let[@inline] (at_of @ total) (s : string) (i : int) : {v : int | v = at (View.contents s) i} =
  ghost_ (at_def (View.contents s) i; Vox_iarray.at_outside (View.contents s) i);
  if 0 <= i && i < View.length s then (let v = Maps_spec.code_of (View.get s i) in if 0 <= v && v < 256 then v else 0) else -1
let (eight_of @ total) (s : string) (i : int) : {v : int | v = eight (View.contents s) i} =
  ghost_ (eight_def (View.contents s) i);
  let top = at_of s (i + 7) in
  if 64 <= top && top < 128 then largest
  else if 128 <= top && top < 192 then lowest
  else at_of s i + 256 * at_of s (i + 1) + 65_536 * at_of s (i + 2) + 16_777_216 * at_of s (i + 3)
    + 4_294_967_296 * at_of s (i + 4) + 1_099_511_627_776 * at_of s (i + 5) + 281_474_976_710_656 * at_of s (i + 6)
    + 72_057_594_037_927_936 * (if top < 128 then top else top - 256)
let (count_of @ total) (s : string) : {n : int | n = count (View.contents s)} = ghost_ (count_def (View.contents s)); Int.Refined.div (View.length s) 8
let (number_of @ total) (s : string) (k : int) : {v : int | v = number (View.contents s) k} =
  ghost_ (number_def (View.contents s) k); if 0 <= k && k < count_of s then eight_of s (8 * k) else 0

(* {1 Pixels} *)

let[@inline] (seen_of @ total) (s : string) (m : map) (i : int) : {v : int | v = seen (View.contents s) m i} =
  ghost_ (seen_def (View.contents s) m i);
  let v = number_of s (m.values + i) in if v = missing || (m.void && v = 0) || v < m.low || m.high < v then missing else v
let[@inline] (weight_of @ total) (s : string) (m : map) (i : int) : {v : int | v = weight (View.contents s) m i} =
  ghost_ (weight_def (View.contents s) m i); if m.weights < 0 then 1 else number_of s (m.weights + i)
let (term_from @ total) (s : string) (m : map) (t : term) (i : int) : {v : Bigint.t | v = term_of (View.contents s) m t i} =
  ghost_ (term_of_def (View.contents s) m t i);
  match t with
  | Pixels -> if seen_of s m i = missing then 0Z else 1Z
  | All -> Bigint.of_int (weight_of s m i)
  | Known -> if seen_of s m i = missing then 0Z else Bigint.of_int (weight_of s m i)
  | Products -> let v = seen_of s m i in if v = missing then 0Z else Bigint.mul (Bigint.of_int (weight_of s m i)) (Bigint.of_int v)
  | Of_code c -> let v = seen_of s m i in if v = missing || v <> c then 0Z else Bigint.of_int (weight_of s m i)

(* {1 Sums} *)

(* [sofar] and what comes from pixel [i] on make [all]. *)
let rec (sum_from @ total) (s : string) (m : map) (t : term) (i : {i : int | 0 <= i}) (all : Bigint.t @ ghost)
    (sofar : {v : Bigint.t | Bigint.add v (sum (View.contents s) m t i) = all}) : {v : Bigint.t | v = all} =
  ghost_ (sum_def (View.contents s) m t i);
  if i < m.n then sum_from s m t (i + 1) (ghost_ all) (Bigint.add sofar (term_from s m t i)) else sofar
[@@decreases let i : int = i in let n : int = m.n in if 0 <= i && i < n then n - i else 0]
let (sum_of @ total) (s : string) (m : map) (t : term) : {v : Bigint.t | v = sum (View.contents s) m t 0} = sum_from s m t 0 (ghost_ (sum (View.contents s) m t 0)) 0Z

let (known_of @ total) (s : string) (m : map) : {v : Bigint.t | v = known (View.contents s) m} = ghost_ (known_def (View.contents s) m); sum_of s m Pixels
let (share_of @ total) (s : string) (m : map) : {f : field | f === share (View.contents s) m} =
  ghost_ (share_def (View.contents s) m); if m.n = 0 then Nothing else Number (nearest (Bigint.mul 1_000_000Z (sum_of s m Known)) (sum_of s m All))
let (mean_of @ total) (s : string) (m : map) : {f : field | f === mean (View.contents s) m} =
  ghost_ (mean_def (View.contents s) m);
  if Bigint.equal (known_of s m) 0Z then Nothing else Number (nearest (sum_of s m Products) (Bigint.mul 100Z (sum_of s m Known)))

let rec (least_from @ total) (s : string) (m : map) (i : {i : int | 0 <= i}) (all : int @ ghost) (sofar : {v : int | lesser v (least (View.contents s) m i) = all}) : {v : int | v = all} =
  let b = ghost_ (View.contents s) in ghost_ (least_def b m i);
  if i < m.n then begin
    let v = seen_of s m i in
    ghost_ (let w = least b m (i + 1) in lesser_def sofar (least b m i); lesser_def v w; lesser_def sofar v; lesser_def (lesser sofar v) w);
    least_from s m (i + 1) (ghost_ all) (lesser sofar v) end
  else begin ghost_ (lesser_def sofar missing); sofar end
[@@decreases let i : int = i in let n : int = m.n in if 0 <= i && i < n then n - i else 0]
let (smallest_of @ total) (s : string) (m : map) (unit_ : Bigint.t) : {f : field | f === smallest (View.contents s) m unit_} =
  let b = ghost_ (View.contents s) in ghost_ (smallest_def b m unit_; lesser_def missing (least b m 0));
  let v = least_from s m 0 (ghost_ (least b m 0)) missing in if v = missing then Nothing else Number (nearest (Bigint.of_int v) unit_)
