(* Whole maps for part C, as the bytes of one file. Definition only.

   Byte 0 is the number of years n, bytes 1 to 3 are [later], [same] and [again], and bytes 4 to 52 the
   table, line after line. From byte 53 on, each pixel has 2 n bytes: the raw classes of its n years, and
   then its n crop classes. *)
open Years_spec
open Corrected

type bytes = char iarray

(* The number that a byte stands for. *)
external code : char -> {v : int | 0 <= v && v <= 255} @@ total = "%identity" [@@warning "-228"]

(* Byte [i], and -1 where the file has none. *)
let[@def] byte (b : bytes) (i : int) = match Vox_iarray.at b i with Some c -> let v : int = code c in v | None -> -1

let[@def] rec row (b : bytes) (at : int) (n : int) : int list = if 0 < n then byte b at :: row b (at + 1) (n - 1) else []
[@@decreases let n : int = n in if 0 < n then n else 0]

let[@def] rule_in (b : bytes) : rule =
  { table = Words.filled Words.zeros_49 0 (row b 4 49); later = byte b 1; same = byte b 2; again = byte b 3 }

(* The history that begins at byte [at]. *)
let[@def] history_at (b : bytes) (n : int) (at : int) : history = { y = row b at n; crop = row b (at + n) n }

let[@def] header_good (b : bytes) = 53 <= Iarray.length b && 6 <= byte b 0 && byte b 0 <= 40 && rule_good (rule_in b)

(* How many pixels stand from byte [at] to the end, or -1 when one of them is not accepted or not whole. *)
let[@def] rec pixels_from (b : bytes) (n : int) (at : int) =
  if at = Iarray.length b then 0
  else if 0 < n && 0 <= at && at < Iarray.length b && 2 * n <= Iarray.length b - at && n <= 40 && history_good (history_at b n at) then begin
    let k : int = pixels_from b n (at + 2 * n) in
    if k < 0 then -1 else k + 1
  end
  else -1
[@@decreases let n : int = n in let at : int = at in if 0 < n && n <= 40 && 0 <= at && at < Iarray.length b then Iarray.length b - at else 0]

(* The number of pixels of a file that is accepted, and -1 for one that is refused. *)
let[@def] pixels (b : bytes) = if header_good b then pixels_from b (byte b 0) 53 else -1

(* Where pixel [p] begins, counted from 0. *)
let[@def] rec start (n : int) (p : int) = if 0 < p then start n (p - 1) + 2 * n else 53
[@@decreases let p : int = p in if 0 < p then p else 0]

(* The answer for pixel [p]. *)
let[@def] pixel (b : bytes) (p : int) : result = result_of (rule_in b) (history_at b (byte b 0) (start (byte b 0) p))

(* {1 OUT}  Rows of n bytes. Row -1 has the statuses of the years, and row [p] the classes of pixel [p]. *)

(* The byte for year [t] in row [p]. *)
let[@def] in_row (b : bytes) (p : int) (t : int) = if p < 0 then status_at (byte b 0) t else Plain.nth (pixel b p).classes (t - 1)

(* How many bytes stand before it. *)
let[@def] rec before (n : int) (p : int) (t : int) =
  if 0 < p then n + before n (p - 1) t else if p = 0 then n + t - 1 else t - 1
[@@decreases let p : int = p in if 0 < p then p else 0]
