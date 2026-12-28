(* What the number of pixels of a file means: every pixel is there and accepted, and when there is no such
   number, something is wrong. *)
open Years_spec
open Corrected
open Map_spec

type years = {n : int | 6 <= n && n <= 40}

let rec (row_size @ total) (b : bytes) (at : int) (n : {n : int | 0 <= n && n <= 40}) : {u : unit | size (row b at n) = n} =
  row_def b at n; size_def (row b at n); if n = 0 then () else row_size b (at + 1) (n - 1)
[@@decreases let n : int = n in n]

(* [2 n] bytes for each pixel, and no more. *)
let rec (fits @ total) (b : bytes) (n : years) (at : {i : int | 0 <= i && i <= Iarray.length b}) :
    {u : unit | pixels_from b n at = -1 || (0 <= pixels_from b n at && pixels_from b n at <= Iarray.length b - at)} =
  pixels_from_def b n at;
  if at = Iarray.length b then () else if 2 * n <= Iarray.length b - at then fits b n (at + 2 * n) else ()
[@@decreases let i : int = at in Iarray.length b - i]

(* From pixel [q], which begins at byte [at], the pixels up to the last: pixel [p] is accepted. *)
let rec (good_from @ total) (b : bytes) (n : years) (q : {q : int | 0 <= q}) (at : {i : int | i = start n q && 53 <= i && i <= Iarray.length b && q <= i})
    (p : {p : int | q <= p && p < q + pixels_from b n at}) :
    {u : unit | history_good (history_at b n (start n p)) && start n p + 2 * n <= Iarray.length b && 53 <= start n p} =
  pixels_from_def b n at; start_def n (q + 1); start_def n q; fits b n at;
  if p = q then () else good_from b n (q + 1) (at + 2 * n) p
[@@decreases let i : int = at in Iarray.length b - i]

(* Pixel [p] of an accepted file is there, with all its bytes, and accepted. *)
let (pixel_good @ total) (b : bytes) (p : {p : int | 0 <= p && p < pixels b}) :
    {u : unit | header_good b && history_good (history_at b (byte b 0) (start (byte b 0) p)) && start (byte b 0) p + 2 * byte b 0 <= Iarray.length b} =
  pixels_def b; header_good_def b; start_def (byte b 0) 0; good_from b (byte b 0) 0 53 p

(* The file ends where the last pixel does. *)
let rec (ends_from @ total) (b : bytes) (n : years) (q : {q : int | 0 <= q}) (at : {i : int | i = start n q && 53 <= i && i <= Iarray.length b && q <= i && 0 <= pixels_from b n i}) :
    {u : unit | start n (q + pixels_from b n at) = Iarray.length b} =
  pixels_from_def b n at; start_def n (q + 1); fits b n at;
  if at = Iarray.length b then () else ends_from b n (q + 1) (at + 2 * n)
[@@decreases let i : int = at in Iarray.length b - i]

let (whole_file @ total) (b : bytes) : {u : unit | pixels b < 0 || start (byte b 0) (pixels b) = Iarray.length b} =
  pixels_def b; header_good_def b; start_def (byte b 0) 0;
  if header_good b && 0 <= pixels_from b (byte b 0) 53 then ends_from b (byte b 0) 0 53 else ()

(* A refused file has a bad header, or a first pixel that is not whole or not accepted. *)
type fault = Header | At_pixel of int

(* The first [p] pixels are whole and accepted. *)
let[@def] rec sound (b : bytes) (n : int) (p : int) =
  if 0 < p then sound b n (p - 1) && start n (p - 1) + 2 * n <= Iarray.length b && history_good (history_at b n (start n (p - 1))) else true
[@@decreases let p : int = p in if 0 < p then p else 0]

let[@def] is_fault (b : bytes) (f : fault) =
  let n : int = byte b 0 in
  match f with
  | Header -> not (header_good b)
  | At_pixel p -> 0 <= p && sound b n p && start n p < Iarray.length b && (Iarray.length b < start n p + 2 * n || not (history_good (history_at b n (start n p))))

let rec (fault_from @ total) (b : bytes) (n : {n : years | n = byte b 0}) (q : {q : int | 0 <= q && sound b n q})
    (at : {i : int | i = start n q && 53 <= i && i <= Iarray.length b && q <= i && pixels_from b n i < 0}) : {f : fault | is_fault b f} =
  pixels_from_def b n at; start_def n (q + 1); is_fault_def b (At_pixel q); sound_def b n (q + 1);
  if Iarray.length b - at < 2 * n || not (history_good (history_at b n at)) then At_pixel q
  else begin fits b n (at + 2 * n); fault_from b n (q + 1) (at + 2 * n) end
[@@decreases let i : int = at in Iarray.length b - i]

let (fault @ total) (b : {b : bytes | pixels b < 0}) : {f : fault | is_fault b f} =
  pixels_def b; header_good_def b; is_fault_def b Header; start_def (byte b 0) 0; sound_def b (byte b 0) 0;
  if header_good b then fault_from b (byte b 0) 0 53 else Header

let rec (sound_before @ total) (b : bytes) (n : int) (p : {p : int | sound b n p}) (q : {q : int | 0 <= q && q < p}) : {u : unit | start n q + 2 * n <= Iarray.length b} =
  sound_def b n p; if q = p - 1 then () else sound_before b n (p - 1) q
[@@decreases let p : int = p in if 0 < p then p else 0]

(* An accepted file has no fault. *)
let (no_fault @ total) (b : {b : bytes | 0 <= pixels b}) (f : fault) : {u : unit | not (is_fault b f)} =
  is_fault_def b f; pixels_def b; header_good_def b; whole_file b;
  match f with
  | Header -> ()
  | At_pixel p -> if 0 <= p && p < pixels b then pixel_good b p else if pixels b < p && sound b (byte b 0) p then sound_before b (byte b 0) p (pixels b) else ()

(* {1 Which byte is what} *)

let rec (row_length @ total) (b : bytes) (at : int) (n : {n : int | 0 <= n && n <= 1000}) : {u : unit | Plain.has_length (row b at n) n} =
  row_def b at n; Plain.has_length_def (row b at n) n; if n = 0 then () else row_length b (at + 1) (n - 1)
[@@decreases let n : int = n in n]

let rec (row_at @ total) (b : bytes) (at : int) (n : {n : int | n <= 1000}) (k : {k : int | 0 <= k && k < n}) : {u : unit | Plain.nth (row b at n) k = byte b (at + k)} =
  row_def b at n; Plain.nth_def (row b at n) k; if k = 0 then () else row_at b (at + 1) (n - 1) (k - 1)
[@@decreases let k : int = k in k]

(* Year [t] of pixel [p]: its raw class and its crop class. *)
let (year_at @ total) (b : bytes) (n : years) (p : int) (t : {t : int | 1 <= t && t <= n}) :
    {u : unit | let h = history_at b n (start n p) in
      Plain.nth h.y (t - 1) = byte b (start n p + t - 1) && Plain.nth h.crop (t - 1) = byte b (start n p + n + t - 1)} =
  history_at_def b n (start n p); row_at b (start n p) n (t - 1); row_at b (start n p + n) n (t - 1)

(* The table: line [i] and column [j] is byte 4 + 7 i + j. *)
let (table_at @ total) (b : bytes) (i : {i : int | 0 <= i && i < 7}) (j : {j : int | 0 <= j && j < 7}) :
    {u : unit | Values.item (rule_in b).table (7 * i + j) = byte b (4 + 7 * i + j) && Iarray.length (rule_in b).table = 49
      && (rule_in b).later = byte b 1 && (rule_in b).same = byte b 2 && (rule_in b).again = byte b 3} =
  rule_in_def b; row_length b 4 49; Words_laws.table_from (row b 4 49) (7 * i + j); row_at b 4 49 (7 * i + j); Words.zeros ()
