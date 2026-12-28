(* The file RUNOFF as one row of numbers, and what a reader gives of it.

   The first numbers are the ids of the pixels, one for each, and then each day has one for each pixel. The
   file can be too large for the memory, so [file] is only spoken of: no code here holds it. *)
open Values

type column = int iarray

(* How far the file is read. Nobody but the reader can make a place, and nobody can use one twice. *)
module Place : sig
  type t : value mod total contended logical
  val at : t @ local immutable -> int @@ total
end = struct
  type t = { at : int }
  let at (p @ local immutable) = p.at
end

(* {1 What is read} *)

let[@def] is_number : column @ immutable total -> (int -> (int -> int -> bool) @ total stateless) @ total stateless = fun file from k v -> v = item file (from + k)

(* [n] numbers from place [from] on, or those that are left when the file ends before. *)
let[@def] many (file : column) (from : int) (n : int) = let left = Iarray.length file - from in if n <= left then n else if left < 0 then 0 else left
let[@def] is_part (file : column) (from : int) (n : int) (row : column) = Iarray.length row = many file from n && Fill.every ((is_number file) from) row 0 (Iarray.length row)

type taken = { row : column @@ aliased; after : Place.t }
type count = {n : int | 0 <= n && n <= 100_000_000_000}

(* {1 The parts of the file} *)

(* The number [k] of the file is the id [v]. *)
let[@def] is_id : column @ immutable total -> (int -> int -> bool) @ total stateless = fun file k v -> k < Iarray.length file && item file k = v

(* Day [d] of [n] pixels begins after the ids and the days before it, each a row of [n] numbers. *)
let[@def] rec day_start (n : int) (d : int) = if d < 0 then 0 else day_start n (d - 1) + n
[@@decreases let d : int = d in if d < 0 then 0Z else Bigint.add (Bigint.of_int d) 1Z]
let[@def] is_row : column @ immutable total -> (int -> (int -> column -> bool @ ghost) @ total stateless) @ total stateless = fun file n d row -> ghost_ (is_part file (day_start n d) n row)

let rec (days_grow @ total) (n : count) (d : {d : int | -1 <= d && d <= 1_000_000}) : {u : unit | 0 <= day_start n d && day_start n d <= 100_000_000_000 * (d + 1)} =
  day_start_def n d; if d < 0 then () else days_grow n (d - 1)
[@@decreases let d : int = d in d + 1]

let (next_day @ total) (n : count) (d : {d : int | 0 <= d && d <= 1_000_000}) :
    {u : unit | day_start n 0 = n && day_start n (d + 1) = day_start n d + n && 0 <= day_start n d && day_start n d <= 100_000_100_000_000_000} =
  day_start_def n (-1); day_start_def n 0; day_start_def n (d + 1); days_grow n d

(* {1 In words}  Day [d] begins at place [n] x ([d] + 1). A row that is whole has the numbers from there on,
   and with one that is not whole the file ends before the next day begins. *)

let rec (as_product @ total) (n : count) (d : {d : int | -1 <= d && d <= 1_000_000}) : {u : unit | Bigint.of_int (day_start n d) = Bigint.mul (Bigint.of_int n) (Bigint.of_int (d + 1))} =
  day_start_def n d; days_grow n d; if d < 0 then () else begin days_grow n (d - 1); as_product n (d - 1) end
[@@decreases let d : int = d in d + 1]

let (row_told @ total) (file : column) (n : count) (d : {d : int | 0 <= d && d <= 1_000_000}) (row : {r : column | ((is_row file) n) d r}) (x : int) :
    {from : int | Bigint.of_int from = Bigint.mul (Bigint.of_int n) (Bigint.of_int (d + 1)) && Iarray.length row <= n
      && (if Iarray.length row = n then n = 0 || from + n <= Iarray.length file else Iarray.length file < from + n && (Iarray.length row = 0 || from + Iarray.length row = Iarray.length file))
      && (not (0 <= x && x < Iarray.length row) || item row x = item file (from + x))} @ ghost = ghost_ (
  let from = day_start n d in
  is_row_def file n d row; next_day n d; as_product n d; is_part_def file from n row; many_def file from n;
  (if 0 <= x && x < Iarray.length row then begin Fill.every_at ((is_number file) from) row x 0 (Iarray.length row); is_number_def file from x (Iarray.Refined.get row x); item_def row x end else ());
  from)
