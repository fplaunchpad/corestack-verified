(* The rule a second time, about the numbers of a file by their places alone and about the figures of the answer. Here are the words for both questions,
   plain_groups.ml has section 2 and plain_rings.ml section 3. Nothing of the definition is used but the byte at a place, how many numbers a file has, and
   the type of a figure. The laws join the two. *)
open File_spec

(* {1 The numbers of a file}  From the last of the eight bytes, which has the sign, to the first, and without a bound. *)

let[@def] longer (v : Bigint.t) (low : int) : Bigint.t = Bigint.add (Bigint.mul 256Z v) (Bigint.of_int low)
let[@def] stored (b : Number_spec.bytes) (k : int) : Bigint.t =
  let i = 8 * k in let at = Number_spec.at b in let top = at (i + 7) in
  longer (longer (longer (longer (longer (longer (longer (Bigint.of_int (if top <= 127 then top else top - 256)) (at (i + 6))) (at (i + 5))) (at (i + 4))) (at (i + 3))) (at (i + 2))) (at (i + 1))) (at i)
(* Number [k] of a row, and 0 where there is none. *)
let[@def] rec whole (f : file) (k : int) : Bigint.t =
  if k < 0 || count f <= k then 0Z
  else match f with
    | Given l -> Bigint.of_int (nth l k)
    | Joined (g, h) -> if count g <= k then whole h (k - count g) else whole g k
    | Cut (g, from, _) -> whole g (from + k)
    | Stored b -> stored b k
let[@def] as_int (v : Bigint.t) : int = match Bigint.to_int_opt v with Some n -> n | None -> 0
(* [v] times [w] numbers further on. *)
let[@def] stretch (v : int) (w : int) : int = as_int (Bigint.mul (Bigint.of_int v) (Bigint.of_int w))
(* The number that stands for M. *)
let[@def] no_value (u : unit) : Bigint.t = -1_000_000_000_000_000_000Z
let[@def] is_gone (v : Bigint.t) : bool = Bigint.equal v (no_value ())

(* {1 Limits}  What is wrong is looked for among the first [n] numbers behind [at]. *)

let[@def] outside (low : Bigint.t) (v : Bigint.t) (high : Bigint.t) : bool = Bigint.( < ) v low || Bigint.( < ) high v
let[@def] rec some_outside (b : file) (at : int) (n : int) (low : Bigint.t) (high : Bigint.t) : bool = 0 < n && (outside low (whole b (at + n - 1)) high || some_outside b at (n - 1) low high)
[@@decreases let n : int = n in if 0 < n then n else 0]
(* The same where M may stand. *)
let[@def] rec some_strange (b : file) (at : int) (n : int) (low : Bigint.t) (high : Bigint.t) : bool =
  0 < n && ((outside low (whole b (at + n - 1)) high && not (is_gone (whole b (at + n - 1)))) || some_strange b at (n - 1) low high)
[@@decreases let n : int = n in if 0 < n then n else 0]

(* {1 Figures} *)

(* a / d - 1/2 < v <= a / d + 1/2, as products. *)
let[@def] is_nearest (a : Bigint.t) (d : Bigint.t) (v : Bigint.t) : bool =
  let twice = Bigint.mul 2Z (Bigint.mul d v) in Bigint.( <= ) twice (Bigint.add (Bigint.mul 2Z a) d) && Bigint.( < ) (Bigint.add (Bigint.mul 2Z a) d) (Bigint.add twice (Bigint.mul 2Z d))
let[@def] rounded (f : Pixel_spec.field) (a : Bigint.t) (d : Bigint.t) : bool = match f with Pixel_spec.Number v -> is_nearest a d v | _ -> false
let[@def] is_nothing (f : Pixel_spec.field) : bool = match f with Pixel_spec.Nothing -> true | _ -> false
let[@def] is_number (f : Pixel_spec.field) (v : Bigint.t) : bool = match f with Pixel_spec.Number w -> Bigint.equal w v | _ -> false
