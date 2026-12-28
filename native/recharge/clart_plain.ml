(* Section 6 a second time, about the bytes of the file and those that are given out. Of the definition only [is_plain] is used, which says
   that the denominator of a fraction in lowest terms is small enough; clart_laws.ml has two laws of its own for it. Pixels are counted from
   0. *)
open Bigint
open Bytes_plain

let[@def] pixels (b : file) : t = signed b 24Z
let[@def transparent] at (p : t) (k : t) : t = 32Z + 34Z * p + k
let[@def] region (b : file) (p : t) : int = byte_at b (at p 0Z)
let[@def] potential (b : file) (p : t) : int = byte_at b (at p 1Z)
let[@def] over (b : file) (p : t) : t = worth b (at p 2Z) 16Z
let[@def] under (b : file) (p : t) : t = worth b (at p 18Z) 16Z

(* {1 Why a file is refused}  Each reason alone. *)

let[@def] rec some_mark (b : file) (p : t) : bool = p < pixels b && (not (Stdlib.( = ) (region b p) 0 || Stdlib.( = ) (region b p) 1) || Stdlib.( < ) 3 (potential b p) || some_mark b (p + 1Z))
[@@decreases if p < pixels b then pixels b - p else 0Z]
let[@def] rec some_slope (b : file) (p : t) : bool =
  p < pixels b && ((under b p <> 0Z && (242_000_000Z * under b p < over b p || not (Clart_spec.is_plain (over b p) (under b p)))) || some_slope b (p + 1Z))
[@@decreases if p < pixels b then pixels b - p else 0Z]
let[@def] is_given (b : file) : bool = signed b 8Z = 1Z
let[@def] wrong (b : file) (why : t) : bool =
  if why = 1Z then length b <= 31Z || outside 0Z (signed b 0Z) 1Z || outside 0Z (signed b 8Z) 1Z || pixels b <= -1Z
  else if why = 61Z then 1_000_000_001Z <= pixels b
  else if why = 2Z then length b <> 32Z + 34Z * pixels b || some_mark b 0Z
  else if why = 62Z then is_given b && outside 0Z (signed b 16Z) 1_000_000Z
  else if why = 63Z then some_slope b 0Z
  else false
let[@def] is_refused (b : file) (why : t) : bool =
  wrong b why && (why = 1Z || (not (wrong b 1Z) && (why = 61Z || (not (wrong b 61Z) && (why = 2Z || (not (wrong b 2Z) && (why = 62Z || not (wrong b 62Z))))))))
let[@def] is_accepted (b : file) : bool = not (wrong b 1Z) && not (wrong b 61Z) && not (wrong b 2Z) && not (wrong b 62Z) && not (wrong b 63Z)

(* {1 The steepest slope}  A fraction n / d. It is the square of the top over 10,000, or no T that counts is above it and it is one of them, or
   0. *)

type slope = { n : t; d : t }
let[@def] counts (b : file) (p : t) : bool = Stdlib.( = ) (region b p) 1 && 1Z <= under b p
let[@def] rec none_above (b : file) (p : t) (m : slope) : bool = pixels b <= p || ((not (counts b p) || over b p * m.d <= m.n * under b p) && none_above b (p + 1Z) m)
[@@decreases if p < pixels b then pixels b - p else 0Z]
let[@def] rec some_is (b : file) (p : t) (m : slope) : bool = p < pixels b && ((counts b p && over b p * m.d = m.n * under b p) || some_is b (p + 1Z) m)
[@@decreases if p < pixels b then pixels b - p else 0Z]
let[@def] steepest_right (b : file) (m : slope) : bool =
  1Z <= m.d && (if is_given b then 100_000_000Z * m.n = signed b 16Z * signed b 16Z * m.d else none_above b 0Z m && (m.n = 0Z || some_is b 0Z m))

(* {1 The class} *)

(* T is t / (d m.d) and Tm is u / (d m.d), so the two whole numbers are compared. [v] is one of the classes, each with all that holds for it. *)
let[@def] class_right (fill : bool) (pot : int) (n : t) (d : t) (m : slope) (v : int) : bool =
  let t = n * m.d in let u = m.n * d in
  let low = 100Z * t <= 9Z * u in let gentle = t <= 0Z || 16Z * t < u in
  (Stdlib.( = ) v 5 && not low)
  || (Stdlib.( = ) v 4 && low && not gentle)
  || (Stdlib.( = ) v pot && low && gentle && (25Z * t <= u || fill || Stdlib.( = ) pot 2))
  || (Stdlib.( = ) v 0 && low && gentle && u < 25Z * t && not fill && Stdlib.( <> ) pot 2)
let[@def] pixel_right (b : file) (m : slope) (p : t) (v : int) : bool =
  if Stdlib.( = ) (region b p) 1 && Stdlib.( <> ) (potential b p) 0 && under b p <> 0Z then class_right (signed b 0Z = 1Z) (potential b p) (over b p) (under b p) m v else Stdlib.( = ) v 255
let[@def] rec all_right (b : file) (m : slope) (p : t) (out : int list) : bool = match out with [] -> p = pixels b | v :: rest -> p < pixels b && pixel_right b m p v && all_right b m (p + 1Z) rest

type told = No of int | Yes of slope * int list
let[@def] right (b : file) (r : told) : bool = match r with No why -> is_refused b (of_int why) | Yes (m, out) -> is_accepted b && steepest_right b m && all_right b m 0Z out
