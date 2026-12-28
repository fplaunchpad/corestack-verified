(* The tools of the rule: the number for a missing value, the trend and the slope.

   A list of the rule is the first [n] places of an array [a]. The range [r] says where its real
   values lie, so a value is present when it is [known] in the sense of the library. For the lists
   of a valid input that is so when it is not [missing] ([Bounds.present_or_missing]). *)
open Values

let missing : {m : int | m = -1_000_000_000_000} = -1_000_000_000_000

(* [rise / steps], with [steps] more than 0. *)
type quotient = { rise : int; steps : int }

(* Products and sums without a bound. *)
module Big = struct
  open Bigint

  (* t(t - 1)(2t + 5) *)
  let[@def] spread (t : int) = of_int t * (of_int t - of_int 1) * (of_int 2 * of_int t + of_int 5)

  (* 18 (|S| - 1)^2 10^8 <= crit V. Only asked for S other than 0. *)
  let[@def] by_chance (s : int) (v : Bigint.t) (crit : int) =
    let size = if of_int s < of_int 0 then ~- (of_int s) else of_int s in
    of_int 18 * ((size - of_int 1) * (size - of_int 1)) * of_int 100_000_000 <= of_int crit * v

  (* rise_x / steps_x < rise_y / steps_y *)
  let[@def] less (x : quotient) (y : quotient) =
    of_int x.rise * of_int y.steps < of_int y.rise * of_int x.steps
end
open Big

(* {1 Trend}  The test of Mann and Kendall. *)

(* 1 when the value at [j] is larger than that at [i], -1 when it is smaller, 0 when they are equal
   or one is missing. *)
let[@def] step (r : range) (a : int iarray) (i : int) (j : int) =
  if known r a i && known r a j then
    if item a i < item a j then 1 else if item a j < item a i then -1 else 0
  else 0

(* The sum of the steps from the places before [i] to [j]. *)
let[@def] rec steps_to (r : range) (a : int iarray) (j : int) (i : int) =
  if 0 < i then steps_to r a j (i - 1) + step r a (i - 1) j else 0
[@@decreases let i : int = i in if 0 < i then i else 0]

(* S: pairs that rise less pairs that fall, among the first [n] places. *)
let[@def] rec s (r : range) (a : int iarray) (n : int) =
  if 0 < n then s r a (n - 1) + steps_to r a (n - 1) (n - 1) else 0
[@@decreases let n : int = n in if 0 < n then n else 0]

(* How many of the first [n] places hold [x]. *)
let[@def] rec alike (r : range) (a : int iarray) (x : int) (n : int) =
  if 0 < n then alike r a x (n - 1) + (if known r a (n - 1) && item a (n - 1) = x then 1 else 0) else 0
[@@decreases let n : int = n in if 0 < n then n else 0]

(* The sum of [spread t] over the groups of equal values, [t] being the size of a group. A group
   is counted at the first place that holds its value, for the places before [i]. *)
let[@def] rec ties (r : range) (a : int iarray) (n : int) (i : int) =
  if 0 < i then
    Bigint.add (ties r a n (i - 1))
      (if known r a (i - 1) && alike r a (item a (i - 1)) (i - 1) = 0 then spread (alike r a (item a (i - 1)) n) else 0Z)
  else 0Z
[@@decreases let i : int = i in if 0 < i then i else 0]

(* V, 18 times the variance of S. *)
let[@def] v (r : range) (a : int iarray) (n : int) = Bigint.sub (spread (Means.count r a 0 n)) (ties r a n n)

let[@def] trend (r : range) (a : int iarray) (n : int) (crit : int) =
  if Means.count r a 0 n < 5 then missing
  else if s r a n = 0 then 0
  else if by_chance (s r a n) (v r a n) crit then 0
  else if s r a n > 0 then 1
  else -1

(* {1 Slope}  The median of all quotients, exact until the end. *)

(* The quotients of the pairs of [q] and a place before [p], put before [rest]. *)
let[@def] rec row (r : range) (a : int iarray) (q : int) (p : int) (rest : quotient list) =
  if 0 < p then
    if known r a (p - 1) && known r a q then
      { rise = item a q - item a (p - 1); steps = q - (p - 1) } :: row r a q (p - 1) rest
    else row r a q (p - 1) rest
  else rest
[@@decreases let p : int = p in if 0 < p then p else 0]

(* The quotients of all pairs of the first [n] places. *)
let[@def] rec quotients (r : range) (a : int iarray) (n : int) =
  if 0 < n then row r a (n - 1) (n - 1) (quotients r a (n - 1)) else []
[@@decreases let n : int = n in if 0 < n then n else 0]

let[@def] rec insert (x : quotient) (l : quotient list) =
  match l with
  | [] -> [x]
  | y :: t -> if less y x then y :: insert x t else x :: l

(* From the smallest to the largest. *)
let[@def] rec sort (l : quotient list) = match l with [] -> [] | x :: t -> insert x (sort t)

let[@def] rec size (l : quotient list) = match l with [] -> 0Z | _ :: t -> Bigint.add 1Z (size t)

(* The thing at place [k], from 0 on. *)
let[@def] rec nth (l : quotient list) (k : Bigint.t) =
  match l with
  | [] -> None
  | x :: t -> if Bigint.equal k 0Z then Some x else nth t (Bigint.sub k 1Z)

module Middle = struct
  open Bigint

  (* [q] is 100 times the median of [l], rounded once. For an even number of quotients the median
     is half the sum of the two in the middle: (x/c + y/d) / 2 = (xd + yc) / 2cd. *)
  let[@def] is_middle (l : quotient list) (q : int) =
    let m = size l in
    if m = of_int 0 then of_int q = of_int missing
    else if m mod of_int 2 = of_int 1 then
      match nth (sort l) ((m - of_int 1) / of_int 2) with
      | Some x -> Exact.is_r (of_int 100 * of_int x.rise) (of_int x.steps) (of_int q)
      | None -> false
    else
      match nth (sort l) (m / of_int 2 - of_int 1), nth (sort l) (m / of_int 2) with
      | Some x, Some y ->
        Exact.is_r (of_int 100 * (of_int x.rise * of_int y.steps + of_int y.rise * of_int x.steps))
          (of_int 2 * (of_int x.steps * of_int y.steps)) (of_int q)
      | _ -> false
end

let[@def] is_slope (r : range) (a : int iarray) (n : int) (q : int) = Middle.is_middle (quotients r a n) q
