(* Figures of the pixels of a map: section 3 of the rule. Definition. [b] is the file. *)
open Number_spec

(* The mark for a missing value. *)
let missing : {v : int | v = -1_000_000_000_000_000_000} = -1_000_000_000_000_000_000

(* The values of a map are the [n] numbers from [values] on, and its weights the [n] from [weights] on. A map without weights has -1 there, and each
   pixel counts 1. With [void] a 0 is missing. A value that is not from [low] to [high] is taken as missing. *)
type map = { values : int; weights : int; n : int; void : bool; low : int; high : int }

(* {1 A pixel} *)

let[@def] seen (b : bytes) (m : map) (i : int) : int =
  let v = number b (m.values + i) in
  if v = missing || (m.void && v = 0) || v < m.low || m.high < v then missing else v
let[@def] weight (b : bytes) (m : map) (i : int) : int = if m.weights < 0 then 1 else number b (m.weights + i)

(* {1 Sums}  What a pixel adds: 1 when it is known, its weight, its weight when it is known, weight times value, or its weight when it has this code. *)

type term = Pixels | All | Known | Products | Of_code of int
let[@def] term_of (b : bytes) (m : map) (t : term) (i : int) : Bigint.t =
  let v = seen b m i in let w = Bigint.of_int (weight b m i) in
  match t with
  | Pixels -> if v = missing then 0Z else 1Z
  | All -> w
  | Known -> if v = missing then 0Z else w
  | Products -> if v = missing then 0Z else Bigint.mul w (Bigint.of_int v)
  | Of_code c -> if v = missing || v <> c then 0Z else w
(* Over the pixels from [i] on. *)
let[@def] rec sum (b : bytes) (m : map) (t : term) (i : int) : Bigint.t =
  if 0 <= i && i < m.n then Bigint.add (term_of b m t i) (sum b m t (i + 1)) else 0Z
[@@decreases let i : int = i in let n : int = m.n in if 0 <= i && i < n then n - i else 0]

(* The largest whole number that is at most a / b + 1/2, for b above 0. *)
let[@def] nearest (a : Bigint.t) (b : Bigint.t) : Bigint.t = Bigint.div (Bigint.add (Bigint.mul 2Z a) b) (Bigint.mul 2Z b)

(* {1 The answer}  A line of the output: a number, nothing, a text, or two numbers. *)

type field = Number of Bigint.t | Nothing | Word of int list | Pair of Bigint.t * Bigint.t

(* {1 Count, share, mean and smallest value} *)

let[@def] known (b : bytes) (m : map) : Bigint.t = sum b m Pixels 0
(* In millionths. *)
let[@def] share (b : bytes) (m : map) : field = if m.n = 0 then Nothing else Number (nearest (Bigint.mul 1_000_000Z (sum b m Known 0)) (sum b m All 0))
(* Values are in millionths, and the mean in ten-thousandths. *)
let[@def] mean (b : bytes) (m : map) : field =
  if Bigint.equal (known b m) 0Z then Nothing else Number (nearest (sum b m Products 0) (Bigint.mul 100Z (sum b m Known 0)))

let[@def] lesser (v : int) (w : int) : int = if v = missing then w else if w = missing || v < w then v else w
(* The smallest known value from pixel [i] on, or [missing]. *)
let[@def] rec least (b : bytes) (m : map) (i : int) : int = if 0 <= i && i < m.n then lesser (seen b m i) (least b m (i + 1)) else missing
[@@decreases let i : int = i in let n : int = m.n in if 0 <= i && i < n then n - i else 0]
(* As a whole number of [unit] millionths. *)
let[@def] smallest (b : bytes) (m : map) (unit_ : Bigint.t) : field =
  let v = least b m 0 in if v = missing then Nothing else Number (nearest (Bigint.of_int v) unit_)

(* {1 Percentiles} *)

(* The known values from pixel [i] on. *)
let[@def] rec listed (b : bytes) (m : map) (i : int) : int list =
  if 0 <= i && i < m.n then (let v = seen b m i in let later = listed b m (i + 1) in if v = missing then later else v :: later) else []
[@@decreases let i : int = i in let n : int = m.n in if 0 <= i && i < n then n - i else 0]
(* In growing order. *)
let[@def] rec put_in (v : int) (l : int list) : int list = match l with [] -> [ v ] | w :: later -> if v <= w then v :: l else w :: put_in v later
let[@def] rec in_order (l : int list) : int list = match l with [] -> [] | v :: later -> put_in v (in_order later)
(* Number [k] of a list, the first is 0. *)
let[@def] rec item (l : int list) (k : Bigint.t) : int = match l with [] -> 0 | v :: later -> if Bigint.( <= ) k 0Z then v else item later (Bigint.sub k 1Z)

(* (m - 1) p = 100 q + r for the m known values, in ten-thousandths. *)
let[@def] percentile (b : bytes) (m : map) (p : Bigint.t) : field =
  if Bigint.equal (known b m) 0Z then Nothing
  else begin
    let v = in_order (listed b m 0) in let steps = Bigint.mul (Bigint.sub (known b m) 1Z) p in
    let q = Bigint.div steps 100Z in let r = Bigint.modulo steps 100Z in
    let here = Bigint.of_int (item v q) in
    if Bigint.equal r 0Z then Number (nearest here 100Z)
    else (let next = Bigint.of_int (item v (Bigint.add q 1Z)) in Number (nearest (Bigint.add (Bigint.mul 100Z here) (Bigint.mul (Bigint.sub next here) r)) 10_000Z))
  end
let[@def] rec percentiles (b : bytes) (m : map) (l : Bigint.t list) (rest : field list) : field list =
  match l with [] -> rest | p :: later -> percentile b m p :: percentiles b m later rest

(* {1 The most frequent class} *)

(* Of the codes from -1,000,000 to [k], at most 1,000,000, the one with the largest sum of weights, and among equals the lowest. *)
let[@def] rec heaviest (b : bytes) (m : map) (k : int) : int =
  if -1_000_000 < k && k <= 1_000_000 then (let c = heaviest b m (k - 1) in if Bigint.( < ) (sum b m (Of_code c) 0) (sum b m (Of_code k) 0) then k else c)
  else -1_000_000
[@@decreases let k : int = k in if -1_000_000 < k && k <= 1_000_000 then k + 1_000_000 else 0]
(* [missing] when no pixel is known. *)
let[@def] winner (b : bytes) (m : map) : int = if Bigint.equal (known b m) 0Z then missing else heaviest b m 1_000_000
