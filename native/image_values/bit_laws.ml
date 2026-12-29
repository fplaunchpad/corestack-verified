(* The bits of two numbers: both statements say the same, and more bits in a mask take nothing away. *)
open Bigint
open Word_spec
open Asked_spec
open Pixel_spec
open Plain_values

let[@def] rec power (n : t) : t = if n <= 0Z then 1Z else 2Z * power (n - 1Z)
[@@decreases if n <= 0Z then 0Z else n]
let (halves @ total) (b : {b : t | b = 0Z || b = 1Z}) (h : t) : {u : unit | (b + 2Z * h) / 2Z = h && (b + 2Z * h) mod 2Z = b} = ()
let rec (both_is @ total) (v : t) (w : t) (n : t) : {u : unit | let r = both v w n in 0Z <= r && r < power n && bits_of_both v w r n} =
  let r = both v w n in both_def v w n; power_def n; bits_of_both_def v w r n; odd_def v; odd_def w; odd_def r;
  if n <= 0Z then () else begin
    both_is (v / 2Z) (w / 2Z) (n - 1Z); halves (if v mod 2Z = 1Z && w mod 2Z = 1Z then 1Z else 0Z) (both (v / 2Z) (w / 2Z) (n - 1Z)) end
[@@decreases if n <= 0Z then 0Z else n]
let (half_of @ total) (r : t) : {u : unit | r = 2Z * (r / 2Z) + r mod 2Z && 0Z <= r mod 2Z && r mod 2Z < 2Z} = ()
let rec (one_both @ total) (v : t) (w : t) (n : t) (r : {r : t | 0Z <= r && r < power n && bits_of_both v w r n}) : {u : unit | r = both v w n} =
  both_def v w n; power_def n; bits_of_both_def v w r n; odd_def v; odd_def w; odd_def r; half_of r;
  if n <= 0Z then () else one_both (v / 2Z) (w / 2Z) (n - 1Z) (r / 2Z)
[@@decreases if n <= 0Z then 0Z else n]
let (power_16 @ total) (u : unit) : {u : unit | power 16Z = 65_536Z} =
  power_def 16Z; power_def 15Z; power_def 14Z; power_def 13Z; power_def 12Z; power_def 11Z; power_def 10Z; power_def 9Z; power_def 8Z; power_def 7Z; power_def 6Z; power_def 5Z; power_def 4Z; power_def 3Z;
  power_def 2Z; power_def 1Z; power_def 0Z

let (part_is @ total) (k : test) (r : t option) : {u : unit | is_part k r === (r === part_of k)} =
  is_part_def k r; part_of_def k; power_16 ();
  match k.quality with
  | None -> ()
  | Some v -> both_is v k.mask 16Z; (match r with Some r -> if 0Z <= r && r < 65_536Z && bits_of_both v k.mask r 16Z then one_both v k.mask 16Z r else () | None -> ())
let rec (parts_are @ total) (l : test list) (r : t option list) : {u : unit | are_parts l r === (r === parts l)} =
  are_parts_def l r; parts_def l; match l, r with k :: l, v :: r -> part_is k v; parts_are l r | _ -> ()
let rec (among_is @ total) (k : test) (v : {v : t | part_of k === Some v}) (l : t list) : {u : unit | has_part k l === is_among v l} =
  has_part_def k l; is_among_def v l; match l with [] -> () | u :: r -> part_is k (Some u); among_is k v r
let rec (state_parts @ total) (l : test list) : {u : unit | some_missing l === some_unknown l && (some_missing l || all_allowed l === not (some_forbidden l))} =
  some_missing_def l; some_unknown_def l; all_allowed_def l; some_forbidden_def l;
  match l with [] -> () | k :: r -> state_parts r; is_unknown_def k; part_of_def k; (match part_of k with Some v -> among_is k v k.allowed | None -> ())
let (state_is @ total) (l : test list) : {u : unit | clear_reason l = state l} = clear_reason_def l; state_def l; state_parts l

(* {1 More bits in a mask} *)

(* Of the last [n] bits, [w] has all that [m] has. *)
let[@def] rec holds_bits (m : t) (w : t) (n : t) : bool = n <= 0Z || ((not (odd m) || odd w) && holds_bits (m / 2Z) (w / 2Z) (n - 1Z))
[@@decreases if n <= 0Z then 0Z else n]
let rec (fewer_bits @ total) (v : t) (m : t) (w : t) (n : {n : t | holds_bits m w n && both v w n = 0Z}) : {u : unit | both v m n = 0Z} =
  holds_bits_def m w n; both_def v m n; both_def v w n; odd_def m; odd_def w;
  if n <= 0Z then () else begin both_is (v / 2Z) (w / 2Z) (n - 1Z); fewer_bits (v / 2Z) (m / 2Z) (w / 2Z) (n - 1Z) end
[@@decreases if n <= 0Z then 0Z else n]
