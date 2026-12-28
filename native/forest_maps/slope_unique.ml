(* Program C: what is right for a file are the bytes of one OUT only, so what is proved of them is what the program gives. *)
open Bytes_spec
open Bytes_laws
open Slope_spec
open Slope
open Slope_laws
open Slope_page

(* One number only is right for a slope, also when it is not sure. This is [slope_one] of lean/Bounds.lean. The proofs below take it
   as an argument. *)
type t = Bigint.t
type slope_one = (n : t) -> (d : {d : t | Bounds_spec.slope_fits n d}) -> (s : {s : t | Bounds_spec.slope_is s n d}) -> (v : {v : t | Bounds_spec.slope_is v n d}) -> {u : unit | s = v}

let (same_slope @ total) (one : slope_one @ total) (b : bytes) (r : int) (c : int) (s : int) (e : {e : bool | slope_told b r c s e}) (v : int) (f : {f : bool | slope_told b r c v f}) : {u : unit | s = v && e = f} =
  slope_told_def b r c s e; slope_told_def b r c v f; match steepness b r c with None -> () | Some q -> one q.n q.d (Bigint.of_int s) (Bigint.of_int v)
(* Four bytes with the same number are the same. *)
let (same_bytes @ total) (a : {a : int | is_byte a}) (b : {b : int | is_byte b}) (c : {c : int | is_byte c}) (d : {d : int | is_byte d}) (x : {a : int | is_byte a}) (y : {b : int | is_byte b}) (z : {c : int | is_byte c})
    (w : {w : int | is_byte w && ((Says.top d * 256 + c) * 256 + b) * 256 + a = ((Says.top w * 256 + z) * 256 + y) * 256 + x}) : {u : unit | a = x && b = y && c = z && d = w} =
  is_byte_def a; is_byte_def b; is_byte_def c; is_byte_def d; is_byte_def x; is_byte_def y; is_byte_def z; is_byte_def w; Says.top_def d; Says.top_def w
let rec (same_from @ total) (one : slope_one @ total) (b : bytes) (p : int) (l : {l : int list | holds b p l}) (o : {o : int list | holds b p o}) : {u : unit | l === o} =
  holds_def b p l; holds_def b p o;
  if 0 <= p && p < pixels b then (match l, o with
    | a0 :: a1 :: a2 :: a3 :: e :: more, b0 :: b1 :: b2 :: b3 :: f :: rest ->
      same_slope one b (Walk_spec.row (cols b) p) (Walk_spec.col (cols b) p) (((Says.top a3 * 256 + a2) * 256 + a1) * 256 + a0) (e = 1) (((Says.top b3 * 256 + b2) * 256 + b1) * 256 + b0) (f = 1);
      same_bytes a0 a1 a2 a3 b0 b1 b2 b3; same_from one b (p + 1) more rest
    | _ -> ()) else ()
[@@decreases let p : int = p in let n : int = pixels b in if 0 <= p && p < n then n - p else 0]
(* Two answers for one file have the same bytes and the same page. *)
let (only_one @ total) (one : slope_one @ total) (b : accepted) (l : {l : int list | holds b 0 l}) (o : {o : int list | holds b 0 o}) (x : {a : answer | right b a}) (y : {a : answer | right b a}) : {u : unit | l === o && page x === page y} = ghost_ (
  same_from one b 0 l o; right_def b x; right_def b y; page_def x; page_def y)
(* A reason of which there is a fault, and none that comes before it, is the one that is said. *)
let (only_reason @ total) (b : bytes) (why : {w : reason | refused b === Some w}) (other : reason)
    (f : {f : Slope_refusals.Fault.fault | Slope_refusals.Fault.wrong b f && Slope_refusals.Fault.rank f = Slope_refusals.Fault.rank_said other})
    (first : ((g : {g : Slope_refusals.Fault.fault | Slope_refusals.Fault.wrong b g}) -> {u : unit | Slope_refusals.Fault.rank_said other <= Slope_refusals.Fault.rank g}) @ total) : {u : unit | other === why} =
  Slope_refusals.first_told b why f; first (Slope_refusals.something_wrong b why); Slope_refusals.Fault.rank_said_def why; Slope_refusals.Fault.rank_said_def other
