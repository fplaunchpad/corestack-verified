(* Runoff of one day by the curve number method. The function and its laws are from Lean. *)
open Arith

(* What the ground can hold. With 10 m it holds all rain that a day can have. *)
type retention = {s : int | 0 <= s && s <= 10_000_000}

(* {1 Definition} [Contract.scs] on the numbers that it takes. *)

let[@def] scs (p : int) (s : int) =
  if 0 <= p && p <= 2_000_000 && 0 <= s && s <= 10_000_000 then Contract.scs p s else 0

(* {1 Bounds} *)

let (scs_range @ total) (p : depth) (s : retention) :
    {u : unit | 0 <= scs p s && scs p s <= p} =
  scs_def p s; Contract.scs_le p s

let (holds_all @ total) (p : depth) : {u : unit | scs p 10_000_000 = 0} =
  scs_def p 10_000_000; Contract.scs_holds_all p 10_000_000

let (holds_nothing @ total) (p : depth) : {u : unit | scs p 0 = p} =
  scs_def p 0; Contract.scs_holds_nothing p 0

(* {1 Code} *)

let[@inline] (runoff @ total) (p : depth) (s : retention) :
    {q : int | q = scs p s && 0 <= q && q <= p} =
  ghost_ (scs_def p s; scs_range p s);
  Contract.scs p s

(* Lean's run-time system has to run before its code. *)
let () = Lean_program.start ()
