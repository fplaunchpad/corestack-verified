open Contract
type depth = {p : int | 0 <= p && p <= 2_000_000}
type retention = {s : int | 0 <= s && s <= 10_000_000}
(* Water that stays in the soil. *)
let (stays @ total) (p : depth) (s : retention) : {r : int | 0 <= r && r <= p} =
  ghost_ (runoff_le p s);
  p - runoff p s
(* Extra runoff when the rain rises from p to q. *)
let (extra @ total) (p : depth) (q : {q : depth | p <= q}) (s : retention) : {r : int | 0 <= r} =
  ghost_ (runoff_mono p q s);
  runoff q s - runoff p s
let () =
  Lean_program.start ();
  Printf.printf "stays %d, extra %d\n" (stays 50_000 100_000) (extra 50_000 80_000 100_000)
