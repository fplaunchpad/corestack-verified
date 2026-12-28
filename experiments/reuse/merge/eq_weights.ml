open Shared_sums
open Shared_terrain

(* A sum with a weight for each row is an amount. *)
let (weighed @ total) (number : bool) (at : (place -> int) @ total) (w : (int -> int) @ total) (a : (int -> int) @ total)
    (g : int) (is : ((r : int) -> {u : unit | w r = (if number then 1 else a r)}) @ total) :
    {u : unit | everywhere at w g = amount number at a g} =
  let f = area_if g in
  let to_ (b : (int -> int) @ total) (same : ((r : int) -> {u : unit | w r = b r}) @ total) :
      {u : unit | everywhere at w g = everywhere at b g} =
    let (each @ total) (p : place) : {u : unit | value f at w p = value f at b p} =
      same p.r; weight_is at w g p; weight_is at b g p in
    everywhere_def at w g; everywhere_def at b g; sum_same f at at w b each in
  amount_def number at a g;
  if number then begin
    let (same @ total) (r : int) : {u : unit | w r = one r} = is r; one_def r in to_ one same
  end else begin
    let (same @ total) (r : int) : {u : unit | w r = a r} = is r in to_ a same
  end
