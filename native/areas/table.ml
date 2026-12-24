(* Every code of a zone with its area, and the area of the whole zone. *)
open Zone

let three (z : rows) (a : {a : areas | Iarray.length a = Iarray.length z})
    (g : {g : int | 0 <= g && g <= 12})
    (s : {s : int | s = Laws.sum z a (Iarray.length z) g})
    (f : (g : int) -> {t : int | t = area z a g (Iarray.length z)} -> unit) :
    {t : int | t = Laws.sum z a (Iarray.length z) (g + 3)} =
  let #{ Kernel.a = x; b = y; c = w } = Kernel.totals z a g (g + 1) (g + 2) in
  f g x; f (g + 1) y; f (g + 2) w;
  ghost_ (Laws.sum_def z a (Iarray.length z) (g + 1);
          Laws.sum_def z a (Iarray.length z) (g + 2);
          Laws.sum_def z a (Iarray.length z) (g + 3));
  s + x + y + w

let iter (z : rows) (a : {a : areas | Iarray.length a = Iarray.length z})
    (f : (g : int) -> {t : int | t = area z a g (Iarray.length z)} -> unit) :
    {t : int | t = Laws.below z a 15 (Iarray.length z) && 0 <= t} =
  ghost_ (Laws.sum_def z a (Iarray.length z) 0);
  let s = three z a 0 0 f in
  let s = three z a 3 s f in
  let s = three z a 6 s f in
  let s = three z a 9 s f in
  let s = three z a 12 s f in
  ghost_ (Laws.conserved z a; Laws.below_range z a 15 (Iarray.length z));
  s
