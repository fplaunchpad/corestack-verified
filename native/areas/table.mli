(* What the rest of the program may rely on. *)
open Zone

(** [iter z a f] calls [f g t] for every code [g] from 0 to 14, where [t] is the
    area of [g] in the zone. It returns the area of all pixels inside the zone. *)
val iter : (z : rows) -> (a : {a : areas | Iarray.length a = Iarray.length z}) ->
  ((g : int) -> {t : int | t = area z a g (Iarray.length z)} -> unit) ->
  {t : int | t = Laws.below z a 15 (Iarray.length z) && 0 <= t}
