(* Stands in for [Change_join.change] in the runner of native/source/change, which build_change.sh takes with this name changed
   and without its ground areas. Not proved. *)
let change (s : Change_source.source) : Change_source.answer =
  match Grounded_change.change { outline = s.outline; a = s.a; b = s.b; c = s.c; d = s.d; e = s.e; f = s.f } with
  | Figures f -> Figures f
  | Refused (Not r) -> Refused r
  | Refused (No_area (w, _)) -> Refused (Ground w)
