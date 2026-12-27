(* Stands in for [Source_kernel.run] in the runner of native/source/whole, which build.sh takes with this name changed and
   without its ground areas. Not proved. *)
open Stages
open Parts
let bare (i : Source_spec.input) : Grounded_spec.input =
  { name = i.name; outline = i.outline; covers = i.covers; soil = i.soil; slope = i.slope; bins = i.bins; climate = i.climate }
let refusal (f : Grounded_spec.refusal) : Source_spec.answer =
  match f with
  | Not c -> Refused (Not c)
  | No_window a -> Refused (No_window a)
  | No_area (w, l) -> Refused (No_area (w, match l with Beyond r | Size r -> r))
let shown : Grounded_spec.answer -> Source_spec.answer = function Figures f -> Figures f | Refused f -> refusal f
let run (i : Source_spec.input) = shown (Grounded_kernel.run (bare i))
