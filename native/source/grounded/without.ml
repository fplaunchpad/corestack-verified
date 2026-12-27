(* Stands in for [Source_kernel.run] in the runner of native/source/whole, which build.sh takes with this name changed and
   without its ground areas. What is handed on is proved, and the words are not. *)
open Stages
open Parts
open Grounded_spec
module S = Source_spec

(* The input without its ground areas. With them it is the one that was given. *)
let (taken @ total) (s : S.input) : {i : input | with_ground i s.ground === s} =
  let i = { name = s.name; outline = s.outline; covers = s.covers; soil = s.soil; slope = s.slope; bins = s.bins;
    climate = s.climate } in
  ghost_ (with_ground_def i s.ground); i

let run (s : S.input) : {a : answer | right (taken s) a} = Grounded_kernel.run (taken s)

(* [print] writes the figures, or a refusal of [Source_spec]. *)
let refused = Printf.sprintf "{\"refused\":%S}"
let words (print : S.answer -> string) : answer -> string = function
  | Figures f -> print (Figures f)
  | Refused (Not c) -> print (Refused (Not c))
  | Refused (No_window a) -> print (Refused (No_window a))
  | Refused (No_area (_, l)) -> refused ("no area" ^ Earth.in_words l)
let show print s = words print (run s)
