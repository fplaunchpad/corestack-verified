(* The same with the images and the rain of each watershed, from the file SKY of native/source/season. What is handed on is
   proved; finding the images of a watershed by its name, and the words, are not. *)
open Weather_spec
open Grounded_season

let run (s : Source_spec.input) (sky : Weather_spec.input) : {a : answer | is_answer { files = Without.taken s; sky } a} =
  Grounded_season.run { files = Without.taken s; sky }

let condition = function Years -> "years" | Place -> "place" | Reach -> "reach" | Records -> "records" | Land -> "land"
  | Settings -> "settings" | Pixels -> "pixels" | Cells -> "cells"
let words print : answer -> string = function
  | Answer (_, _, r) -> Without.words print r
  | Not_ready f -> Without.words print (Refused f)
  | Other_name -> Without.refused "images of another name"
  | Other_years -> Without.refused "images of other years"
  | No_weather c -> Without.refused ("images: " ^ condition c)

(* With OTHER, the name of a watershed, all get the images of that one. For the tests. *)
let skies = lazy (let t = Hashtbl.create 200 in Read.each (Sys.getenv "SKY")
  (fun i -> Hashtbl.replace t i.weather.name i.weather); t)
let show print (s : Source_spec.input) =
  match Hashtbl.find_opt (Lazy.force skies) (Option.value (Sys.getenv_opt "OTHER") ~default:s.name) with
  | None -> Without.refused "no images"
  | Some sky -> words print (run s sky)
