(* Stands in for [Source_kernel.run] in the runner of native/source/whole, which joined.sh takes with this one name changed.
   The images and the rain of each watershed are in the file SKY, as prepare.py writes it. Not proved. *)
let skies = lazy (let t = Hashtbl.create 200 in Read.each (Sys.getenv "SKY")
  (fun i -> Hashtbl.replace t i.weather.name i.weather); t)
let run (files : Source_spec.input) : Source_spec.answer =
  let say what : Source_spec.answer = Printf.eprintf "%s: %s\n%!" files.name what; Refused (Not Names) in
  match Hashtbl.find_opt (Lazy.force skies) files.name with
  | None -> say "no images"
  | Some sky ->
    (match Joined.run { files; sky } with
     | Answer (_, _, r) -> r
     | Other_name -> say "other name"
     | Other_years -> say "other years"
     | No_weather c -> say (match c with Years -> "years" | Place -> "place" | Reach -> "reach" | Records -> "records"
       | Land -> "land" | Settings -> "settings"
         | Pixels -> "pixels" | Cells -> "cells"))
