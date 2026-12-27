(* The same with the images and the rain of each watershed, from the file SKY of native/source/season. Not proved. *)
let skies = lazy (let t = Hashtbl.create 200 in Read.each (Sys.getenv "SKY")
  (fun i -> Hashtbl.replace t i.weather.name i.weather); t)
let run (i : Source_spec.input) : Source_spec.answer =
  let say what : Source_spec.answer = Printf.eprintf "%s: %s\n%!" i.name what; Refused (Not Names) in
  match Hashtbl.find_opt (Lazy.force skies) i.name with
  | None -> say "no images"
  | Some sky ->
    match Grounded_season.run { files = Without.bare i; sky } with
    | Answer (_, _, r) -> Without.shown r
    | Not_ready f -> Without.refusal f
    | Other_name -> say "other name"
    | Other_years -> say "other years"
    | No_weather _ -> say "no weather"
