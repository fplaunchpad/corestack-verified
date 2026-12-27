(* Reads the watersheds of FILE, as native/source/season/prepare.py writes them, and the rain of the days for the onset from DAYS.
   Stops after COUNT of them when that is given. Prints a line for each: the refusal, or the weeks that the drought classes read,
   their marks as in run.ml and the rain cells. Not proved. *)
let days =
  let data = In_channel.with_open_bin Sys.argv.(2) In_channel.input_all in let at = ref 0 in
  let int () = let v = Int32.to_int (String.get_int32_le data !at) in at := !at + 4; v in
  let ints () : int iarray = let n = int () in (Iarray.of_list : int list -> int iarray) (List.init n (fun _ -> int ())) in
  let images () = let n = int () in (Iarray.of_list : int iarray list -> int iarray iarray) (List.init n (fun _ -> ints ())) in
  let rain = images () in let stations = images () in 
  let rain_days = ints () in let station_days = ints () in { Onset_handover.rain; stations; rain_days; station_days }
let numbers (a : int iarray) = String.concat " " (List.init (Iarray.length a) (fun i -> string_of_int (Iarray.get a i)))
let left = ref (if Array.length Sys.argv > 3 then int_of_string Sys.argv.(3) else max_int)
let () = Read.each Sys.argv.(1) (fun i -> if !left = 0 then exit 0; decr left; let r = Onset_handover.run i.weather days in
  print_endline (match r.answer with
  | No_weather _ -> "no weather" | Other_rain -> "other rain"
  | No_onset c -> (match c with Years -> "years" | Place -> "place" | Images -> "images" | Values -> "values" | Dates -> "dates"
      | Pixels -> "pixels"
      | Kerala_date -> "kerala")
  | Weather (_, _, Refused _) -> "refused"
  | Weather (found, _, Weather (_, x)) ->
    let mark (s : Onset_spec.season) = match s.mark with Rain -> "1" | Rain_and_fallback -> "2" | Fallback -> "3" in
    numbers x.onset ^ " | " ^ String.concat " " (List.map mark found) ^ " | " ^ numbers r.cells))
