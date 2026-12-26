(* Reads one request a line and prints the answer, for [check.py]. *)
module E = Runoff_entry

let numbers s = Iarray.of_list (List.map int_of_string (List.filter (( <> ) "") (String.split_on_char ' ' s)))

let show refused days =
  print_endline (String.concat " " (List.map string_of_int (refused :: days)))

let answer line =
  match String.split_on_char '|' line with
  | ["unit"; rain; dry; average; wet] ->
    let a = E.unit_runoff (numbers rain) (int_of_string dry) (int_of_string average) (int_of_string wet) in
    show a.refused a.days
  | ["watershed"; rain; dry; average; wet; area] ->
    let a = E.watershed_runoff (numbers rain) (numbers dry) (numbers average) (numbers wet) (numbers area) in
    show a.refused a.days
  | ["retentions"; water; cover; soil; slope] ->
    let a = E.retentions (bool_of_string water) (int_of_string cover) (int_of_string soil) (int_of_string slope) in
    show a.refused [a.dry; a.average; a.wet]
  | ["time"; days; units] ->
    let days = int_of_string days and units = int_of_string units in
    let rain = Iarray.init days (fun d -> if d mod 4 = 0 then 1_000 * (d * 7919 mod 97) else 0) in
    let dry = Iarray.init units (fun i -> 100_000 + 1_000 * (i mod 400)) in
    let average = Iarray.init units (fun i -> 50_000 + 500 * (i mod 400)) in
    let wet = Iarray.init units (fun i -> 20_000 + 200 * (i mod 400)) in
    let area = Iarray.init units (fun i -> 1_000_000 * (1 + i mod 900)) in
    let t = Sys.time () in
    let a = E.watershed_runoff rain dry average wet area in
    let t = Sys.time () -. t in
    Printf.printf "%d %d days %.3f s\n" a.refused (List.length a.days) t
  | _ -> failwith "bad request"

let () = try while true do answer (input_line stdin) done with End_of_file -> ()
