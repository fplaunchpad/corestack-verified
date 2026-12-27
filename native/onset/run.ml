(* Reads a file of 32-bit numbers as data.py writes it, and prints a line for each watershed: the number of a condition, or
   0 and eight numbers for each season. Not proved. *)
open Onset_spec

let data = In_channel.with_open_bin Sys.argv.(1) In_channel.input_all
let at = ref 0
let int () = let v = Int32.to_int (String.get_int32_le data !at) in at := !at + 4; v
let ints () : int iarray = let n = int () in (Iarray.of_list : int list -> int iarray) (List.init n (fun _ -> int ()))
let images () = let n = int () in (Iarray.of_list : int iarray list -> int iarray iarray) (List.init n (fun _ -> ints ()))
let number = function Years -> 1 | Place -> 2 | Images -> 3 | Values -> 4 | Pixels -> 5 | Kerala_date -> 6 | Dates -> 7
let mark = function Rain -> 1 | Rain_and_fallback -> 2 | Fallback -> 3

let () =
  let r = ref None in
  while !at < String.length data do
    match int () with
    | 1 ->
      let row = int () in let col = int () in let down = int () in let across = int () in
      let last = int () in let first_season = int () in let rain = images () in let stations = images () in
      let rain_days = ints () in let station_days = ints () in
      r := Some { row; col; down; across; last; first_season; rain; stations; rain_days; station_days; cells = ints () }
    | 2 ->
      let i = { (Option.get !r) with cells = ints () } in
      let line = match Onset_kernel.onset i with
        | Refused c -> [ number c ]
        | Onsets l -> 0 :: List.concat_map (fun s -> [ s.year; s.kerala_day; s.day; s.week; mark s.mark; s.on; s.on_dry;
          s.dry ]) l in
      print_endline (String.concat " " (List.map string_of_int line))
    | _ -> failwith "tag"
  done
