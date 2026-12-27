(* Runs the proved way on the inputs of a file and prints a line of JSON for each. Not proved. The format is that of data.py:
   32-bit numbers, and 64-bit ones for places. *)
open Cropland_spec

let data = ref ""
let at = ref 0
let int () = let v = Int32.to_int (String.get_int32_le !data !at) in at := !at + 4; v
let long () = let v = Int64.to_int (String.get_int64_le !data !at) in at := !at + 8; v
let many n f = List.init n (fun _ -> f ())
let binary () : binary = let m = long () in let e = int () in { m; e }
let cover () : cover =
  let year = int () in let left = binary () in let top = binary () in let wide = binary () in let high = binary () in
  let across = int () in let down = int () in let n = int () in let bytes = String.sub !data !at n in at := !at + n;
  { year; frame = { left; top; wide; high }; raster = { across; down; bytes } }

(* Metres and 10^-15 m. *)
let place () = let m = long () in let f = long () in Bigint.(of_int m * 1000000000000000Z + of_int f)
let input () : input =
  let covers = many (int ()) cover in
  let west = place () in let north = place () in let half_width = place () in let half_height = place () in
  let size (v : Bigint.t) : Outline_spec.positive = if Bigint.( > ) v 0Z then v else failwith "a pixel without a size" in
  let row = int () in let col = int () in let down = int () in let across = int () in
  { covers; grid = { west; north; half_width = size half_width; half_height = size half_height }; images = { row; col; down;
    across } }

let condition = function Years -> "years" | Numbers -> "numbers" | Frames -> "frames" | Bytes -> "bytes" | Poles ->
  "poles" | Longitudes -> "longitudes" | Place -> "place"
let all a = "[" ^ String.concat "," (List.init (Iarray.length a) (fun k -> string_of_int (Iarray.get a k))) ^ "]"

let () =
  data := In_channel.with_open_bin Sys.argv.(1) In_channel.input_all;
  while !at < String.length !data do
    print_endline (match (let i = input () in Cropland_kernel.(run i (room i))) with
      | Refused c -> Printf.sprintf "{\"refused\":\"%s\"}" (condition c)
      | Pixels f -> Printf.sprintf "{\"cropland\":%s,\"seen\":%s,\"known\":%s}" (all f.cropland) (all f.seen) (all f.known))
  done
