(* Reads image records and watersheds from a file of 32-bit numbers and prints a line for each
   watershed and season. Not proved. Format: see write_record and write_task in data.py. *)
open Indices_season

let data = In_channel.with_open_bin Sys.argv.(1) In_channel.input_all
let at = ref 0
let int () = let v = Int32.to_int (String.get_int32_le data !at) in at := !at + 4; v
let long () = let v = Int64.to_int (String.get_int64_le data !at) in at := !at + 8; v
let ints () : int iarray =
  let n = int () in
  (Iarray.of_list : int list -> int iarray) (List.init n (fun _ -> int ()))
let rows (l : int iarray list) = (Iarray.of_list : int iarray list -> int iarray iarray) l
let images () = let n = int () in rows (List.init n (fun _ -> ints ()))
let prefix (m : int iarray iarray) n =
  if n < 0 || n > Iarray.length m then m
  else (Iarray.init : int -> local_ (int -> int iarray) -> int iarray iarray) n (fun i -> Iarray.get m i)

type record = { first_green : int; ndvi : int iarray iarray; ndwi : int iarray iarray; clear : int iarray iarray; green_pixels : int;
  first_water : int; et : int iarray iarray; pet : int iarray iarray; water_pixels : int; first_rain : int; rain : int iarray iarray; rain_cells : int }
let line xs = print_endline (String.concat " " (List.map string_of_int xs))

let () =
  let r = ref None in
  while !at < String.length data do
    match int () with
    | 1 ->
      let first_green = int () in let green_pixels = int () in
      let ndvi = images () in let ndwi = images () in let clear = images () in
      let first_water = int () in let water_pixels = int () in
      let et = images () in let pet = images () in
      let first_rain = int () in let rain_cells = int () in
      let rain = images () in
      r := Some { first_green; ndvi; ndwi; clear; green_pixels; first_water; et; pet; water_pixels; first_rain; rain; rain_cells }
    | 2 ->
      let g = Option.get !r in
      let cut = int () in let year = int () in
      let crop = ints () in let cells = ints () in let g_low = ints () in let g_high = ints () in
      let cloudy_years = int () = 1 in let least = int () in let onset = int () in
      let sown = long () in let usual = long () in
      let green m = if cut = 1 then prefix m (23 * (year - g.first_green + 1)) else m in
      let water m = if cut = 1 then prefix m (23 * (year - g.first_water + 1)) else m in
      let ndvi = green g.ndvi in let ndwi = green g.ndwi in let clear = green g.clear in
      let et = water g.et in let pet = water g.pet in
      let rain = if cut = 1 then prefix g.rain (366 * (year - g.first_rain + 1)) else g.rain in
      (match season_of { year; first_green = g.first_green; ndvi; ndwi; clear; green_pixels = g.green_pixels;
          first_water = g.first_water; et; pet; water_pixels = g.water_pixels;
          first_rain = g.first_rain; rain; rain_cells = g.rain_cells;
          crop; cells; g_low; g_high; cloudy_years; least; onset; sown; usual } with
      | Refused -> line [0]
      | Season s ->
        let list a = List.init (Iarray.length a) (fun i -> Iarray.get a i) in
        line (1 :: list s.rain @ list s.normal @ list s.vci @ list s.mai @ list s.spi @ Drought_kernel.all_weeks s 25 0))
    | _ -> failwith "tag"
  done
