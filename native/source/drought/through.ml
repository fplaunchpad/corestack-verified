(* Stands between the runner of ../whole, which build.sh takes with one call changed, and [Full_kernel]. The images, the rain
   and its
   days are in the file SKY, as data.py writes it: one record for all watersheds, or one for each. Not proved. *)
open Full_spec

let regions = lazy (
  let a = In_channel.with_open_bin (Sys.getenv "SKY") In_channel.input_all in Read.data := a; Read.at := 0;
  let rec more l = if !Read.at = String.length a then Array.of_list (List.rev l) else begin
    let r = Read.record () in
    let rain = Read.images () in let stations = Read.images () in let rain_days = Read.ints () in let station_days = Read.ints
       () in
    more ((r, { H.rain; stations; rain_days; station_days }) :: l) end in
  more [])

let calls = ref 0
let kept = ref None    (* the last region, with its cropland worked out *)
let region covers : place -> result =
  let all = Lazy.force regions in let k = if Array.length all = 1 then 0 else !calls in incr calls;
  match !kept with
  | Some (at, maps, run) when at = k && maps == covers -> run
  | _ ->
    let r, days = all.(k) in
    let g = { covers; grid = r.grid; images = r.images; rain_part = r.rain_part; first_green = r.first_green; ndvi = r.ndvi;
      ndwi = r.ndwi; clear = r.clear; first_water = r.first_water; et = r.et; pet = r.pet; first_rain = r.first_rain; rain =
         r.rain;
      cloudy_years = r.cloudy_years; least = r.least; days } in
    let run = Full_kernel.run g in let run (p : place) : result = run p in kept := Some (k, covers, run); run

let numbers (a : int iarray) = "[" ^ String.concat "," (List.init (Iarray.length a) (fun k -> string_of_int (Iarray.get a k)))
   ^ "]"
let cropland : C.condition -> string = function Years -> "years" | Numbers -> "numbers" | Frames -> "frames" | Bytes -> "bytes"
  | Poles -> "poles" | Longitudes -> "longitudes" | Place -> "place"
let weather : W.condition -> string = function Years -> "years" | Place -> "place" | Reach -> "reach" | Records -> "records"
  | Land -> "land" | Settings -> "settings" | Pixels -> "pixels" | Cells -> "cells"
let onset : O.condition -> string = function Years -> "years" | Place -> "place" | Images -> "images" | Values -> "values"
  | Dates -> "dates" | Pixels -> "pixels" | Kerala_date -> "kerala"
let mark : O.mark -> int = function Rain -> 1 | Rain_and_fallback -> 2 | Fallback -> 3

(* [print] writes the figures of the files, or their refusal. *)
let show (print : S.answer -> string) (i : S.input) : string =
  let z = region i.covers { name = i.name; outline = i.outline; soil = i.soil; slope = i.slope; bins = i.bins;
    climate = i.climate.name; rain = i.climate.rain; et = i.climate.et } in
  let refused s = Printf.sprintf "{\"refused\":%S}" s in
  match z.answer with
  | Refused Fractions -> refused "cropland: fractions"
  | Refused Other_start -> refused "other start"
  | Refused (No_cropland c) -> refused ("cropland: " ^ cropland c)
  | Refused (No_weather c) -> refused ("weather: " ^ weather c)
  | Refused (Not_seen k) -> refused (Printf.sprintf "not seen: %d" k)
  | Refused Other_rain -> refused "other rain"
  | Refused (No_onset c) -> refused ("onset: " ^ onset c)
  | Refused (No_files (Not c)) -> print (Refused (Not c))
  | Refused (No_files (No_window w)) -> print (Refused (No_window w))
  | Refused (No_files (No_area (_, Beyond r))) -> refused (Printf.sprintf "no area, pole or width: %d" r)
  | Refused (No_files (No_area (_, Size r))) -> refused (Printf.sprintf "no area, size: %d" r)
  | Figures f ->
    let s = print (Figures f.figures) in let x = f.weather in
    let season (s : O.season) = Printf.sprintf "[%d,%d,%d,%d,%d,%d,%d,%d]" s.year s.kerala_day s.day s.week (mark s.mark) s.on
       s.on_dry
      s.dry in
    let yes (l : bool list) = "[" ^ String.concat "," (List.map (fun b -> if b then "1" else "0") l) ^ "]" in
    let marks (m : Certain.marks) = Printf.sprintf "[%s,%s]" (yes m.windows) (yes m.weeks) in
    Printf.sprintf
       "%s,\"onsets\":[%s],\"least_known\":%d,\"crop\":%s,\"cells\":%s,\"week_rain\":%s,\"week_normal\":%s,\"spi\":%s,\
\"spi_known\":%s,\"vci\":%s,\"mai\":%s,\"onset_week\":%s,\"certain\":[%s]}"
      (String.sub s 0 (String.length s - 1)) (String.concat "," (List.map season f.onsets)) f.least_known (numbers f.lists.crop)
      (numbers f.lists.cells) (numbers x.rain) (numbers x.normal) (numbers x.spi) (numbers x.spi_known) (numbers x.vci)
         (numbers x.mai)
      (numbers x.onset) (String.concat "," (List.map marks f.certain))
