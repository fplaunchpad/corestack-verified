(* Runs the proved way on the watersheds of a file and prints a line of JSON for each. Not proved. *)
open Printf
open Weather_spec

let numbers l = "[" ^ String.concat "," (List.map string_of_int l) ^ "]"
let all a = numbers (List.init (Iarray.length a) (Iarray.get a))
let condition = function Years -> "years" | Place -> "place" | Reach -> "reach" | Records -> "records" | Land -> "land"
  | Settings -> "settings"
  | Pixels -> "pixels" | Cells -> "cells"

let weather (l : lists) (x : Season_spec.weather) =
  sprintf "\"crop\":%s,\"cells\":%s,\"week_rain\":%s,\"week_normal\":%s,\"spi\":%s,\"spi_known\":%s,\"vci\":%s,\"mai\":%s,\"onset_week\":%s" (all l.crop) (all l.cells)
    (all x.rain) (all x.normal) (all x.spi) (all x.spi_known) (all x.vci) (all x.mai) (all x.onset)
let compared (a : Pixel_spec.compared) = numbers [a.common; a.land_]
let drought (d : Season_join.drought) =
  sprintf "{\"onset\":%d,\"labels\":%s,\"windows\":%s,\"spell\":%d,\"sown\":%d,\"usual\":%d}" d.season.onset (numbers d.labels)
    (numbers d.windows) d.dry_spell d.season.sown d.season.usual
let crops (f : Crops_spec.figures) = numbers [f.sown_area; f.kharif_area; f.crop_area; f.per_sown; f.share; f.per_largest]

let () = Read.each Sys.argv.(1) (fun i ->
  print_endline ("{" ^ (match i.maps with
    | [] -> (match Weather_kernel.run i.weather with Refused c -> sprintf "\"refused\":\"%s\"" (condition c) | Weather (l,
      x) -> weather l x)
    | _ :: _ ->
      (match Classes_kernel.run i with
       | No_weather c -> sprintf "\"refused\":\"%s\"" (condition c)
       | Other_name -> "\"refused\":\"other name\""
       | Other_years -> "\"refused\":\"other years\""
       | No_land Sizes -> "\"refused\":\"sizes\""
       | No_land (Large _) -> "\"refused\":\"large\""
       | Figures f -> sprintf "%s,\"crops\":[%s],\"drought\":[%s],\"compared\":[%s]" (weather f.lists f.weather)
           (String.concat "," (List.map crops f.pixels.crops.figures)) (String.concat ","
             (List.map drought f.pixels.drought))
             (String.concat "," (List.map compared f.pixels.compared)))) ^ "}"))
