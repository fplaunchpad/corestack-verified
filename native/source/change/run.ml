(* Areas of change of land cover in each watershed, from the files. Reading, the ground areas and writing are not proved.

   run sphere|ellipsoid RASTERS BOUNDARIES SHAPE YEAR,YEAR,YEAR,YEAR,YEAR,YEAR OUT.csv

   run cases < CASES

   RASTERS has a file YEAR.tif for each year. BOUNDARIES gives the names of the watersheds, and SHAPE their corners.
   CASES are those of test.py. *)

(* Writes what is left in the buffer before it closes the file, so that a full disk is an error and no cut file is taken for a whole one. *)
module Out_channel = struct
  include Out_channel
  let with_open_bin path f = with_open_bin path (fun ch -> let r = f ch in flush ch; r)
end

open Printf
open Change_source

let refusal = function
  | Numbers -> "a number cannot be taken"
  | Years -> "each period has three years in a row, and the late one comes after the early one"
  | Grids -> "the grids of the rasters differ" | Bytes -> "a raster has another size than its data"
  | Outline a -> "the outline is " ^ Shared_files.why a | Ground _ -> "a row has no ground area"

let line theme (x : Change_table.table) =
  sprintf "%d%s" theme (String.concat "" (List.map (sprintf ",%d")
    [x.c1; x.c2; x.c3; x.c4; x.c5; x.c6; x.c7; x.c8; x.c9; x.other; x.missing; x.total; x.changed]))

let reason = function
  | Numbers -> "numbers" | Years -> "years" | Grids -> "grids" | Bytes -> "bytes" | Outline a -> Shared_files.why a | Ground _
    -> "ground"

let () =
  match Sys.argv with
  | [|_; "cases"|] ->
    Shared_files.Case.each (fun () ->
      let open Shared_files.Case in
      let outline = outline () in let a = file () in let b = file () in let c = file () in let d = file () in
        let e = file () in let f = file () in
      let s = { outline; a; b; c; d; e; f; ground = ground () } in
      print_endline (match Change_join.change s with
        | Refused r -> "refused " ^ reason r
        | Figures x -> String.concat " " (List.mapi line
          [x.urban; x.farmland; x.trees_lost; x.trees_gained; x.crops; x.shrub])))
  | [|_; earth; dir; boundaries; shape; years; out|] ->
    let earth = match earth with "sphere" -> Shared_files.sphere | "ellipsoid" -> Shared_files.ellipsoid | _ -> failwith
      "sphere or ellipsoid" in
    let files = List.map (fun y -> Shared_files.file (int_of_string y) (Wcs.read (Filename.concat dir (y ^ ".tif"))))
      (String.split_on_char ',' years) in
    let first = Wcs.read (Filename.concat dir (List.hd (String.split_on_char ',' years) ^ ".tif")) in
    let _, regions = Geo.read boundaries in
    let part = out ^ ".part" in
    Out_channel.with_open_bin part (fun ch ->
      fprintf ch "uid,theme,%sother,missing,total,changed\n" (String.concat "" (List.init 9 (fun i -> sprintf "code_%d," (i +
        1))));
      List.iter (fun (region : Geo.region) ->
        match files with
        | [a; b; c; d; e; f] ->
          let s = { outline = Shared_files.outline region; a; b; c; d; e; f;
            ground = Shared_files.ground earth first.grid region } in
          (match Change_join.change s with
           | Refused r -> failwith (region.uid ^ ": refused: " ^ refusal r)
           | Figures x -> List.iteri (fun t x -> fprintf ch "%s,%s\n" region.uid (line t x))
             [x.urban; x.farmland; x.trees_lost; x.trees_gained; x.crops; x.shrub])
        | _ -> failwith "six years expected, three early and three late") (Shape.read shape regions));
    Sys.rename part out
  | _ -> failwith "expected sphere|ellipsoid RASTERS BOUNDARIES SHAPE YEAR,YEAR,YEAR,YEAR,YEAR,YEAR OUT.csv"
