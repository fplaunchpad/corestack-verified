(* Terrain and land cover labels of watersheds, from the files. Reading, the ground areas and writing are not proved.

   run labels RASTERS BOUNDARIES SHAPE LANDFORMS YEAR,YEAR,YEAR CENTRES ZONE TIE DIVISOR EMPTY HECTARES WEIGHT OUT.csv
   run cases CENTRES ZONE < CASES

   RASTERS has a file YEAR.tif of land cover for each year, and LANDFORMS is a raster of landforms on a grid of its own.
   BOUNDARIES gives the names of the watersheds, and SHAPE their corners. The other arguments are those of
   [native/terrain/run.ml], and so is the table, with `same_unrounded` for its `safe`: the label would be the same if shares
   were not rounded, and no more than that.
   CASES are those of test.py. *)

(* Writes what is left in the buffer before it closes the file, so that a full disk is an error and no cut file is taken for a whole one. *)
module Out_channel = struct
  include Out_channel
  let with_open_bin path f = with_open_bin path (fun ch -> let r = f ch in flush ch; r)
end

open Printf
open Terrain_spec
open Terrain_labels

let ints l = Iarray.of_list l

let choice name of_ = match List.assoc_opt name of_ with Some v -> v | None -> failwith (name ^ " is not a choice")
let tie name = choice name ["lowest", Lowest; "latest", Latest; "nothing", Nothing]

let whole name s =
  if s <> "" && String.length s <= 15 && String.for_all (fun c -> '0' <= c && c <= '9') s then int_of_string s
  else failwith (name ^ ": not a whole number: " ^ s)

let centres file zone : centres =
  let lines = In_channel.with_open_bin file In_channel.input_lines in
  let rows = List.filter_map (fun l ->
    match List.filter (( <> ) "") (String.split_on_char ' ' (String.trim l)) with
    | [] -> None | name :: rest -> Some (name, rest)) lines in
  let first, rows = match rows with ("table", h) :: rows -> h, rows | _ -> failwith (file ^ ": no line `table` at the top") in
  List.iter (fun (n, _) -> if not (List.mem n ["terrain"; "plains"; "slopes"; "with_plains"; "with_slopes"])
    then failwith (file ^ ": " ^ n)) rows;
  let all name = List.filter_map (fun (n, v) -> if n = name then Some (ints (List.map (whole file) v)) else None) rows in
  let one name = match all name with [v] -> v | _ -> failwith (file ^ ": one line expected for " ^ name) in
  let count name = string_of_int (List.length (all name)) in
  if first <> ["zone"; zone; "terrain"; count "terrain"; "plains"; count "plains"; "slopes"; count "slopes"; "unit"; "10000"]
  then failwith (sprintf "%s: the top says `%s`, and zone %s with %s, %s and %s centres is expected" file
    (String.concat " " first) zone (count "terrain") (count "plains") (count "slopes"));
  let table name : points = Iarray.of_list (all name) in
  { of_terrain = table "terrain"; of_plains = table "plains"; of_slopes = table "slopes";
    with_plains = one "with_plains"; with_slopes = one "with_slopes" }

let numbers a = String.concat ";" (List.map string_of_int (Iarray.to_list a))
let figures (f : figures) =
  sprintf "%d,%d,%d,%b,%d,%d,%s,%s" f.label f.gap f.slack f.safe f.whole f.total (numbers f.parts) (numbers f.shares)
let line (o : Terrain_source.figures) = String.concat "," [figures o.terrain; figures o.plains; figures o.slopes]
let head = String.concat "," (List.concat_map (fun s ->
  List.map (fun c -> s ^ "_" ^ c) ["label"; "gap"; "slack"; "same_unrounded"; "whole"; "total"; "parts";
    "shares"]) ["terrain"; "plains"; "slopes"])


let reason : Terrain_source.refusal -> string = function
  | Numbers -> "numbers" | Years -> "years" | Grids -> "grids" | Bytes -> "bytes" | Centres -> "centres" | Large -> "large"
  | Outline a -> Shared_files.why a | Ground _ -> "ground" | Own_outline a -> "own " ^ Shared_files.why a
  | Own_ground _ -> "own ground" | Unreached _ -> "unreached" | Own_unreached _ -> "own unreached" | Unseen -> "unseen"

let labels dir boundaries shape forms years c rule number out =
  let raster y = Wcs.read (Filename.concat dir (string_of_int y ^ ".tif")) in
  let covers = List.map (fun y -> Shared_files.file y (raster y)) years in
  let own = Wcs.read forms and grid = (raster (List.hd years)).grid in
  let own_file = Shared_files.file 0 own in
  let _, regions = Geo.read boundaries in
  let part = out ^ ".part" in
  Out_channel.with_open_bin part (fun ch ->
    fprintf ch "uid,%s\n" head;
    List.iter (fun (region : Geo.region) ->
      match covers with
      | [a; b; c3] ->
        let s : Terrain_source.source = { outline = Shared_files.outline region; a; b; c = c3; landforms = Raster own_file;
          ground = Shared_files.ground Shared_files.ellipsoid grid region;
          own_ground = Shared_files.ground Shared_files.ellipsoid own.grid region; number } in
        (match Terrain_join.labels rule c s with
         | Refused r -> failwith (region.uid ^ ": refused: " ^ reason r)
         | Figures x -> fprintf ch "%s,%s\n" region.uid (line x))
      | _ -> failwith "three years expected") (Shape.read shape regions));
  Sys.rename part out

let cases c =
  Shared_files.Case.each (fun () ->
    let open Shared_files.Case in
    let tie = List.nth [Lowest; Latest; Nothing] (int ()) in let own = int () = 1 in let empty = int () = 1 in
    let rule = { tie; own; empty; least = int () } in let number = int () = 1 in
    let outline = outline () in let a = file () in let b = file () in let c3 = file () in
    (* The landforms as a raster, or as a map that begins in a row and column of its grid. *)
    let landforms : Terrain_source.landforms =
      if int () = 0 then Raster (file ())
      else begin
        let top = int () in let left = int () in let f = file () in
        Map { corner = f.corner; top; left; codes =
          Input.rows f.down (fun r -> let at i = Char.code f.bytes.[r * f.across + i] in
            Input.row f.across (fun i -> at i <> 15) at) }
      end in
    let ground = ground () in
    let own_ground = Shared_files.Case.ground () in
    print_endline (match Terrain_join.labels rule c { outline; a; b; c = c3; landforms; ground; own_ground; number } with
      | Refused r -> "refused " ^ reason r | Figures x -> line x))

let () =
  match Sys.argv with
  | [|_; "cases"; c; z|] -> cases (centres c z)
  | [|_; "labels"; dir; boundaries; shape; forms; years; c; z; t; divisor; empty; hectares; weight; out|] ->
    let rule = { tie = tie t; own = choice divisor ["own", true; "both", false];
      empty = choice empty ["count", true; "leave", false]; least = min 4_000_001 (whole "HECTARES" hectares) * 100_000_000 } in
    labels dir boundaries shape forms (List.map (whole "YEARS") (String.split_on_char ',' years)) (centres c z) rule
      (choice weight ["number", true; "area", false]) out
  | _ -> failwith "expected cases CENTRES ZONE, or labels with 13 arguments: see the head of run.ml"
