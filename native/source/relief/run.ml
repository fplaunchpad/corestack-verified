(* Terrain and land cover labels of watersheds, from the heights of the land. Reading, the ground areas, the sizes of pixels and
   writing are not proved.

   run labels RASTERS BOUNDARIES SHAPE GRID HEIGHTS SLOPES RINGS CLIP LIMIT CHOICES OUT.csv
   run given RASTERS BOUNDARIES SHAPE GRID MAPS CHOICES OUT.csv
   run cases CENTRES ZONE < CASES

   RASTERS, BOUNDARIES and SHAPE are as in [native/source/terrain/run.ml]. GRID is a raster whose grid the landforms are made on;
   its bytes are not used. HEIGHTS is a line `x y dx dy across down` with the corner of the heights and the size of their raster,
   and then 32-bit numbers, whole centimetres; anything outside -100,000 to 1,000,000 is missing. SLOPES: - to take them from
   the heights, or a raster with a level from 0 to 4 for each pixel of the grid, in the same form with a byte for each pixel.
   RINGS, CLIP and LIMIT are as in [native/landforms/run.ml]. CHOICES are the arguments YEARS CENTRES ZONE TIE DIVISOR EMPTY
   HECTARES WEIGHT of [native/source/terrain/run.ml]. The table has its columns, the limit and three sums for the landforms, and
   how many pixels the zone has: all, with a landform, with 13 (the slope is too near to a limit to tell) and with 14 (no height,
   ring or slope to tell it by). `same_unrounded`: the label would be the same if shares were not rounded, and no more than that.

   `given` gives [Terrain_join] the finished landforms of each watershed: MAPS/UID.map is a line `top left down across` and then a
   byte for each pixel. CASES are those of test.py. *)

(* Writes what is left in the buffer before it closes the file, so that a full disk is an error and no cut file is taken for a whole one. *)
module Out_channel = struct
  include Out_channel
  let with_open_bin path f = with_open_bin path (fun ch -> let r = f ch in flush ch; r)
end

open Printf
open Terrain_spec

let choice name of_ = match List.assoc_opt name of_ with Some v -> v | None -> failwith (name ^ " is not a choice")
let whole name s =
  if s <> "" && String.length s <= 15 && String.for_all (fun c -> '0' <= c && c <= '9') s then int_of_string s
  else failwith (name ^ ": not a whole number: " ^ s)
let words l = List.filter (( <> ) "") (String.split_on_char ' ' (String.trim l))

(* {1 The table} *)

let centres file zone : centres =
  let rows = List.filter_map (fun l -> match words l with [] -> None | name :: rest -> Some (name, rest))
    (In_channel.with_open_bin file In_channel.input_lines) in
  let first, rows = match rows with ("table", h) :: rows -> h, rows | _ -> failwith (file ^ ": no line `table` at the top") in
  let all name = List.filter_map (fun (n, v) ->
    if n = name then Some (Iarray.of_list (List.map (whole file) v)) else None) rows in
  let one name = match all name with [v] -> v | _ -> failwith (file ^ ": one line expected for " ^ name) in
  let names = ["terrain"; "plains"; "slopes"] in
  let count name = string_of_int (List.length (all name)) in
  if first <> ["zone"; zone] @ List.concat_map (fun n -> [n; count n]) names @ ["unit"; "10000"]
    || List.exists (fun (n, _) -> not (List.mem n ("with_plains" :: "with_slopes" :: names))) rows
  then failwith (sprintf "%s: not a table of centres for zone %s" file zone);
  let table name : points = Iarray.of_list (all name) in
  { of_terrain = table "terrain"; of_plains = table "plains"; of_slopes = table "slopes";
    with_plains = one "with_plains"; with_slopes = one "with_slopes" }

let numbers a = String.concat ";" (List.map string_of_int (Iarray.to_list a))
let figures (f : Terrain_labels.figures) =
  sprintf "%d,%d,%d,%b,%d,%d,%s,%s" f.label f.gap f.slack f.safe f.whole f.total (numbers f.parts) (numbers f.shares)
let line (o : Terrain_source.figures) = String.concat "," [figures o.terrain; figures o.plains; figures o.slopes]
let sums (s : Landforms_spec.sums) = String.concat ";" (List.map Bigint.to_string [s.n; s.sum; s.squares])
let pixels (n : Relief_source.counts) = sprintf "%d,%d,%d,%d" n.zone n.formed n.untold n.without
let long (x : Relief_source.figures) =
  let s = x.scale in String.concat "," [line x.labels; string_of_int s.limit.k; sums s.relief;
    sums s.small; sums s.large; pixels x.counts]
let head = String.concat "," (List.concat_map (fun s ->
  List.map (fun c -> s ^ "_" ^ c) ["label"; "gap"; "slack"; "same_unrounded"; "whole"; "total"; "parts"; "shares"])
  ["terrain"; "plains"; "slopes"])

let cover : Terrain_source.refusal -> string = function
  | Numbers -> "numbers" | Years -> "years" | Grids -> "grids" | Bytes -> "bytes" | Centres -> "centres" | Large -> "large"
  | Outline a -> Shared_files.why a | Ground _ -> "ground" | Own_outline a -> "own " ^ Shared_files.why a
  | Own_ground _ -> "own ground" | Unreached _ -> "unreached" | Own_unreached _ -> "own unreached" | Unseen -> "unseen"
let reason : Relief_source.refusal -> string = function
  | Cover r -> cover r | Elevation -> "elevation" | Uneven _ -> "uneven"
  | Slope_grid -> "slope grid" | Slope_bytes -> "slope bytes"
  | Before _ -> "before" | Nowhere _ -> "nowhere" | Wide _ -> "wide" | Unsized _ -> "unsized"

(* {1 Maps} *)

let cells down (across : int -> int) (f : int -> int -> int) : Landforms_spec.grid =
  let none = Landforms_spec.none () in
  let cell v : Landforms_spec.cell = if -20_000_000_000 <= v && v <= 20_000_000_000 then v else none in
  let line r : Landforms_spec.line =
    let l = (Iarray.init : int -> local_ (int -> Landforms_spec.cell) -> Landforms_spec.cell iarray) (across r) (fun i -> cell (f
      r i)) in
    if Iarray.length l <= 40_000 then l else failwith "row too long" in
  let g = (Iarray.init : int -> local_ (int -> Landforms_spec.line) -> Landforms_spec.line iarray) down line in
  if Iarray.length g <= 40_000 then g else failwith "too many rows"

(* The words of the first line, and what comes after it. *)
let headed file =
  let s = In_channel.with_open_bin file In_channel.input_all in let i = String.index s '\n' in
  words (String.sub s 0 i), String.sub s (i + 1) (String.length s - i - 1)
let raster file size = match headed file with
  | [x; y; dx; dy; across; down], bytes ->
    let n v = Shared_files.binary (float_of_string v) in let across = whole file across and down = whole file down in
    if String.length bytes <> size * across * down then failwith (file ^ ": wrong length");
    ({ x = n x; y = n y; dx = n dx; dy = n dy } : Shared_terrain.corner), across, down, bytes,
    List.map float_of_string [y; dx; dy]
  | _ -> failwith (file ^ ": x y dx dy across down expected")

let annulus a b : Landforms.annulus =
  let radius v : Ring.size = if 0 <= v && v <= 100 then v else failwith "a ring has a radius from 0 to 100" in
  let k : Landforms_spec.ring = { inner = radius a; outer = radius b } in
  if k.inner < k.outer then k else failwith "the inner radius has to be smaller"
let limit k : Landforms.limit_rule =
  if k = 0 then Relief else if 300 <= k && k <= 3000 then Fixed k else failwith "a limit is from 300 to 3000"

(* The width and the height of a pixel in millimetres, on the sphere that Earth Engine takes for slopes, for the rows of the
   raster of heights, whose northern side is [y]. *)
let sides down y dx dy : Relief_source.slopes =
  let degree = Float.pi /. 180. *. 6_371_010_000. in
  let list f : Shared_terrain.ground = { first = 0; cells = Input.areas down (fun r ->
    Float.to_int (Float.round (f (y -. (float r +. 0.5) *. dy)))) } in
  Heights { east = list (fun lat -> degree *. dx *. cos (lat *. Float.pi /. 180.)); south = list (fun _ -> degree *. dy) }

(* {1 The watersheds} *)

let choices = function
  | [years; c; z; t; divisor; empty; hectares; weight] ->
    List.map (whole "YEARS") (String.split_on_char ',' years), centres c z,
    { tie = choice t ["lowest", Lowest; "latest", Latest; "nothing", Nothing]; own = choice divisor ["own", true; "both", false];
      empty = choice empty ["count", true; "leave", false]; least = min 4_000_001 (whole "HECTARES" hectares) * 100_000_000 },
    choice weight ["number", true; "area", false]
  | _ -> failwith "YEARS CENTRES ZONE TIE DIVISOR EMPTY HECTARES WEIGHT expected"

(* [one] gets the outline, the three files of land cover, and the ground areas of both grids. *)
let each dir boundaries shape grid years columns out one =
  let covers = List.map (fun y -> let t = Wcs.read (Filename.concat dir (string_of_int y ^ ".tif")) in
    t.grid, Shared_files.file y t) years in
  let own = (Wcs.read grid).grid in let _, regions = Geo.read boundaries in let part = out ^ ".part" in
  Out_channel.with_open_bin part (fun ch ->
    fprintf ch "uid,%s%s\n" head columns;
    List.iter (fun (region : Geo.region) -> match covers with
      | [g, a; _, b; _, c] ->
        let area g = Shared_files.ground Shared_files.ellipsoid g region in
        fprintf ch "%s,%s\n" region.uid (one own region (Shared_files.outline region) (a, b, c) (area g) (area own))
      | _ -> failwith "three years expected") (Shape.read shape regions));
  Sys.rename part out

let stop uid r = failwith (uid ^ ": refused: " ^ r)

let labels dir boundaries shape grid heights slopes forms (years, centres, labels, number) out =
  let high, across, down, b, sizes = raster heights 4 in
  let elevation : Relief_source.elevation =
    { corner = high; cells = cells down (fun _ -> across)
        (fun r i -> Int32.to_int (String.get_int32_le b (4 * (r * across + i)))) } in
  let slopes : Relief_source.slopes = match slopes, sizes with
    | "-", [y; dx; dy] -> sides down y dx dy
    | _ -> let corner, across, down, bytes, _ = raster slopes 1 in
      Levels { year = 0; corner; across; down; bytes } in
  each dir boundaries shape grid years ",limit,relief,small,large,zone,formed,untold,without" out
    (fun own region outline (a, b, c) ground own_ground ->
    match Relief_join.labels { forms; labels; centres }
      { outline; a; b; c; elevation; pixels = Shared_files.corner own; slopes; ground; own_ground; number } with
    | Refused r -> stop region.uid (reason r) | Figures x -> long x)

let map (f : string) down across : Zone.rows =
  Input.rows down (fun r -> let v i = Char.code f.[r * across + i] in Input.row across (fun i -> v i <> 15) v)

let given dir boundaries shape grid maps (years, centres, rule, number) out =
  each dir boundaries shape grid years "" out (fun own region outline (a, b, c) ground own_ground ->
    let file = Filename.concat maps (region.uid ^ ".map") in
    let landforms : Terrain_source.landforms = match headed file with
      | [top; left; down; across], bytes ->
        let down = whole file down and across = whole file across in
        if String.length bytes <> down * across then failwith (file ^ ": wrong length");
        Map { corner = Shared_files.corner own; top = whole file top; left = whole file left; codes = map bytes down across }
      | _ -> failwith (file ^ ": top left down across expected") in
    match Terrain_join.labels rule centres { outline; a; b; c; landforms; ground; own_ground; number } with
    | Refused r -> stop region.uid (cover r) | Figures x -> line x)

let cases centres =
  let open Shared_files.Case in
  each (fun () ->
    let a = int () in let b = int () in let c = int () in let d = int () in let clip = int () = 1 in
    let forms : Landforms.rule = { small = annulus a b; large = annulus c d; clip; limit = limit (int ()) } in
    let tie = List.nth [Lowest; Latest; Nothing] (int ()) in let own = int () = 1 in let empty = int () = 1 in
    let labels = { tie; own; empty; least = int () } in let number = int () = 1 in
    let outline = outline () in let a = file () in let b = file () in let c = file () in
    let elevation : Relief_source.elevation =
      (* Row [short] has one pixel less than the others. *)
      let corner = corner () in let across = int () in let down = int () in let short = int () in
      let l = Array.init (across * down) (fun _ -> int ()) in
      { corner; cells = cells down (fun r -> if r = short then across - 1 else across) (fun r i -> l.(r * across + i)) } in
    let pixels = corner () in
    let slopes : Relief_source.slopes =
      if int () = 0 then Levels (file ()) else begin let east = ground () in Heights { east; south = ground () } end in
    let ground = ground () in let own_ground = Shared_files.Case.ground () in
    print_endline (match Relief_join.labels { forms; labels; centres }
        { outline; a; b; c; elevation; pixels; slopes; ground; own_ground; number } with
      | Refused r -> "refused " ^ reason r | Figures x -> long x))

let () =
  match Array.to_list Sys.argv |> List.tl with
  | ["cases"; c; z] -> cases (centres c z)
  | "labels" :: dir :: boundaries :: shape :: grid :: heights :: slopes :: rings :: clip :: k :: rest when List.length rest = 9 ->
    let r = Array.of_list (List.map (whole "RINGS") (String.split_on_char ',' rings)) in
    if Array.length r <> 4 then failwith "four radii expected";
    let small : Landforms.annulus = annulus r.(0) r.(1) in let large : Landforms.annulus = annulus r.(2) r.(3) in
    let forms : Landforms.rule = { small; large; clip = choice clip ["zone", true; "all", false];
      limit = limit (if k = "relief" then 0 else whole "LIMIT" k) } in
    labels dir boundaries shape grid heights slopes forms (choices (List.filteri (fun i _ -> i < 8) rest)) (List.nth rest 8)
  | "given" :: dir :: boundaries :: shape :: grid :: maps :: rest when List.length rest = 9 ->
    given dir boundaries shape grid maps (choices (List.filteri (fun i _ -> i < 8) rest)) (List.nth rest 8)
  | _ -> failwith "expected cases, labels or given: see the head of run.ml"
