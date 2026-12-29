(* Runs the proved way on files. Not proved: reading the files, taking binary numbers apart, the
   ground area of a pixel, and writing.

   run figures RASTERS WATERSHEDS LAYER YEARS SOURCES INPUTS WORKERS OUT [json]
   run cases FILE        made-up input, for the tests

   RASTERS has a GeoTIFF for each year. The corners are those of the shapefile LAYER, or with json
   those of WATERSHEDS. SOURCES.json is written by prepare.py, and INPUTS is the folder of
   reference/inputs. The watersheds of LAYER and those of INPUTS are both taken in the order of
   their names, and the proved code refuses a pair with two names. *)

(* Writes what is left in the buffer before it closes the file, so that a full disk is an error and no cut file is taken for a whole one. *)
module Out_channel = struct
  include Out_channel
  let with_open_bin path f = with_open_bin path (fun ch -> let r = f ch in flush ch; r)
end

open Printf
open Stages
open Shared_whole
open Source_spec

let ints n f = (Iarray.init : int -> local_ (int -> int) -> int iarray) n f

(* {1 Numbers} *)

(* The number m * 2^e that a file has for [x]. *)
let binary x =
  let f, k = Float.frexp x in
  let rec strip m e = if m <> 0 && m land 1 = 0 then strip (m asr 1) (e + 1) else m, e in
  let m, e = strip (Float.to_int (Float.ldexp f 53)) (k - 53) in
  if Float.ldexp (Float.of_int m) e <> x then failwith "a number was not taken apart exactly";
  Binary (m, if m = 0 then 0 else e)

(* The decimal number that was read as [x]: one of at most 15 digits is the shortest that gives [x]. *)
let decimal x =
  let s = sprintf "%.15g" x in
  if float_of_string s <> x || String.contains s 'e' then failwith (sprintf "%h is not a decimal of 15 digits" x);
  match String.index_opt s '.' with
  | None -> Fraction (int_of_string s, 1)
  | Some i ->
    let rest = String.sub s (i + 1) (String.length s - i - 1) in
    let rec ten k = if k = 0 then 1 else 10 * ten (k - 1) in
    let n = int_of_string (String.sub s 0 i ^ rest) in Fraction (n, ten (String.length rest))

let number : Yojson.Safe.t -> number = function
  | `Float x -> binary x
  | `Int n -> Fraction (n, 1)
  | `String s -> Scanf.sscanf s "%d/%d%!" (fun n d -> Fraction (n, d))
  | _ -> failwith "a number expected"

(* {1 JSON} *)

let get k = function `Assoc l -> (try List.assoc k l with Not_found -> failwith (k ^ " is missing")) | _ -> failwith
  (k ^ ": an object expected")
let int = function `Int i -> i | _ -> failwith "a whole number expected"
let text = function `String s -> s | _ -> failwith "a text expected"
let list f = function `List l -> List.map f l | _ -> failwith "a list expected"
let whole_numbers j = Iarray.of_list (list int j)
let frame j : frame = match list number (get "frame" j) with [left; top; wide; high] -> { left; top; wide;
  high } | _ -> failwith "a frame has four numbers"
let bins j : bins = { starts = whole_numbers (get "starts" j); middles = whole_numbers (get "middles" j) }

(* {1 Files} *)

let read_ints file =
  let s = In_channel.with_open_bin file In_channel.input_all in
  Array.init (String.length s / 4) (fun i -> Int32.to_int (String.get_int32_le s (4 * i)))

let sheet dir j : sheet =
  let across = int (get "across" j) in let v = read_ints (Filename.concat dir (text (get "file" j))) in
  { frame = frame j; row = int (get "row" j); col = int (get "col" j); across;
    cells = Iarray.of_list (List.init (int (get "down" j)) (fun r -> ints across (fun c -> v.(r * across + c)))) }

(* The climate of watershed [i]. *)
let climates dir years : climate array =
  let names = Array.of_list (list text (get "watersheds" (Yojson.Safe.from_file (Filename.concat dir "manifest.json")))) in
  let zones = Array.length names in let read name = read_ints (Filename.concat dir (name ^ ".bin")) in
  let season name per = let v = read name in
    if Array.length v <> years * per * zones then failwith (name ^ " has another size");
    fun i -> ints (years * per) (fun k -> v.(k * zones + i)) in
  let days name = let v = read name in let n = Array.length v / zones in
    if n * zones <> Array.length v then failwith (name ^ " has another size"); fun i -> ints n (fun d -> v.(i * n + d)) in
  let wr = season "week_rain" 52 and wn = season "week_normal" 52 and spi = season "spi" 22 and known = season "spi_known" 22
  and vci = season "vci" 22 and mai = season "mai" 22 and onset = season "onset_week" 1 and rain = days "rain_day" and et =
    days "et_fortnight" in
  Array.mapi (fun i name -> { name; rain = rain i; et = et i; weather = ({ rain = wr i; normal = wn i; spi = spi i; spi_known =
    known i; vci = vci i;
    mai = mai i; onset = onset i } : Season_spec.weather) }) names

let rad v = v *. (Float.pi /. 180.)

(* Ground area of a pixel of row [r] in square centimetres, as in areas/run.ml. *)
let ground_of (g : Raster.grid) r =
  let b = 6356752.314245179 and e = 0.0818191908426215 in
  let q lat = let s = sin (rad lat) in b *. b /. 2. *. (s /. (1. -. e *. e *. s *. s) +. Float.atanh (e *. s) /. e) in
  let lat = g.y -. float r *. g.dy in
  Float.to_int (Float.round (rad g.dx *. abs_float (q lat -. q (lat -. g.dy)) *. 1e4))

(* {1 Writing} *)

let numbers f l = "[" ^ String.concat "," (List.map f l) ^ "]"
let i = string_of_int

let condition = function Names -> "names" | Numbers -> "numbers" | Years -> "years" | Frames -> "frames" | Bytes -> "bytes" |
  Cells -> "cells" | Bins -> "bins"
let refusal : refusal -> string = function
  | Not c -> condition c | No_area (_, r) -> sprintf "no area %d" r
  | No_window a -> (match a with Too_wide _ -> "too wide" | Too_high _ -> "too high" | Too_far _ -> "too far" | Outline _ ->
    "a window")

let why_dry : no_dry option -> string = function None -> "" | Some Weather -> "weather" | Some (Zone j) -> sprintf "zone %d" j
let why_water : no_water option -> string = function
  | None -> "" | Some Days -> "days" | Some Rain -> "rain" | Some Evaporation -> "evaporation"
    | Some (No_soil (r, c)) -> sprintf "soil %d %d" r c
  | Some (No_slope (r, c)) -> sprintf "slope %d %d" r c | Some (Land j) -> sprintf "land %d" j | Some (Kinds _) -> "kinds"

let print_dry why = function
  | None -> sprintf "\"ok\":false,\"why\":%S" (why_dry why)
  | Some d ->
    let figures (f : Crops_spec.figures) = numbers i [f.sown_area; f.kharif_area; f.crop_area; f.per_sown; f.share;
      f.per_largest] in
    let year (y : Crops_spec.good) = let y : Crops_spec.year = y in numbers i [y.kharif; y.other; y.double; y.triple; y.gap;
      y.zone] in
    (* The area sown and the usual area, both 8 times, the common land and all land. *)
    let compared (d : Season_join.drought) (a : Pixel_spec.compared) = numbers i [d.season.sown; d.season.usual; a.common; a.land_] in
    let drought (d : Season_join.drought) = sprintf "{\"onset\":%d,\"labels\":%s,\"windows\":%s,\"spell\":%d}"
      d.season.onset (numbers i d.labels) (numbers i d.windows) d.dry_spell in
    sprintf "\"ok\":true,\"years\":%s,\"crops\":%s,\"drought\":%s,\"compared\":%s" (numbers year d.years)
      (numbers figures d.crops) (numbers drought d.drought) (numbers Fun.id (List.map2 compared d.drought d.compared))

let print_water name why = function
  | None -> sprintf ",\"%s\":{\"ok\":false,\"why\":%S}" name (why_water why)
  | Some w ->
    let period (p : Balance_spec.period) = numbers i [p.first; p.days; p.rain; p.runoff; p.et; Bool.to_int p.known; p.change;
      Bool.to_int p.storage_known; p.storage] in
    sprintf ",\"%s\":{\"ok\":true,\"no_data\":%s,\"daily\":%s,\"balance\":%s}" name (numbers i w.no_data)
      (numbers i (Iarray.to_list w.runoff)) (numbers period w.periods)

let print = function
  | Refused f -> sprintf "{\"refused\":\"%s\"}" (refusal f)
  | Figures f -> sprintf "{\"extent\":%s,%s%s%s}" (numbers i [f.extent.row; f.extent.col; f.extent.height; f.extent.width])
      (print_dry f.no_dry f.dry) (print_water "on" f.no_water f.on) (print_water "off" f.no_water f.off)

(* [f] of every place below [n], in processes that take one place after the other from a pipe. *)
let parallel workers n (f : int -> string) : string array =
  let take, give = Unix.pipe () in
  let worker _ =
    let file = Filename.temp_file "source" ".bin" in
    match Unix.fork () with
    | 0 ->
      Unix.close give;
      let b = Bytes.create 4 in
      let rec work done_ = if Unix.read take b 0 4 = 4 then let i = Int32.to_int (Bytes.get_int32_le b 0) in
        work ((i, f i) :: done_) else done_ in
      let answers = work [] in
      Out_channel.with_open_bin file (fun oc -> Marshal.to_channel oc answers []); Unix._exit 0
    | pid -> pid, file in
  let all = List.init workers worker in
  Unix.close take;
  let b = Bytes.create 4 in
  for i = 0 to n - 1 do Bytes.set_int32_le b 0 (Int32.of_int i); ignore (Unix.write give b 0 4) done;
  Unix.close give;
  let ends = List.map (fun (pid, file) -> snd (Unix.waitpid [] pid), file) all in
  let out = Array.make n "" in
  List.iter (fun (e, file) ->
    if e <> Unix.WEXITED 0 then failwith "a worker stopped";
    let answers : (int * string) list = In_channel.with_open_bin file Marshal.from_channel in
    Sys.remove file; List.iter (fun (i, o) -> out.(i) <- o) answers) ends;
  out

(* {1 Commands} *)

let figures dir boundaries shape years sources inputs workers out json =
  let t0 = Unix.gettimeofday () in
  let _, regions = Geo.read boundaries in
  let regions = Array.of_list (if json then regions else Shape.read shape regions) in
  Array.sort (fun (a : Geo.region) (b : Geo.region) -> compare a.uid b.uid) regions;
  let number = if json then decimal else fun x -> binary x in
  let frame (g : Raster.grid) : frame = { left = binary g.x; top = binary g.y; wide = binary g.dx; high = binary g.dy } in
  let covers = List.map (fun y ->
    let t : Raster.t = Wcs.read (Filename.concat dir (y ^ ".tif")) in
    t.grid, { year = int_of_string y; frame = frame t.grid; raster = { across = t.grid.w; down = t.grid.h; bytes =
      t.pixels } }) years in
  let g = fst (List.hd covers) in let covers = List.map snd covers in
  let ground : ground = { frame = frame g; first = 0; cm2 = ints g.h (ground_of g) } in
  let s = Yojson.Safe.from_file sources in let folder = Filename.dirname sources in
  let soil = sheet folder (get "soil" s) in let slope = sheet folder (get "slope" s) in let bins = bins s in
  let climates = climates inputs (List.length years) in
  let n = Array.length regions in
  if n <> Array.length climates then failwith "the layer and the inputs have other watersheds";
  let one i =
    let r = regions.(i) in let points f a = List.map f (Array.to_list a) in
    let outline = points (points (points (fun (p : float array) -> number p.(0), number p.(1)))) r.polygons in
    print (Source_kernel.run { name = r.uid; outline; covers; soil; slope; bins; ground; climate = climates.(i) }) in
  printf "files read in %.2f s\n%!" (Unix.gettimeofday () -. t0); let t0 = Unix.gettimeofday () in
  let answers = parallel workers n one in
  printf "%d workers: %d watersheds in %.2f s\n" workers n (Unix.gettimeofday () -. t0);
  Out_channel.with_open_bin out (fun oc ->
    output_string oc ("{" ^ String.concat ",\n" (List.mapi (fun i a -> sprintf "%S:%s" regions.(i).uid a)
      (Array.to_list answers)) ^ "}"))

let case (j : Yojson.Safe.t) : input =
  let sheet j : sheet = { frame = frame j; row = int (get "row" j); col = int (get "col" j); across = int (get "across" j);
    cells = Iarray.of_list (list whole_numbers (get "cells" j)) } in
  let cover j : cover = { year = int (get "year" j); frame = frame j; raster = { across = int (get "across" j); down =
    int (get "down" j);
    bytes = String.of_seq (Seq.map Char.chr (List.to_seq (list int (get "bytes" j)))) } } in
  let point j = match list number j with [x; y] -> x, y | _ -> failwith "a point has two numbers" in
  let g = get "ground" j in let c = get "climate" j in let w = get "weather" c in let part k = whole_numbers (get k w) in
  { name = text (get "name" j); outline = list (list (list point)) (get "outline" j); covers = list cover (get "covers" j);
    soil = sheet (get "soil" j); slope = sheet (get "slope" j); bins = bins j;
    ground = { frame = frame g; first = int (get "first" g); cm2 = whole_numbers (get "cm2" g) };
    climate = { name = text (get "name" c); rain = whole_numbers (get "rain" c); et = whole_numbers (get "et" c);
      weather = { rain = part "rain"; normal = part "normal"; spi = part "spi"; spi_known = part "spi_known"; vci = part "vci";
        mai = part "mai"; onset = part "onset" } } }

let () =
  match List.tl (Array.to_list Sys.argv) with
  | "figures" :: dir :: b :: s :: years :: sources :: inputs :: workers :: out :: json when json = [] || json = ["json"] ->
    figures dir b s (String.split_on_char ',' years) sources inputs (int_of_string workers) out (json <> [])
  | [ "cases"; file ] -> List.iter print_endline (list (fun j -> print (Source_kernel.run (case j))) (Yojson.Safe.from_file file))
  | _ -> failwith "expected figures or cases"
