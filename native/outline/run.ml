(* Runs the proved code on files. Not proved: reading the files, taking binary numbers
   apart, the ground area of a pixel, and writing.

   run clip  RASTERS WATERSHEDS LAYER YEARS OUT [json]   pixels, in the format of class-areas clip
   run areas RASTERS WATERSHEDS LAYER YEARS OUT [json]   areas on the ellipsoid, as class-areas
   run cases FILE                                        made-up outlines, for the tests

   The corners are those of the shapefile LAYER, or with json those of WATERSHEDS. *)

(* Writes what is left in the buffer before it closes the file, so that a full disk is an error and no cut file is taken for a whole one. *)
module Out_channel = struct
  include Out_channel
  let with_open_bin path f = with_open_bin path (fun ch -> let r = f ch in flush ch; r)
end

open Printf
open Outline_answer

(* {1 Numbers} *)

(* m * 2^(e - half), with x = m * 2^e. *)
let binary ?(half = 0) x =
  let f, k = Float.frexp x in
  let rec strip m e = if m <> 0 && m land 1 = 0 then strip (m asr 1) (e + 1) else m, e in
  let m, e = strip (Float.to_int (Float.ldexp f 53)) (k - 53) in
  if Float.ldexp (Float.of_int m) e <> x then failwith "a number was not taken apart exactly";
  match Outline_exact.of_binary m (if m = 0 then 0 else e - half) with
  | Some v -> v | None -> failwith (sprintf "%h is not a multiple of the unit" x)

(* The decimal number of the file. A decimal of at most 15 digits is the shortest one that
   gives the binary number that was read. *)
let decimal x =
  let s = sprintf "%.15g" x in
  if float_of_string s <> x then failwith (sprintf "%h is not a decimal of 15 digits" x);
  let n, k = match String.index_opt s '.' with
    | None -> int_of_string s, 0
    | Some i -> int_of_string (String.sub s 0 i ^ String.sub s (i + 1) (String.length s - i - 1)), String.length s - i - 1 in
  match Outline_exact.of_decimal n k with
  | Some v -> v | None -> failwith (s ^ " is not a multiple of the unit")

let positive v : Outline_spec.positive = if Bigint.( > ) v 0Z then v else failwith "a pixel has no size"

let grid west north dx dy : Outline_spec.grid =
  { west = binary west; north = binary north;
    half_width = positive (binary ~half:1 dx); half_height = positive (binary ~half:1 dy) }

let region number polygons : Outline_spec.region =
  let list f a = List.map f (Array.to_list a) in
  list (list (list (fun (p : float array) : Outline_spec.point -> { x = number p.(0); y = number p.(1) }))) polygons

(* {1 Answers} *)

let why = function
  | Outline _ -> "" | Too_wide _ -> "too wide" | Too_high _ -> "too high" | Too_far _ -> "too far"

(* {1 Watersheds} *)

type window = { uid : string; region : Outline_spec.region;
                map : Outline_map.whole_raster -> Zone.rows; row : int; col : int; width : int; ground : int array }

let rad v = v *. (Float.pi /. 180.)

(* Ground area of a pixel of row [r] in square centimetres, as in areas/run.ml. *)
let ground (g : Raster.grid) r =
  let b = 6356752.314245179 and e = 0.0818191908426215 in
  let q lat =
    let s = sin (rad lat) in
    b *. b /. 2. *. (s /. (1. -. e *. e *. s *. s) +. Float.atanh (e *. s) /. e) in
  let lat = g.y -. float r *. g.dy in
  Float.to_int (Float.round (rad g.dx *. abs_float (q lat -. q (lat -. g.dy)) *. 1e4))

let window (t : Raster.grid) number (region_ : Geo.region) : window =
  let g = grid t.x t.y t.dx t.dy in
  let region = region number region_.polygons in
  let a = Outline_kernel.outline g region in
  match a with
  | Outline w ->
    ghost_ (Outline_answer.right_def g region a);
    { uid = region_.uid; region; map = (fun raster -> Outline_map.map g region raster w);
      row = w.row; col = w.col; width = w.width;
      ground = Array.init w.height (fun i -> ground t (w.row + i)) }
  | a -> failwith (region_.uid ^ " is " ^ why a)

let raster (t : Raster.t) : Outline_map.whole_raster =
  match Outline_map.raster t.grid.w t.grid.h t.pixels with
  | Some r -> r | None -> failwith "a raster has another size than its data"

let watersheds dir boundaries shape years json =
  let _, regions = Geo.read boundaries in
  let regions = if json then regions else Shape.read shape regions in
  let rasters = List.map (fun y -> Wcs.read (Filename.concat dir (y ^ ".tif"))) years in
  let g = (List.hd rasters).grid in
  if List.exists (fun (t : Raster.t) -> t.grid <> g) rasters then failwith "the grids differ";
  let t0 = Sys.time () in
  let ws = List.map (window g (if json then decimal else fun x -> binary x)) regions in
  eprintf "outlines of %d watersheds: %.2f s\n" (List.length ws) (Sys.time () -. t0);
  g, List.map raster rasters, ws

let clip dir boundaries shape years out json =
  let g, rasters, ws = watersheds dir boundaries shape years json in
  let time = ref 0. in
  Out_channel.with_open_bin (out ^ ".bin") (fun bin ->
    Out_channel.with_open_bin (out ^ ".json") (fun ch ->
      fprintf ch "{\"x\":%.17g,\"y\":%.17g,\"dx\":%.17g,\"dy\":%.17g,\"w\":%d,\"h\":%d,\"years\":[%s],\"windows\":["
        g.x g.y g.dx g.dy g.w g.h (String.concat "," years);
      List.iteri (fun i w ->
        let start = Out_channel.pos bin in
        List.iter (fun t ->
          let t0 = Sys.time () in
          let z = w.map t in
          time := !time +. Sys.time () -. t0;
          let b = Buffer.create 65536 in
          Iarray.iter (fun row -> Iarray.iter (fun (v : Zone.code) ->
            Buffer.add_uint8 b (match (v : int) with 15 -> 254 | 14 -> 255 | v -> v)) (row : Zone.row :> Zone.code iarray)) (z : Zone.rows :> Zone.row iarray);
          Buffer.output_buffer bin b) rasters;
        fprintf ch "%s{\"uid\":%S,\"row\":%d,\"col\":%d,\"width\":%d,\"at\":%Ld,\"ground\":[%s]}"
          (if i = 0 then "" else ",") w.uid w.row w.col w.width start
          (String.concat "," (Array.to_list (Array.map string_of_int w.ground)))) ws;
      fprintf ch "]}\n"));
  eprintf "maps of %d years: %.2f s\n" (List.length years) !time

let areas dir boundaries shape years out json =
  let _, rasters, ws = watersheds dir boundaries shape years json in
  let part = out ^ ".part" in
  Out_channel.with_open_bin part (fun ch ->
    let codes = List.init 14 (fun i -> i + 1) in
    fprintf ch "uid,year%s,total\n" (String.concat "" (List.map (fun g ->
      if g = 14 then ",missing" else sprintf ",class_%d" g) codes));
    List.iter2 (fun year t ->
      List.iter (fun w ->
        let area = Array.make 15 0 in
        let ground = Input.areas (Array.length w.ground) (fun r -> w.ground.(r)) in
        let total = Input.iter (w.map t) ground (fun g cm2 -> area.(g) <- cm2) in
        fprintf ch "%s,%s%s,%d\n" w.uid year
          (String.concat "" (List.map (fun g -> sprintf ",%d" area.(g)) codes)) total) ws) years rasters);
  Sys.rename part out

(* {1 Made-up outlines}  A JSON list of [west, north, dx, dy, polygons], in binary numbers.
   Each answer is a line: the reason for a refusal, or row, column and width and then the
   rows, 1 for a pixel that belongs to the outline. *)

let cases file =
  let number = function `Float f -> f | `Int i -> float i | _ -> failwith "a number expected" in
  let list f = function `List l -> List.map f l | _ -> failwith "a list expected" in
  let array f j = Array.of_list (list f j) in
  List.iter (function
    | `List [w; n; dx; dy; polygons] ->
      let g = grid (number w) (number n) (number dx) (number dy) in
      let region = region (fun x -> binary x) (array (array (array (array number))) polygons) in
      (match Outline_kernel.outline g region with
       | Outline w ->
         let row s = String.init w.width (fun c -> if member s (w.col + c) then '1' else '0') in
         printf "%d %d %d %s\n" w.row w.col w.width
           (String.concat " " (List.map row w.rows))
       | a -> print_endline (why a))
    | _ -> failwith "a case has five parts") (list Fun.id (Yojson.Safe.from_file file))

let () =
  let split = String.split_on_char ',' in
  match Array.to_list Sys.argv |> List.tl with
  | [ "clip"; dir; b; s; years; out ] -> clip dir b s (split years) out false
  | [ "clip"; dir; b; s; years; out; "json" ] -> clip dir b s (split years) out true
  | [ "areas"; dir; b; s; years; out ] -> areas dir b s (split years) out false
  | [ "areas"; dir; b; s; years; out; "json" ] -> areas dir b s (split years) out true
  | [ "cases"; file ] -> cases file
  | _ -> failwith "expected clip, areas or cases"
