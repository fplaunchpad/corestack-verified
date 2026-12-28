(* Areas of the land classes in each watershed, from the published land cover.

   Reads the raster and the polygons, gives every pixel its code, and hands the
   rows to the proved code. Which pixels belong to a watershed and how large a
   row's pixels are is decided here, outside the proof. *)

(* Writes what is left in the buffer before it closes the file, so that a full disk is an error and no cut file is taken for a whole one. *)
module Out_channel = struct
  include Out_channel
  let with_open_bin path f = with_open_bin path (fun ch -> let r = f ch in flush ch; r)
end

open Printf

(* Ground area of the pixels of a row, in square metres. *)
let rad v = v *. (Float.pi /. 180.)

(* On the sphere that the CoRE Stack local pipeline uses. *)
let sphere (g : Raster.grid) r =
  let lat = g.y -. float r *. g.dy in
  6378137. ** 2. *. rad g.dx *. abs_float (sin (rad lat) -. sin (rad (lat -. g.dy)))

(* On the WGS 84 ellipsoid, from the area between the equator and a latitude. *)
let ellipsoid (g : Raster.grid) r =
  let b = 6356752.314245179 and e = 0.0818191908426215 in
  let q lat =
    let s = sin (rad lat) in
    b *. b /. 2. *. (s /. (1. -. e *. e *. s *. s) +. Float.atanh (e *. s) /. e) in
  let lat = g.y -. float r *. g.dy in
  rad g.dx *. abs_float (q lat -. q (lat -. g.dy))

(* The smallest grid with the same pixels that covers the raster and the region.
   Returns it with the position of the raster's first column and row. *)
let around (g : Raster.grid) (region : Geo.region) =
  let west = ref 0 and east = ref g.w and north = ref 0 and south = ref g.h in
  Array.iter (Array.iter (Array.iter (fun (p : float array) ->
    let c = (p.(0) -. g.x) /. g.dx and r = (g.y -. p.(1)) /. g.dy in
    if not (abs_float c < 1e6 && abs_float r < 1e6) then
      failwith (region.uid ^ " is far from the raster");
    west := min !west (Float.to_int (floor c)); east := max !east (Float.to_int (ceil c));
    north := min !north (Float.to_int (floor r)); south := max !south (Float.to_int (ceil r)))))
    region.polygons;
  { g with x = g.x +. float !west *. g.dx; y = g.y -. float !north *. g.dy;
    w = !east - !west; h = !south - !north }, - !west, - !north

(* The pixels around a region: a window with its position in the raster, the
   ground area of each row in square centimetres, and the value of each pixel.
   Those beyond the raster have no data (255). Those whose centre is not in the
   region are outside. *)
type window = { row : int; col : int; width : int; ground : int array;
                inside : Bytes.t array; value : int -> int -> int }

let window earth (t : Raster.t) (region : Geo.region) : window =
  let g, left, top = around t.grid region in
  let spans = Wcs.spans g region in
  let first = ref max_int and last = ref (-1) and west = ref max_int and east = ref 0 in
  Array.iteri (fun r s ->
    List.iter (fun (l, h) ->
      first := min !first r; last := max !last r;
      west := min !west l; east := max !east h) s) spans;
  let height = if !last < 0 then 0 else !last - !first + 1 and width = max 0 (!east - !west) in
  let value r c =
    let r = !first + r - top and c = !west + c - left in
    if 0 <= r && r < t.grid.h && 0 <= c && c < t.grid.w
    then Char.code t.pixels.[r * t.grid.w + c] else 255 in
  let inside = Array.init height (fun r ->
    let line = Bytes.make width '\000' in
    List.iter (fun (l, h) -> Bytes.fill line (l - !west) (h - l) '\001') spans.(!first + r);
    line) in
  { row = !first - top; col = !west - left; width; inside; value;
    ground = Array.init height (fun r ->
      Float.to_int (Float.round (earth t.grid (!first + r - top) *. 1e4))) }

let zone (w : window) : Zone.rows * Zone.areas =
  let height = Array.length w.ground in
  Input.rows height (fun r ->
    Input.row w.width (fun c -> Bytes.get w.inside.(r) c = '\001') (fun c -> w.value r c)),
  Input.areas height (fun r -> w.ground.(r))

(* Writes the windows for the browser: OUT.bin has a byte for each pixel, row by
   row, year after year, watershed after watershed, with 254 outside. OUT.json
   says where each window is. *)
let clip dir regions years out =
  let rasters = List.map (fun y -> Wcs.read (Filename.concat dir (y ^ ".tif"))) years in
  let g = (List.hd rasters).grid in
  if List.exists (fun (t : Raster.t) -> t.grid <> g) rasters then failwith "the grids differ";
  Out_channel.with_open_bin (out ^ ".bin") (fun bin ->
    Out_channel.with_open_bin (out ^ ".json") (fun ch ->
      fprintf ch "{\"x\":%.17g,\"y\":%.17g,\"dx\":%.17g,\"dy\":%.17g,\"w\":%d,\"h\":%d,\"years\":[%s],\"windows\":["
        g.x g.y g.dx g.dy g.w g.h (String.concat "," years);
      List.iteri (fun i (region : Geo.region) ->
        let start = Out_channel.pos bin in
        let ws = List.map (fun t -> window ellipsoid t region) rasters in
        List.iter (fun w ->
          Array.iteri (fun r line -> Bytes.iteri (fun c m ->
            output_byte bin (if m = '\001' then w.value r c else 254)) line) w.inside) ws;
        let w = List.hd ws in
        fprintf ch "%s{\"uid\":%S,\"row\":%d,\"col\":%d,\"width\":%d,\"at\":%Ld,\"ground\":[%s]}"
          (if i = 0 then "" else ",") region.uid w.row w.col w.width start
          (String.concat "," (Array.to_list (Array.map string_of_int w.ground)))) regions;
      fprintf ch "]}\n"))

let rec repeated = function a :: (b :: _ as rest) -> a = b || repeated rest | _ -> false

let () =
  match Sys.argv with
  | [|_; "clip"; dir; boundaries; shape; years; out|] ->
    let _, regions = Geo.read boundaries in
    clip dir (Shape.read shape regions) (String.split_on_char ',' years) out
  | [|_; earth; dir; boundaries; shape; years; out|] ->
    let earth = match earth with "sphere" -> sphere | "ellipsoid" -> ellipsoid
      | _ -> failwith "sphere or ellipsoid" in
    let years = String.split_on_char ',' years in
    if repeated (List.sort compare years) then failwith "a year is given twice";
    let _, regions = Geo.read boundaries in
    let regions = Shape.read shape regions in
    let part = out ^ ".part" in
    Out_channel.with_open_bin part (fun ch ->
      let codes = List.init 14 (fun i -> i + 1) in
      fprintf ch "uid,year%s,total\n" (String.concat "" (List.map (fun g ->
        if g = 14 then ",missing" else sprintf ",class_%d" g) codes));
      List.iter (fun year ->
        let t = Wcs.read (Filename.concat dir (year ^ ".tif")) in
        List.iter (fun (region : Geo.region) ->
          let (z, a) : Zone.rows * Zone.areas = zone (window earth t region) in
          let area = Array.make 15 0 in
          let total = Input.iter z a (fun g cm2 -> area.(g) <- cm2) in
          fprintf ch "%s,%s%s,%d\n" region.uid year
            (String.concat "" (List.map (fun g -> sprintf ",%d" area.(g)) codes)) total) regions)
        years);
    Sys.rename part out
  | _ -> failwith "expected sphere|ellipsoid|clip RASTERS BOUNDARIES SHAPE YEARS OUT.csv"
