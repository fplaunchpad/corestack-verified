(* Areas of the land classes in each watershed, from the published land cover.

   Reads the raster and the polygons, gives every pixel its code, and hands the
   rows to the proved code. Which pixels belong to a watershed and how large a
   row's pixels are is decided here, outside the proof. *)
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

(* The zone of a region: the pixels whose centre is inside. Those beyond the
   raster have no data. *)
let zone earth (t : Raster.t) (region : Geo.region) : Zone.rows * Zone.areas =
  let g, left, top = around t.grid region in
  let spans = Wcs.spans g region in
  let first = ref max_int and last = ref (-1) and west = ref max_int and east = ref 0 in
  Array.iteri (fun r s ->
    List.iter (fun (l, h) ->
      first := min !first r; last := max !last r;
      west := min !west l; east := max !east h) s) spans;
  let height = if !last < 0 then 0 else !last - !first + 1 and width = max 0 (!east - !west) in
  let value r c =
    let r = r - top and c = c - left in
    if 0 <= r && r < t.grid.h && 0 <= c && c < t.grid.w
    then Char.code t.pixels.[r * t.grid.w + c] else 255 in
  let line (r : int) : Zone.row =
    let inside = Bytes.make width '\000' in
    List.iter (fun (l, h) -> Bytes.fill inside (l - !west) (h - l) '\001') spans.(r);
    Input.row width (fun i -> Bytes.get inside i = '\001') (fun i -> value r (!west + i)) in
  Input.rows height (fun r -> line (!first + r)),
  Input.areas height (fun r -> Float.to_int (Float.round (earth t.grid (!first + r - top) *. 1e4)))

let rec repeated = function a :: (b :: _ as rest) -> a = b || repeated rest | _ -> false

let () =
  match Sys.argv with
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
          let (z, a) : Zone.rows * Zone.areas = zone earth t region in
          let area = Array.make 15 0 in
          let total = Input.iter z a (fun g cm2 -> area.(g) <- cm2) in
          fprintf ch "%s,%s%s,%d\n" region.uid year
            (String.concat "" (List.map (fun g -> sprintf ",%d" area.(g)) codes)) total) regions)
        years);
    Sys.rename part out
  | _ -> failwith "expected sphere|ellipsoid RASTERS BOUNDARIES SHAPE YEARS OUT.csv"
