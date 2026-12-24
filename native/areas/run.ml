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

let zone earth (t : Raster.t) (region : Geo.region) : Zone.rows * Zone.areas =
  let g = t.grid in
  let spans = Wcs.spans g region in
  let first = ref max_int and last = ref (-1) and west = ref max_int and east = ref 0 in
  Array.iteri (fun r s ->
    List.iter (fun (l, h) ->
      first := min !first r; last := max !last r;
      west := min !west l; east := max !east h) s) spans;
  if !last < 0 then failwith ("no pixel centre in " ^ region.uid);
  let height = !last - !first + 1 and width = !east - !west in
  let line (r : int) : Zone.row =
    let codes = Array.make width 15 in
    List.iter (fun (l, h) ->
      for c = l to h - 1 do
        let v = Char.code t.pixels.[r * g.w + c] in
        codes.(c - !west) <- (if v = 255 then 14 else v)
      done) spans.(r);
    Input.row width (Array.get codes) in
  Input.rows height (fun r -> line (!first + r)),
  Input.areas height (fun r -> Float.to_int (Float.round (earth g (!first + r) *. 1e4)))

let areas (z : Zone.rows) (a : Zone.areas) =
  List.concat_map (fun g ->
    let #{ Kernel.a = x; b = y; c = w } = Input.totals z a g (g + 1) (g + 2) in
    [x; y; w]) [0; 3; 6; 9; 12]

let () =
  match Sys.argv with
  | [|_; earth; dir; boundaries; shape; years; out|] ->
    let earth = match earth with "sphere" -> sphere | "ellipsoid" -> ellipsoid
      | _ -> failwith "sphere or ellipsoid" in
    let _, regions = Geo.read boundaries in
    let regions = Shape.read shape regions in
    Out_channel.with_open_bin out (fun ch ->
      fprintf ch "uid,year%s,missing\n"
        (String.concat "" (List.init 14 (sprintf ",class_%d")));
      List.iter (fun year ->
        let t = Wcs.read (Filename.concat dir (year ^ ".tif")) in
        List.iter (fun (region : Geo.region) ->
          let (z, a) : Zone.rows * Zone.areas = zone earth t region in
          let all = List.filteri (fun g _ -> g < 15) (areas z a) in
          fprintf ch "%s,%s%s\n" region.uid year
            (String.concat "" (List.map (sprintf ",%d") all))) regions)
        (String.split_on_char ',' years))
  | _ -> failwith "expected sphere|ellipsoid RASTERS BOUNDARIES SHAPE YEARS OUT.csv"
