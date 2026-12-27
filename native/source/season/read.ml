(* Reads records and watersheds from a file. Not proved. The format is the one of data.py: 32-bit numbers, and 64-bit ones
   for coordinates and areas. *)
open Weather_spec

let data = ref ""
let at = ref 0
let int () = let v = Int32.to_int (String.get_int32_le !data !at) in at := !at + 4; v
let long () = let v = Int64.to_int (String.get_int64_le !data !at) in at := !at + 8; v
let many n f = List.init n (fun _ -> f ())
let array l : int iarray = (Iarray.of_list : int list -> int iarray) l
let ints () = let n = int () in array (many n int)
let images () : int iarray iarray = let n = int () in (Iarray.of_list : int iarray list -> int iarray iarray) (many n ints)
let part () : Cells_spec.part = let row = int () in let col = int () in let down = int () in let across = int () in { row; col;
  down; across }

(* Metres and 10^-15 m. *)
let place () = let m = long () in let f = long () in Bigint.(of_int m * 1000000000000000Z + of_int f)

(* The number m * 2^e degrees in units, as [Outline_exact] proves. *)
let coordinate () =
  let m = long () in let e = int () in
  match Areas.Outline_exact.of_binary m e with Some v -> v | None -> failwith "a coordinate is no whole number of units"
let corner () : Areas.Outline_spec.point = let x = coordinate () in let y = coordinate () in { x; y }

type record = { grid : Areas.Outline_spec.grid; images : Cells_spec.part; rain_part : Cells_spec.part; cropland : int iarray;
  first_green : int; ndvi : int iarray iarray;
  ndwi : int iarray iarray; clear : int iarray iarray; first_water : int; et : int iarray iarray; pet : int iarray iarray;
    first_rain : int; rain : int iarray iarray;
  cloudy_years : bool; least : int }

let record () =
  let west = place () in let north = place () in let half_width = place () in let half_height = place () in
  let size (v : Bigint.t) : Areas.Outline_spec.positive = if Bigint.( > ) v 0Z then v else failwith "a pixel without a size" in
  let grid : Areas.Outline_spec.grid = { west; north; half_width = size half_width; half_height = size half_height } in
  let images_ = part () in let rain_part = part () in let cropland = ints () in
  let first_green = int () in let ndvi = images () in let ndwi = images () in let clear = images () in
  let first_water = int () in let et = images () in let pet = images () in
  let first_rain = int () in let rain = images () in let cloudy_years = int () = 1 in let least = int () in
  { grid; images = images_; rain_part; cropland; first_green; ndvi; ndwi; clear; first_water; et; pet; first_rain; rain;
    cloudy_years; least }

let season () : season = let year = int () in let onset = int () in { year; onset }

let text () = let n = int () in let s = String.sub !data !at n in at := !at + n; s

let task r : Classes_spec.input =
  let name = text () in
  let region = many (int ()) (fun () -> many (int ()) (fun () -> many (int ()) corner)) in
  let site : Cells_spec.site = { region; degree = Areas.Outline_exact.degree (); grid = r.grid; images = r.images; rain =
    r.rain_part; cropland = r.cropland } in
  let seasons = (Iarray.of_list : season list -> season iarray) (many (int ()) season) in
  let of_maps = text () in let width = int () in let ground = array (many (int ()) long) in
  let maps = many (int ()) (fun () ->
    let year = int () in let n = int () in let from = !at in at := !at + n;
    let values = (Iarray.init : int -> local_ (int -> int) -> int iarray) n (fun i -> String.get_int8 !data (from + i)) in
    { Classes_spec.year; values }) in
  { name = of_maps; weather = { name; site; first_green = r.first_green; ndvi = r.ndvi; ndwi = r.ndwi; clear = r.clear;
    first_water =
    r.first_water; et = r.et; pet = r.pet;
      first_rain = r.first_rain; rain = r.rain; cloudy_years = r.cloudy_years; least = r.least; seasons }; maps; width; ground }

(* [f] of every watershed in the file, one after the other. *)
let each file (f : Classes_spec.input -> unit) =
  data := In_channel.with_open_bin file In_channel.input_all; at := 0; let r = ref None in
  while !at < String.length !data do
    match int () with 1 -> r := Some (record ()) | 2 -> f (task (Option.get !r)) | _ -> failwith "tag"
  done
