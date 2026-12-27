(* Known answers, worked out by hand. Prints what is wrong and stops with 1. Not proved. *)
open Weather_spec

let ints l = (Iarray.of_list : int list -> int iarray) l
let rows l = (Iarray.of_list : int iarray list -> int iarray iarray) l
let seasons_of l = (Iarray.of_list : season list -> season iarray) l
let wrong = ref 0
let seen = ref 0
let check name (ok : bool) = incr seen; if not ok then begin incr wrong; print_endline ("wrong: " ^ name) end
let images n f = rows (List.init n (fun k -> ints (f k)))

(* {1 The projection} *)

module Sphere = Cells_spec.Sphere
let degree = Areas.Outline_exact.degree ()
let degrees n k = match Areas.Outline_exact.of_decimal n k with Some v -> v | None -> failwith "decimal"
let great = Sphere.great ()
let near a b = Bigint.(a - b <= 10000Z && b - a <= 10000Z)          (* within 10^-11 m *)
let flat x y = Sphere.flat degree { x = degrees x 0; y = degrees y 0 }

let () =
  check "0, 0 stays" (let p = flat 0 0 in Bigint.(p.x = 0Z && p.y = 0Z));
  check "a degree east on the equator" (Bigint.((flat 1 0).x = great));
  check "a degree west" (Bigint.((flat (-1) 0).x = 0Z - great));
  check "a degree north" (Bigint.((flat 77 1).y = great));
  check "90 degrees north are 10,007,554.677899 m" (Bigint.((flat 0 90).y / 1000000000Z = 10007554677898Z));
  check "half as far at 60 degrees north" (near Bigint.(2Z * (flat 100 60).x) Bigint.(100Z * great));
  check "and at 60 degrees south" (near Bigint.(2Z * (flat 100 (-60)).x) Bigint.(100Z * great));
  check "the pole is a point" (near (flat 180 90).x 0Z);
  check "cosine of 0" (Bigint.(Sphere.cosine 0Z = Sphere.one ()));
  check "rain rows begin at 50 north" (Bigint.(Sphere.rain_row (50Z * great) = 0Z && Sphere.rain_row (50Z * great - 1Z) = 0Z
    && Sphere.rain_row (50Z * great + 1Z) = -1Z));
  check "20 rows to a degree" (Bigint.(Sphere.rain_row (49Z * great) = 20Z && Sphere.rain_row 0Z = 1000Z));
  check "rain columns begin at 180 west" (Bigint.(Sphere.rain_col (0Z - 180Z * great) 0Z = 0Z && Sphere.rain_col
    (0Z - 180Z * great - 1Z) 0Z = -1Z));
  check "20 columns to a degree" (Bigint.(Sphere.rain_col 0Z 0Z = 3600Z && Sphere.rain_col great 0Z = 3620Z && Sphere.rain_col
    (great - 1Z) 0Z = 3619Z));
  check "twice as many at 60 north" (Bigint.(Sphere.rain_col (great + 1000Z) (60Z * great) = 3640Z))

(* {1 A place}  Pixels of a hundredth of a degree south-east of 0, 0: five rows and five columns. *)

let half : Areas.Outline_spec.positive = 555975259883261615Z
let grid : Areas.Outline_spec.grid = { west = 0Z; north = 0Z; half_width = half; half_height = half }
let ring l = List.map (fun (x, y) : Areas.Outline_spec.point -> { x = degrees x 3; y = degrees (-y) 3 }) l
let square a b c d = ring [a, b; c, b; c, d; a, d]
let site ?(row = 0) ?(col = 0) ?(down = 5) ?(across = 5) ?(rain : Cells_spec.part = { row = 1000; col = 3600; down = 1; across =
  2 }) ?cropland region : Cells_spec.site =
  { region; degree; grid; images = { row; col; down; across }; rain;
    cropland = (match cropland with Some l -> ints l | None -> ints (List.init (down * across) (fun p -> if p = 7 then 0
      else 1))) }

let () =
  let every name region l = check name (Cells_spec.listed (site ~cropland:(List.init 25 (fun _ -> 1)) region) Crop = l) in
  let one = square 10 10 30 30 in
  every "a square of four pixels" [[one]] [6; 7; 11; 12];
  every "drawn the other way" [[List.rev one]] [6; 7; 11; 12];
  every "two parts that overlap count once" [[one]; [one]] [6; 7; 11; 12];
  every "a ring twice in one part is a hole" [[one; one]] [];
  every "a hole of one pixel" [[square 10 10 40 40; square 20 20 30 30]] [6; 7; 8; 11; 13; 16; 17; 18];
  every "two parts" [[square 0 0 10 10]; [square 40 40 50 50]] [0; 24];
  every "too small for a centre" [[square 11 11 14 14]] [];
  check "cropland only" (Cells_spec.listed (site [[one]]) Crop = [6; 11; 12]);
  check "a rain cell for every pixel" (Cells_spec.listed (site [[one]]) Every = [0; 0; 0; 0]);
  check "a record that begins further west" (Cells_spec.listed (site ~rain:{ row = 999; col = 3599; down = 2; across =
    3 } [[one]]) Every = [4; 4; 4; 4]);
  check "no cell north of the record" (Cells_spec.listed (site ~rain:{ row = 1001; col = 3600; down = 2; across =
    3 } [[square 0 0 10 10]]) Every = [-1]);
  check "images that begin further on" (Cells_spec.listed (site ~row:1 ~col:1 ~down:3 ~across:4 ~cropland:(List.init 12
    (fun _ -> 1)) [[one]]) Crop = [0; 1; 4; 5])

(* {1 Weather}  Eight seasons from 2017, rain from 2014. In year [y] a day has y - 2000 mm. The pixels have the values 100, 200
   and 150 in 2015, 2016 and 2017, and one more hundredth of the range each year after that. *)

let input ?(first = 2017) ?(n = 8) ?(first_green = 2015) ?(first_water = 2016) ?(first_rain = 2014) ?(low = 0) ?(high =
  0) ?(least = 1) ?(onset = fun j -> 19 + j)
    ?(year = fun j -> j) ?(rain = fun y _ -> 1000 * (y - 2000)) ?(ndvi = fun y -> if y = 2015 then 100 else if y = 2016 then 200
      else 150 + y - 2017)
    ?(et = fun y -> y - 2016) ?s () =
  let last = first + n - 1 in let s = match s with Some s -> s | None -> site [[square 10 10 30 30]] in
  let green f = images (23 * (last - first_green + 1)) (fun k -> List.init 25 (fun _ -> f (first_green + k / 23))) in
  let water f = images (23 * (last - first_water + 1)) (fun k -> List.init 25 (fun _ -> f (first_water + k / 23))) in
  { name = "made up"; site = s; first_green; ndvi = green ndvi; ndwi = green (fun _ -> -1_000_000); clear = green (fun _ -> 1);
    first_water; et = water et;
    pet = water (fun _ -> 100); first_rain; rain = images (366 * (last - first_rain + 1)) (fun k -> List.init 2 (rain
      (first_rain + k / 366))); cloudy_years = true; least;
    seasons = seasons_of (List.init n (fun j -> { year = first + year j; low = ints (List.init 22 (fun _ -> low)); high = ints
      (List.init 22 (fun _ -> high)); onset = onset j })) }

let list a = List.init (Iarray.length a) (Iarray.get a)
let same name a l = check name (list a = l)
let each n f = List.concat (List.init 8 (fun j -> List.init n (f j)))
let with_ name i f = match Weather_kernel.run i with Weather (l, x) -> f l x | Refused _ -> check (name ^ ", refused") false
let () =
  let season m v = if 18 <= m && m < 43 then v else -1 in
  with_ "eight seasons" (input ()) (fun l x ->
    same "cropland" l.crop [6; 11; 12]; same "cells" l.cells [0; 0; 0; 0];
    same "rain of its own year and week, in micrometres" x.rain (each 52 (fun j m -> season m (7000 * (17 + j))));
    same "the mean of the years before" x.normal (each 52 (fun j m -> season m (3500 * (30 + j))));
    same "VCI in hundredths of a percent" x.vci (each 22 (fun j _ -> 5000 + 100 * j));
    same "MAI in hundredths of a percent" x.mai (each 22 (fun j _ -> 100 * (j + 1)));
    same "an SPI under -1.5, in ten-thousandths" x.spi (each 22 (fun _ _ -> -15_010)); same "is known" x.spi_known (each 22
      (fun _ _ -> 1));
    same "the week of the onset" x.onset (List.init 8 (fun j -> 19 + j)));
  with_ "G of a half" (input ~low:500_000_000 ~high:500_000_000 ()) (fun _ x -> same "an SPI of -1.5 or more" x.spi (each 22
    (fun _ _ -> -15_000)));
  with_ "G anywhere" (input ~low:0 ~high:1_000_000_000 ()) (fun _ x ->
    same "an SPI that is not decided" x.spi (each 22 (fun _ _ -> -1_000_000)); same "is not known" x.spi_known (each 22
      (fun _ _ -> 0)));
  with_ "always the same rain" (input ~rain:(fun _ _ -> 5) ()) (fun _ x -> same "a missing SPI" x.spi (each 22 (fun _ _ -> 0));
    same "is not known either" x.spi_known (each 22 (fun _ _ -> 0)));
  with_ "a day of 2020 without rain numbers" (input ~rain:(fun y _ -> if y = 2020 then -1 else 1000 * (y - 2000)) ()) (fun _ x ->
    same "is missing in 2020 only" x.rain (each 52 (fun j m -> season m (if j = 3 then -1 else 7000 * (17 + j))));
    check "and in every normal after it" (List.for_all (fun j -> Iarray.get x.normal (52 * j + 20) = -1 = (j > 3)) [0; 1; 2; 3; 4;
      5; 6; 7]));
  with_ "no cropland" (input ~s:(site ~cropland:(List.init 25 (fun _ -> 0)) [[square 10 10 30 30]]) ()) (fun l x ->
    same "no pixels" l.crop []; same "no VCI" x.vci (each 22 (fun _ _ -> -1)); same "no MAI" x.mai (each 22 (fun _ _ -> -1)));
  with_ "80 seasons" (input ~n:80 ~first:2016 ~onset:(fun _ -> 20) ()) (fun _ x -> check "have their numbers"
    (Iarray.length x.rain = 52 * 80 && Iarray.get x.rain (52 * 79 + 18) = 7000 * 95));

  let refused name c i = check ("refused: " ^ name) (match Weather_kernel.run i with Refused d -> d = c | Weather _ -> false) in
  let one = [[square 10 10 30 30]] in
  refused "seven seasons" Years (input ~n:7 ()); refused "81 seasons" Years (input ~n:81 ()); refused "no season" Years
    (input ~n:0 ());
  refused "a year left out" Years (input ~year:(fun j -> if j > 3 then j + 1 else j) ()); refused "a year twice" Years
    (input ~year:(fun j -> min j 6) ());
  refused "a season after 2100" Years (input ~first:2094 ~first_green:2093 ()); refused "greenness begins too late" Years
    (input ~first_green:2018 ());
  refused "no year of rain before" Years (input ~first_rain:2017 ());
  refused "an outline beyond the images" Reach (input ~s:(site [[square 10 10 60 30]]) ());
    refused "just beyond the last centre" Reach (input ~s:(site [[square 10 10 56 30]]) ());
  check "an outline over the side, short of the next centre" (match Weather_kernel.run (input ~s:(site [[square 10 10 54 30]])
    ()) with Weather _ -> true | _ -> false);
  refused "images without a row" Place (input ~s:(site ~down:0 one) ()); refused "no degree" Place (input ~s:{
    (site one) with degree = 0Z } ());
  refused "cropland of another size" Land (input ~s:(site ~cropland:[1; 1] one) ()); refused "cropland of 2" Land
    (input ~s:(site ~cropland:(List.init 25 (fun _ -> 2)) one) ());
  refused "images of another size" Records { (input ()) with ndwi = images (23 * 10) (fun _ -> List.init 24 (fun _ -> 0)) };
  refused "a day of rain too few" Records { (input ()) with rain = images (366 * 11 - 1) (fun _ -> [1; 1]) };
  refused "crossed bounds" Bounds (input ~low:2 ~high:1 ()); refused "bounds over 1" Bounds (input ~high:1_000_000_001 ());
    refused "week 54" Bounds (input ~onset:(fun _ -> 54) ());
  refused "no year needed" Bounds (input ~least:0 ()); refused "no pixel" Pixels (input ~s:(site []) ());
    refused "a pixel without a rain cell" Cells (input ~s:(site ~rain:{ row = 1001; col = 3600; down = 1; across = 2 } one) ());

  (* {1 Classes}  Rain fails in 2020, on dry land with less than half the usual crop. *)
  let maps ?(year = fun j -> j) ?(kharif = 2) () = List.init 8 (fun j : Classes_spec.map -> { year = 2017 + year j; values = ints
    (-1 :: List.init 4 (fun k -> if j <> 3 || k < kharif then 8 else 7) @ [-1]) }) in
  let i = { Classes_spec.weather = input ~low:500_000_000 ~high:500_000_000 ~onset:(fun _ -> 21) ~rain:(fun y _ -> if y = 2020
    then 1 else 1000) ~et:(fun y -> if y = 2020 then 10 else 90)
    ~ndvi:(fun y -> if y = 2020 then 0 else 100 + y - 2015) (); maps = maps (); width = 3; ground = ints [5; 5] } in
  (match Classes_kernel.run i with
   | Figures f ->
     let d = List.nth f.pixels.drought 3 in let e = List.nth f.pixels.drought 2 in
     check "severe from the week of the onset on" (d.labels = [0; 0] @ List.init 23 (fun _ -> 3)); check "a dry spell to the end"
       (d.dry_spell = 23);
     check "sown and usual land, 8 times" (d.season.sown = 80 && d.season.usual = 150); check "none in 2019" (e.labels =
       List.init 25 (fun _ -> 0) && e.dry_spell = 0 && e.season.sown = 160)
   | _ -> check "classes, refused" false);
  let is name a j = check name (Classes_kernel.run j = a) in
  is "maps of other years" Other_years { i with maps = maps ~year:(fun j -> j + 1) () };
    is "a map too few" Other_years { i with maps = List.tl (maps ()) };
  is "a pixel without an area" No_land { i with ground = ints [5; 0] }; is "maps of another width" No_land { i with width = 2 };
  is "weather that is refused" (No_weather Bounds) { i with weather = { i.weather with least = 0 } };
  Printf.printf "%d known answers, %d wrong\n" !seen !wrong; if !wrong > 0 then exit 1
