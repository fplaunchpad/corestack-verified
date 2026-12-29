(* Known answers, worked out by hand. Prints what is wrong and stops with 1. Not proved.
   With `sizes` also for the largest watershed, which takes 25 s. *)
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
let site ?(grid = grid) ?(row = 0) ?(col = 0) ?(down = 5) ?(across = 5) ?(rain : Cells_spec.part = { row = 1000; col = 3600;
  down = 1; across =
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

let input ?(first = 2017) ?(n = 8) ?(first_green = 2015) ?(first_water = 2016) ?(first_rain = 2014)  ?(least = 1) ?(onset =
  fun j -> 19 + j)
    ?(year = fun j -> j) ?(rain = fun y _ -> 1000 * (y - 2000)) ?day ?(ndvi = fun y -> if y = 2015 then 100 else if y = 2016
      then 200
      else 150 + y - 2017)
    ?(et = fun y -> y - 2016) ?s () =
  let last = first + n - 1 in let s = match s with Some s -> s | None -> site [[square 10 10 30 30]] in
  let size = Cells_spec.size s.images in let green f = images (23 * (last - first_green + 1)) (fun k -> List.init size (fun _ ->
    f (first_green + k / 23))) in
  let water f = images (23 * (last - first_water + 1)) (fun k -> List.init size (fun _ -> f (first_water + k / 23))) in
  { name = "made up"; site = s; first_green; ndvi = green ndvi; ndwi = green (fun _ -> -1_000_000); clear = green (fun _ -> 1);
    first_water; et = water et;
    pet = water (fun _ -> 100); first_rain; rain = images (366 * (last - first_rain + 1)) (fun k -> List.init (Cells_spec.size
      s.rain) (match day with None -> rain (first_rain + k / 366)
      | Some f -> fun _ -> f (first_rain + k / 366) (k mod 366 + 1))); cloudy_years = true; least;
    seasons = seasons_of (List.init n (fun j -> { year = first + year j;  onset = onset j })) }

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
    same "an SPI of -1.5 or more, in ten-thousandths" x.spi (each 22 (fun _ _ -> -15_000)); same "is known" x.spi_known (each 22
      (fun _ _ -> 1));
    same "the week of the onset" x.onset (List.init 8 (fun j -> 19 + j)));
  with_ "less rain each year" (input ~rain:(fun y _ -> 1000 * (2034 - y)) ()) (fun _ x ->
    same "an SPI under -1.5" x.spi (each 22 (fun _ _ -> -15_010)); same "is known too" x.spi_known (each 22 (fun _ _ -> 1)));
  with_ "one dry year" (input ~rain:(fun y _ -> if y = 2020 then 1 else 900 + y mod 7 * 100) ()) (fun _ x ->
    same "is low in 2020 only" x.spi (each 22 (fun j _ -> if j = 3 then -15_010 else -15_000)));
  with_ "past years too much alike" (input ~rain:(fun y _ -> 1_000_000 + y) ()) (fun _ x ->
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

  (* {1 The limits of good input, from the inside}  Input on each limit is answered, with the right number. *)
  let first a = Iarray.get a 0 in
  with_ "2 m of rain on every day" (input ~rain:(fun _ _ -> 2_000_000) ()) (fun _ x -> check "are 14 m in a week" (Iarray.get
    x.rain 18 = 14_000_000));
  with_ "a micrometre more" (input ~rain:(fun _ _ -> 2_000_001) ()) (fun _ x -> check "is no rain that can be" (Iarray.get
    x.rain 18 = -1));
  with_ "250 mm on one day" (input ~day:(fun y d -> if y = 2017 && d = 127 then 250_000 else 0) ()) (fun _ x ->
    same "are in week 19 of 2017 only" x.rain (each 52 (fun j m -> season m (if j = 0 && m = 18 then 250_000 else 0))));
  with_ "indices from -1 to 1" (input ~ndvi:(fun y -> if y = 2015 then -10_000 else if y = 2016 then 10_000
    else 0) ()) (fun _ x -> check "give a half" (first x.vci = 5000));
  with_ "an index of 0.98" (input ~ndvi:(fun y -> if y = 2017 then 9_800 else 5_000 + y - 2015) ()) (fun _ x -> check
    "is the best" (first x.vci = 10_000));
  with_ "evapotranspiration of 32,700" (input ~et:(fun _ -> 32_700) ()) (fun _ x -> check "is a number" (first x.mai > 0));
  with_ "a code of 32,701" (input ~et:(fun _ -> 32_701) ()) (fun _ x -> check "is none" (first x.mai = -1));
  with_ "nine and a half times the potential" (input ~et:(fun _ -> 950) ()) (fun _ x -> check "is 950%" (first x.mai = 95_000));
  with_ "onset in weeks -1, 0 and 53" (input ~onset:(fun j -> if j = 0 then -1 else if j = 1 then 0 else 53) ()) (fun _ x ->
    same "is given on" x.onset [-1; 0; 53; 53; 53; 53; 53; 53]);
  with_ "rain from 1900 on" (input ~first_rain:1900 ()) (fun _ x -> check "has its numbers" (Iarray.get x.rain 18 = 7000 * 17));
  with_ "a season of 2100" (input ~first:2093 ~first_green:2092 ~first_water:2092 ~first_rain:2092 ~rain:(fun y _ -> 1000 * (y -
    2090)) ()) (fun _ x ->
    check "has its numbers" (Iarray.get x.rain (52 * 7 + 18) = 70_000));
  let wide ?(tall = 1) down across = let i = input () in let all = down * tall in
    { i with site = site ~down:all ~across ~rain:{ row = 1000; col = 3600; down = 1 + down / 5; across = 1 + across / 5 }
        ~cropland:(List.init (all * across) (fun _ -> 1)) [[square 0 0 (10 * across) (10 * down)]];
      ndvi = images (23 * 10) (fun _ -> []); ndwi = images (23 * 10) (fun _ -> []); clear = images (23 * 10) (fun _ -> []);
      et = images (23 * 9) (fun _ -> []); pet = images (23 * 9) (fun _ -> []); rain = images (366 * 11) (fun _ -> []) } in
  with_ "60 pixels" (input ~s:(site ~down:6 ~across:10 ~rain:{ row = 1000; col = 3600; down = 2;
    across = 2 } [[square 0 0 100 60]]) ()) (fun _ _ -> ());
  if Array.mem "sizes" Sys.argv then begin
    with_ "100,000 pixels in 10,000 columns" (wide 10 10_000) (fun l _ -> check "are all there" (Iarray.length l.cells =
      100_000));
    check "100,001 pixels" (match Weather_kernel.run (wide 11 9_091) with Refused Pixels -> true | _ -> false)
  end;
  with_ "200 pixels" (wide 1 200) (fun l _ -> check "are all there" (Iarray.length l.cells = 200));
  with_ "images of 10,000 rows" (wide ~tall:10_000 1 2) (fun l _ -> check "that go on beyond the outline" (Iarray.length l.cells
    = 2));
  let far n = Bigint.(0Z - 2Z * (half :> Bigint.t) * of_int n) in
  List.iter (fun n ->
    let grid : Areas.Outline_spec.grid = { grid with west = far n; north = Bigint.(0Z - far n) } in
    with_ "images that begin in row and column 1,000,000, or as far on the other side" (input ~s:(site ~grid ~row:n ~col:n
      [[square 10 10 30 30]]) ())
      (fun l _ -> same "have their pixels" l.crop [6; 11; 12])) [1_000_000; -1_000_000];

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
  refused "10,001 columns" Place (wide 1 10_001);
  refused "10,001 rows" Place (wide ~tall:10_001 1 1); refused "an onset of -2" Settings (input ~onset:(fun _ -> -2) ());
  refused "week 54" Settings (input ~onset:(fun _ -> 54) ());
  refused "no year needed" Settings (input ~least:0 ()); refused "no pixel" Pixels (input ~s:(site []) ());
    refused "a pixel without a rain cell" Cells (input ~s:(site ~rain:{ row = 1001; col = 3600; down = 1; across = 2 } one) ());

  (* {1 Classes}  Rain fails in 2020, on dry land with less than half the usual crop. *)
  let maps ?(year = fun j -> j) ?(kharif = 2) () = List.init 8 (fun j : Classes_spec.map -> { year = 2017 + year j; values = ints
    (-1 :: List.init 4 (fun k -> if j <> 3 || k < kharif then 8 else 7) @ [-1]) }) in
  let i = { Classes_spec.name = "made up"; weather = input ~onset:(fun _ -> 21) ~rain:(fun y _ -> if y = 2020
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
  (* The year 2020 on the limits between the levels: rain in micrometres on each day, where 1,000 is normal, NDVI in
     percent of its
     range, ET in percent of PET and the sown land in twentieths of the usual one. The class is the same in all weeks. *)
  let year2020 ?(day = fun _ -> 1) ?(onset = 19) ndvi et sown =
    let k j = if j = 3 then sown else 20 + (if (if j < 3 then j else j - 1) < 20 - sown then 1 else 0) in
    let weather = input ~onset:(fun _ -> onset) ~day:(fun y d -> if y = 2020 then day d else 1000) ~et:(fun y -> if y = 2020
      then et else 90)
      ~ndvi:(fun y -> if y = 2015 then 0 else if y = 2016 then 100 else if y = 2020 then ndvi else 70) () in
    let row j = ints (List.init 30 (fun c -> if c < k j then 8 else 6)) in
    match Classes_kernel.run { name = "made up"; weather; width = 30; ground = ints [7];
      maps = List.init 8 (fun j : Classes_spec.map -> { year = 2017 + j; values = row j }) } with
    | Figures f -> List.nth f.pixels.drought 3 | _ -> failwith "refused" in
  let level name c d = check name (d.Season_join.labels = List.init 25 (fun _ -> c)) in
  level "85% of the usual land is normal" 2 (year2020 0 10 17); level "80% is moderate" 3 (year2020 0 10 16);
  level "75% is severe" 3 (year2020 50 10 15); level "with 80% it is one severe indicator" 2 (year2020 50 10 16);
  level "a VCI of 40% is moderate" 2 (year2020 40 10 16); level "of 39% severe" 3 (year2020 39 10 16);
  level "a VCI of 60% is normal" 1 (year2020 60 10 20); level "of 59% moderate" 2 (year2020 59 10 20);
  level "an MAI of 50% is severe" 3 (year2020 0 50 16); level "of 51% moderate" 2 (year2020 0 51 16);
  level "an MAI of 75% is moderate" 2 (year2020 0 75 20); level "of 76% normal" 1 (year2020 0 76 20);
  level "half the normal rain is not dry" 0 (year2020 ~day:(fun _ -> 500) 0 10 16);
  level "a micrometre less a day is" 3 (year2020 ~day:(fun _ -> 499) 0 10 16);
  (* Week 22 begins on day 149 of 2020. Its days and those of the three weeks after it have these amounts. *)
  let four a b c d last = year2020 ~day:(fun k -> if k < 149 || 177 <= k then 1000 else if k = 176 then last else List.nth [a;
    b; c; d] ((k - 149) / 7)) 70 90 20 in
  let is_window name l d = check name (d.Season_join.windows = List.init 22 (fun k -> if List.mem k l then 1 else 0)) in
  is_window "40% of the normal rain in four weeks is scanty" [3] (four 600 200 400 400 400);
  is_window "a micrometre more is not" [] (four 600 200 400 400 401);
  let onset w = (year2020 ~onset:w 0 10 16).season.onset in
  check "weeks 18, 19, 43 and 44 of the onset" (List.map onset [18; 19; 43; 44; -1] = [0; 0; 24; -1; -1]);
  check "an onset in week 40 leaves one window" ((year2020 ~onset:40 0 10 16).labels = List.init 25 (fun w -> if w < 21 then 0
    else 3));
  level "in week 41 none" 0 (year2020 ~onset:41 0 10 16);

  let is name a j = check name (Classes_kernel.run j = a) in
  is "maps of another watershed" Other_name { i with name = "made uq" };
    is "a name that begins alike" Other_name { i with name = "made" };
  is "a longer name" Other_name { i with name = "made up too" };
  is "no names" Other_name { i with name = ""; weather = { i.weather with name = "" } };
  (* 50,000 pixels of the largest area are 10,000 km2. *)
  let much n = { i with width = 40_000; ground = ints [2_000_000_000; 2_000_000_000];
    maps = List.init 8 (fun j : Classes_spec.map -> { year = 2017 + j; values = ints (List.init 80_000 (fun p -> if p < (if j =
      5 then n else 1) then 8 else -1)) }) } in
  is "a pixel over 10,000 km2" (No_land (Large 5)) (much 50_001);
  check "10,000 km2" (match Classes_kernel.run (much 50_000) with Figures f -> (List.nth f.pixels.drought 5).season.sown =
    16_000_000_000 && List.nth f.pixels.compared 5 = { common = 2_000_000_000; land_ = 100_000_000_000_000 } | _ -> false);
  (* Two rows with pixels of 5 and 7 cm2. [missing] has no data in the years for which it holds. *)
  let gaps missing = match Classes_kernel.run { i with width = 2; ground = ints [5; 7]; maps = List.init 8 (fun j : Classes_spec.map ->
      { year = 2017 + j; values = ints (List.init 4 (fun p -> if missing j p then 0 else if p = 3 then 9 else 8)) }) } with
    | Figures f -> List.map2 (fun (d : Season_join.drought) (a : Pixel_spec.compared) ->
        d.season.sown, d.season.usual, a.common, a.land_) f.pixels.drought f.pixels.compared
    | _ -> [] in
  let all v = List.init 8 (fun _ -> v) in
  check "sown land without a gap" (gaps (fun _ _ -> false) = all (8 * 17, 8 * 17, 24, 24));
  check "a pixel missing in one of the eight years leaves both sides of each season" (gaps (fun j p -> j = 5 && p = 0) = all (8 * 12, 8 * 12, 19, 24));
  check "only class 9 is left to compare" (gaps (fun j p -> j = 5 && p < 3) = all (0, 0, 7, 24));
  check "no common land" (gaps (fun j p -> j = p) = all (-1, -1, 0, 24));
  let rows n = { i with width = 1; ground = ints (List.init n (fun _ -> 1));
    maps = List.init 8 (fun j : Classes_spec.map -> { year = 2017 + j; values = ints (List.init n (fun _ -> 8)) }) } in
  check "40,000 rows" (match Classes_kernel.run (rows 40_000) with Figures _ -> true | _ -> false);
    is "40,001 rows" (No_land Sizes) (rows 40_001);
  is "an area of 2,000,000,001 cm2" (No_land Sizes) { i with ground = ints [5; 2_000_000_001] };
  is "maps of other years" Other_years { i with maps = maps ~year:(fun j -> j + 1) () };
    is "a map too few" Other_years { i with maps = List.tl (maps ()) };
  is "a pixel without an area" (No_land Sizes) { i with ground = ints [5; 0] };
    is "maps of another width" (No_land Sizes) { i with width = 2 };
  is "weather that is refused" (No_weather Settings) { i with weather = { i.weather with least = 0 } };
  Printf.printf "%d known answers, %d wrong\n" !seen !wrong; if !wrong > 0 then exit 1
