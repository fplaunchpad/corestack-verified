(* Known answers, worked out by hand from rule.md. Prints what is wrong and stops with 1.
   With the argument `table` it prints indices and clear states for compare.py. Not proved. *)
open Indices_season

let ints l = (Iarray.of_list : int list -> int iarray) l
let rows l = (Iarray.of_list : int iarray list -> int iarray iarray) l
let wrong = ref 0
let seen = ref 0
let check name (ok : bool) = incr seen; if not ok then begin incr wrong; print_endline ("wrong: " ^ name) end

(* Images of [n] years with [each] images a year: [f] gives the values from the year, the
   number in the year, and the place. *)
let images n each size f =
  rows (List.concat (List.init n (fun j -> List.init each (fun k -> ints (List.init size (f j k))))))
let empty n each = rows (List.init (n * each) (fun _ -> ints []))

(* Three years of vegetation up to [year], one of water, and [past] years of rain before it. *)
let base ?(year = 2023) ?(pixels = 1) ?(ndvi = fun j _ _ -> List.nth [2000; 6000; 4000] j) ?ndwi
    ?(clear = fun _ _ _ -> 1) ?(et = fun _ _ _ -> 1) ?(pet = fun _ _ _ -> 2) ?(past = 3)
    ?(cells = [0]) ?(rain_cells = 1) ?(rain = fun j _ _ -> 1000 * (j + 1))
    ?(cloudy_years = true) ?(least = 1) ?crop () =
  let crop = match crop with Some c -> c | None -> List.init pixels Fun.id in
  { year; first_green = year - 2; ndvi = images 3 23 pixels ndvi;
    ndwi = (match ndwi with Some f -> images 3 23 pixels f | None -> empty 3 23);
    clear = images 3 23 pixels clear; green_pixels = pixels;
    first_water = year; et = images 1 23 pixels et; pet = images 1 23 pixels pet; water_pixels = pixels;
    first_rain = year - past; rain = images (past + 1) 366 rain_cells rain; rain_cells;
    crop = ints crop; cells = ints cells;
    cloudy_years; least; onset = 2; sown = 100; usual = 120 }

type seen = { rains : int list; normals : int list; vcis : int list; mais : int list; spis : int list; labels : int list;
  onset : int; sown : int; usual : int }

let answer name i f = match season_of i with
  | Season s ->
    let list a = List.init (Iarray.length a) (fun i -> Iarray.get a i) in
    check name (f { rains = list s.rain; normals = list s.normal; vcis = list s.vci; mais = list s.mai; spis = list s.spi;
      labels = Drought_kernel.all_weeks s 25 0; onset = s.onset; sown = s.sown; usual = s.usual })
  | Refused -> check (name ^ ", refused") false
let all v l = List.for_all (fun x -> x = v) l
let vci name v i = answer name i (fun l -> all v l.vcis)
let mai name v i = answer name i (fun l -> all v l.mais)
let first_mai name v i = answer name i (fun l -> List.hd l.mais = v)
let spi name v i = answer name i (fun l -> all v l.spis)
let years l = fun j _ _ -> List.nth l j

let vegetation () =
  vci "half" 5000 (base ());
  let two a b c = fun j _ p -> List.nth (List.nth [a; b; c] j) p in
  vci "1/3 and 1/2, down" 4166 (base ~pixels:2 ~ndvi:(two [2000; 2000] [5000; 4000] [3000; 3000]) ());
  vci "1/3 and 2/3 give 50% exactly" 5000 (base ~pixels:2 ~ndvi:(two [2000; 2000] [5000; 5000] [3000; 4000]) ());
  let limit = base ~pixels:2 ~crop:[0; 1] ~ndvi:(two [0; 0] [1500; 1500] [500; 700]) in
  vci "1/3 and 7/15 give 40% exactly" 4000 (limit ());
  (* ten seasons of rain before, all wetter: SPI is low. MAI is severe and the sown area moderate. *)
  let dry = limit ~past:10 ~rain:(fun j _ _ -> 100 * (20 - j)) () in
  answer "so VCI is moderate, and with it the class" { dry with sown = 80; usual = 100 } (fun l -> l.labels = [0;
    0] @ List.init 23 (fun _ -> 2));
  answer "a step lower it is severe" { dry with sown = 80; usual = 100; ndvi = images 3 23 2 (two [0; 0] [1500; 1500] [500;
    699]) }
    (fun l -> all 3996 l.vcis && l.labels = [0; 0] @ List.init 23 (fun _ -> 3));
  let many = 1000 in      (* 1/3 and 2/3 of 3 m, for many m: the common denominator has hundreds of digits *)
  vci "1,000 pixels with 500 denominators" 5000 (base ~pixels:many ~ndvi:(fun j _ p -> let m = 3 * (1 + p / 2) in
    if j = 0 then 0 else if j = 1 then m else if p mod 2 = 0 then m / 3 else 2 * m / 3) ());
  vci "a pixel listed twice counts twice" 6666 (base ~pixels:2 ~crop:[0; 0; 1] ~ndvi:(two [0; 0] [10; 10] [10; 0]) ());
  vci "all years the same" (-1) (base ~ndvi:(fun _ _ _ -> 3000) ());
  vci "a flat pixel is left out" 5000 (base ~pixels:2 ~ndvi:(two [2000; 7] [6000; 7] [4000; 7]) ());
  vci "no cropland" (-1) (base ~crop:[] ());
  vci "lower of the two" 2500 (base ~ndwi:(years [0; 400; 100]) ());
  vci "lower of the two, the other way" 5000 (base ~ndwi:(years [0; 400; 300]) ());
  vci "flat NDWI" 5000 (base ~ndwi:(fun _ _ _ -> 1) ());
  vci "season lowest" 0 (base ~ndvi:(years [2000; 6000; 1000]) ());
  vci "season highest" 10_000 (base ~ndvi:(years [2000; 6000; 7000]) ());
  vci "season missing" (-1) (base ~ndvi:(years [2000; 6000; -1_000_000]) ());
  vci "season over 1" (-1) (base ~ndvi:(years [2000; 6000; 10_001]) ());
  vci "season at 1" 10_000 (base ~ndvi:(years [2000; 6000; 10_000]) ());
  vci "three years are enough" 5000 (base ~least:3 ());
  vci "but not four" (-1) (base ~least:4 ());
  let cloudy j k p = if j = 0 then 0 else (ignore (k, p); 1) in
  vci "a cloudy year counts" 5000 (base ~clear:cloudy ());
  vci "a cloudy year is left out" 0 (base ~clear:cloudy ~cloudy_years:false ());
  let last_cloudy j _ _ = if j = 2 then 0 else 1 in
  vci "cloudy season over its range" 10_000 (base ~clear:last_cloudy ~cloudy_years:false ~ndvi:(years [2000; 6000; 9000]) ());
  vci "cloudy season under its range" 0 (base ~clear:last_cloudy ~cloudy_years:false ~ndvi:(years [2000; 6000; 100]) ());
  vci "a clear image goes before a higher cloudy one" 5000
    (base ~clear:(fun _ k _ -> k mod 2) ~ndvi:(fun j k _ -> if k mod 2 = 0 then 9000 else List.nth [2000; 6000; 4000] j) ());
  vci "the highest of the clear ones" 5000 (base ~ndvi:(fun j k _ -> List.nth [2000; 6000; 4000] j - (k mod 2)) ());
  (* composite 17 has days 137 to 144. Window 21 starts on day 141, and on day 142 in a leap year. *)
  let one_image j k _ = if j = 2 && k = 2 then 5000 else List.nth [2000; 6000; 4000] j in
  answer "4 days are enough" (base ~ndvi:one_image ()) (fun l -> l.vcis = List.init 22 (fun w -> if w < 3 then 7500 else 5000));
  answer "3 days are not" (base ~year:2024 ~ndvi:one_image ()) (fun l -> l.vcis = List.init 22 (fun w -> if w < 2 then 7500
    else 5000))

let moisture () =
  let from l = fun _ k _ -> if k < 5 then List.nth l k else 1 in
  first_mai "example" 6267 (base ~et:(from [160; 240; 280; 300; 320]) ~pet:(from [400; 400; 440; 440; 480]) ());
  mai "half" 5000 (base ());
  mai "a little over half, up" 5001 (base ~et:(fun _ _ _ -> 10_001) ~pet:(fun _ _ _ -> 20_000) ());
  mai "a third, up" 3334 (base ~pet:(fun _ _ _ -> 3) ());
  mai "no evapotranspiration" 0 (base ~et:(fun _ _ _ -> 0) ());
  mai "none and none possible" (-1) (base ~et:(fun _ _ _ -> 0) ~pet:(fun _ _ _ -> 0) ());
  mai "ten times" 100_000 (base ~et:(fun _ _ _ -> 20) ());
  mai "more than ten times" 100_000 (base ~et:(fun _ _ _ -> 21) ());
  mai "a pixel without PET is left out with its ET" 5000 (base ~pixels:2 ~et:(fun _ _ p -> 1 + p) ~pet:(fun _ _ p -> 2 - 2 * p)
    ());
  mai "quotient of the sums" 3000 (base ~pixels:2 ~et:(fun _ _ p -> if p = 0 then 1 else 2) ~pet:(fun _ _ p -> if p = 0 then 1
    else 9) ());
  mai "largest value" 10_000 (base ~et:(fun _ _ _ -> 32_700) ~pet:(fun _ _ _ -> 32_700) ());
  mai "a code is missing" (-1) (base ~et:(fun _ _ _ -> 32_701) ~pet:(fun _ _ _ -> 32_700) ());
  answer "one image missing" (base ~pet:(fun _ k _ -> if k = 4 then 32_766 else 2) ())   (* days 153 to 160 *)
    (fun l -> l.mais = List.init 22 (fun w -> let d = 127 + 7 * w in if d <= 160 && 153 <= d + 27 then -1 else 5000))

let rainfall () =
  answer "1 mm a day" (base ()) (fun l -> all 28_000 l.rains && all 14_000 l.normals);
  let on year day v = base ~year ~rain:(fun j d _ -> if j = 3 && d = day - 1 then v else 0) () in
  let week_of w v l = l.rains = List.init 25 (fun i -> if i = w then v else 0) in
  answer "6 May 2023 is before week 19" (on 2023 126 9) (fun l -> all 0 l.rains);
  answer "7 May 2023 is in week 19" (on 2023 127 9) (week_of 0 9);
  answer "13 May 2023 is in week 19" (on 2023 133 9) (week_of 0 9);
  answer "14 May 2023 is in week 20" (on 2023 134 9) (week_of 1 9);
  answer "7 May 2024 is in week 19" (on 2024 128 9) (week_of 0 9);
  answer "6 May 2024 is not" (on 2024 127 9) (fun l -> all 0 l.rains);
  answer "2100 has no leap day" (on 2100 127 9) (week_of 0 9);
  answer "2000 has one" (on 2000 127 9) (fun l -> all 0 l.rains);
  let half v = base ~rain_cells:2 ~cells:[0; 1] ~rain:(fun _ d c -> if d = 127 && c = 0 then v else 0) () in
  answer "a half goes up" (half 1) (fun l -> List.hd l.rains = 1 && List.hd l.normals = 1);
  answer "three pixels in two cells" (base ~rain_cells:2 ~cells:[0; 0; 1] ~rain:(fun _ d c -> if d = 126
    && c = 0 then 1 else 0) ())
    (fun l -> List.hd l.rains = 1);
  answer "less than a half goes down" (base ~rain_cells:2 ~cells:[0; 1; 1] ~rain:(fun _ d c -> if d = 126
    && c = 0 then 1 else 0) ())
    (fun l -> List.hd l.rains = 0);
  answer "a day of the season missing" (on 2023 127 (-1)) (fun l -> List.hd l.rains = -1 && List.hd l.normals = 0
    && List.nth l.rains 1 = 0);
  answer "a past day missing" (base ~rain:(fun j d _ -> if j = 1 && d = 126 then -1 else 1000) ())
    (fun l -> List.hd l.rains = 7000 && List.hd l.normals = -1 && List.nth l.normals 1 = 7000 && List.hd l.spis = -1_000_000)

let index_side () =
  (* [n] past years of which [dry] are dry, the wet ones all different, and [now] in the season *)
  let make n dry now = base ~past:n ~rain:(fun j _ _ -> if j = n then now else if j < dry then 0 else 100 + 10 * j) () in
  spi "1 dry year in 14 and no rain" (-1_500) (make 14 1 0);
  spi "1 dry year in 15 and no rain" (-1_501) (make 15 1 0);
  spi "3 in 44" (-1_500) (make 44 3 0);
  spi "3 in 45" (-1_501) (make 45 3 0);
  spi "enough dry years, any rain" (-1_500) (make 14 1 50);
  spi "one dry year less, and far less rain than ever" (-1_501) (make 15 1 50);
  (* G worked out with 0.0668072 between: 0.06680682 for the first and 0.06680811 for the second *)
  let near now = base ~past:4 ~rain:(fun j _ _ -> List.nth [1_000_000; 1_100_000; 900_000; 1_200_000; now] j) () in
  spi "G just under" (-1_501) (near 886_915); spi "G just over" (-1_500) (near 886_916);
  let alike now = base ~past:4 ~rain:(fun j _ _ -> if j = 4 then now else 1_000_000 + j) () in
  spi "past years too much alike: open" (-2_000_000) (alike 1_000_001); spi "alike, and no rain" (-1_501) (alike 0);
  spi "3 wet years" (-1_501) (make 3 0 50); spi "2 wet years" (-1_000_000) (make 3 1 50);
  spi "wet years all the same" (-1_000_000) (base ~rain:(fun _ _ _ -> 7) ());
  answer "each window has its own past years"      (* the past years have less rain from day 200 on, the season all along *)
    (base ~past:4 ~rain:(fun j d _ -> if j = 4 then 500 else (if d < 200 then 1000 else 400) + j * 40) ())
    (fun l -> List.hd l.spis = -1_501 && List.nth l.spis 21 = -1_500);
  answer "a missing day" (base ~rain:(fun j d _ -> if j = 3 && d = 126 then -1 else 4 - j) ())
    (fun l -> List.hd l.spis = -1_000_000 && List.nth l.spis 1 = -1_501)

let refusals () =
  let refused name i = check name (match season_of i with Refused -> true | _ -> false) in
  let b = base () in
  let less m = (Iarray.init : int -> local_ (int -> int iarray) -> int iarray iarray) (Iarray.length m - 1) (fun i -> Iarray.get
    m i) in
  check "good" (match season_of b with Season _ -> true | _ -> false);
  refused "NDVI short" { b with ndvi = less b.ndvi }; refused "NDWI short" { b with ndwi = less b.ndwi };
  refused "clear short" { b with clear = less b.clear }; refused "ET short" { b with et = less b.et };
  refused "PET short" { b with pet = less b.pet }; refused "rain short" { b with rain = less b.rain };
  refused "image too wide" { b with et = images 1 23 2 (fun _ _ _ -> 1) };
  refused "years moved" { b with first_green = 2020 };
  refused "no past rain" { b with first_rain = 2023 };
  refused "pixels differ" { b with water_pixels = 2; et = empty 1 23; pet = empty 1 23 };
  refused "crop outside" { b with crop = ints [1] }; refused "crop under 0" { b with crop = ints [-1] };
  refused "no pixels" { b with cells = ints [] }; refused "cell outside" { b with cells = ints [1] };
  refused "least 0" { b with least = 0 };
  refused "onset 25" { b with onset = 25 }; refused "sown -2" { b with sown = -2 }; refused "usual -2" { b with usual = -2 }

let limits () =
  let day v = base ~rain:(fun j d _ -> if j = 3 && d = 126 then v else 0) () in
  answer "2,000,000 um in a day" (day 2_000_000) (fun l -> List.hd l.rains = 2_000_000);
  answer "more is missing" (day 2_000_001) (fun l -> List.hd l.rains = -1);
  let zeros n = List.init n (fun _ -> 0) in
  let refused name i = check name (match season_of i with Refused -> true | _ -> false) in
  answer "100,000 pixels" (base ~crop:(zeros 100_000) ~cells:(zeros 100_000) ()) (fun l -> all 5000 l.vcis && all 28_000 l.rains);
  refused "100,001 cropland pixels" (base ~crop:(zeros 100_001) ()); refused "100,001 cells" (base ~cells:(zeros 100_001) ());
  vci "all from 1900" 5000 (base ~year:1902 ~past:2 ()); refused "vegetation from 1899" (base ~year:1901 ~past:1 ());
  refused "rain from 1899" (base ~year:1902 ~past:3 ()); vci "2100" 5000 (base ~year:2100 ());
    refused "2101" (base ~year:2101 ());
  let water year first = let b = base ~year ~past:1 () in
    { b with first_water = first; et = images (year - first + 1) 23 1 (fun _ _ _ -> 1);
      pet = images (year - first + 1) 23 1 (fun _ _ _ -> 2) } in
  mai "water from 1900" 5000 (water 1903 1900); refused "water from 1899" (water 1903 1899);
  answer "wet years all the same and a dry one" (base ~past:15 ~rain:(fun j _ _ -> if j = 0 then 0
    else 1000) ()) (fun l -> all (-1_000_000) l.spis);
  let first v = base ~cloudy_years:false ~clear:(fun j _ _ -> if j = 0 then v else 1) () in
  vci "only 1 is clear" 5000 (first 1); vci "2 is not" 0 (first 2); vci "-1 is not" 0 (first (-1));
  answer "what passes through, in its place" { (base ()) with onset = 7; sown = 8; usual = 9 }
    (fun l -> l.onset = 7 && l.sown = 8 && l.usual = 9 && List.hd l.rains = 28_000 && List.hd l.normals = 14_000)

let bands () =
  let q = Indices_green.index_of and c = Indices_green.is_clear in
  check "index 0.6" (q 4000 1000 = 6000); check "index -0.6" (q 1000 4000 = -6000);
  check "index 1" (q 1 0 = 10_000); check "index of two zeros" (q 0 0 = -1_000_000);
  check "negative reflectance" (q (-1) 100 = -1_000_000 && q 100 (-1) = -1_000_000);
  check "reflectance over 16,000" (q 16_001 100 = -1_000_000 && q 16_000 16_000 = 0);
  check "nearest" (q 8_001 7_999 = 1 && q 7_999 8_001 = -1 && q 1_601 14_399 = -7_999);
  check "halves go up" (q 4_001 3_999 = 3 && q 3_999 4_001 = -2);
  check "bits that do not count" (List.for_all (fun b -> c b) [8; 16; 32; 64; 128; 256; 512; 2048; 4096; 8192; 16_384;
    32_768] && c (3 * 256));
  check "clear" (c 0 && c 3 && c 8); check "cloudy, mixed" (not (c 1) && not (c 2));
  check "shadow" (not (c 4)); check "cloud flag" (not (c 1024)); check "no data" (not (c 65_535) && not (c (-1)))

let () =
  if Array.length Sys.argv > 1 && Sys.argv.(1) = "table" then begin
    List.iter (fun n -> List.iter (fun b -> Printf.printf "%d %d %d\n" n b (Indices_green.index_of n b))
      (List.init 130 (fun i -> 127 * i - 100))) (List.init 130 (fun i -> 131 * i - 200));
    for q = 0 to 65_535 do Printf.printf "%d %d\n" q (if Indices_green.is_clear q then 1 else 0) done
  end else begin
    vegetation (); moisture (); rainfall (); index_side (); refusals (); limits (); bands ();
    Printf.printf "%d known answers, %d wrong\n" !seen !wrong;
    exit (if !wrong = 0 then 0 else 1)
  end
