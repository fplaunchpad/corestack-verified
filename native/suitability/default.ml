(* The default profile of the rule, sections 3a and 6. It is data: a caller may give another. *)
open Spec

(* [upto l] holds for the limit too, [under l] does not. *)
let upto (limit : int) (label : int) = { limit; included = true; label }
let under (limit : int) (label : int) = { limit; included = false; label }

let ph = { tests = [: upto 46_000 5; upto 55_000 2; under 72_000 1; under 74_000 2; under 76_000 3 :]; otherwise = 5 }
let metres_away = { tests = [: under 600_000 1; under 1_200_000 2; under 1_800_000 3; under 2_400_000 4 :]; otherwise = 5 }

let tables = [:
  { tests = [: upto 10_000_000 5; upto 13_000_000 4; upto 15_000_000 3; upto 20_000_000 2 :]; otherwise = 1 };
  { tests = [: upto 50_000 5; upto 100_000 4; upto 150_000 3; upto 200_000 2 :]; otherwise = 1 };
  { tests = [: upto 50_000_000 5; upto 100_000_000 4; upto 150_000_000 3; upto 350_000_000 2 :]; otherwise = 1 };
  { tests = [: upto 10_000_000 5; upto 11_000_000 4; upto 12_500_000 3; upto 14_500_000 2 :]; otherwise = 1 };
  ph;
  { tests = [: upto 6_000 4; upto 10_000 3; upto 20_000 2; under 37_100 1 :]; otherwise = 5 };
  { tests = [: upto 50_000 4; upto 100_000 3; upto 130_000 2; under 260_000 1 :]; otherwise = 5 };
  { tests = [: under 14_000 1; under 14_400 2; under 14_800 3 :]; otherwise = 4 };
  ph;
  { tests = [: upto 2_000 4; upto 4_000 3; upto 6_000 2; under 10_300 1 :]; otherwise = 5 };
  { tests = [: upto 10_000 4; upto 50_000 3; upto 100_000 2 :]; otherwise = 1 };
  { tests = [: under 12_000 1; under 14_000 2; under 15_800 3; under 16_600 4 :]; otherwise = 5 };
  { tests = [: under 15_000_000 1; under 22_000_000 2; under 35_000_000 3; under 45_000_000 4 :]; otherwise = 5 };
  { tests = [: under 0 unlisted; under 50_000 1; under 100_000 2; under 150_000 3; under 200_000 4 :]; otherwise = 5 };
  { tests = [: under 0 unlisted; under 675_000 3; under 2_925_000 1; upto 3_600_000 3 :]; otherwise = unlisted };
  { tests = [: upto 1_000 5; upto 2_000 4; upto 4_000 3; upto 6_000 2; upto 9_000 1 :]; otherwise = unlisted };
  metres_away; metres_away; metres_away :]

let line (code : int) (gives : int) = { code; gives }

let lines = [:
  [: line 0 5; line 1 3; line 2 2; line 3 1 :];
  [: line 0 5; line 1 3; line 2 5; line 3 3; line 4 2; line 5 1; line 6 5; line 7 1; line 8 5; line 9 1;
     line 10 3; line 11 5; line 12 2; line 13 5 :];
  [: line 0 4; line 1 4; line 2 3; line 3 2; line 4 1; line 5 2; line 6 2 :];
  [: line 0 5; line 1 1; line 2 1; line 3 2; line 4 2; line 5 3; line 6 4; line 7 5 :];
  [: line 0 5; line 1 5; line 2 5; line 3 5; line 4 5; line 5 5; line 6 5; line 7 1; line 8 5; line 9 5;
     line 10 5; line 11 5; line 12 1 :] :]

let profile = Default { tables; lines }

let weights = {
  climate = [: 35; 35; 15; 15 :]; topsoil = [: 25; 25; 25; 25 :]; subsoil = [: 25; 25; 25; 25 :];
  rooting = [: 25; 25; 25; 25 :]; soil = [: 20; 20; 20; 20; 20 :]; topography = [: 40; 40; 20 :];
  ecology = [: 50; 50 :]; distances = [: 34; 33; 33 :]; final = [: 35; 20; 25; 10; 10 :] }
