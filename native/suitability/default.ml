(* The default profile of the rule, sections 3a and 6. It is data: a caller may give another.

   The laws below compare it with the rule in another form, [Default_rule], for every value and
   every code. They stand here because the contents of a table are known only in this file. *)
open Spec

(* [upto l] holds for the limit too, [under l] does not. *)
let[@def transparent] upto (limit : int) (label : int) = { limit; included = true; label }
let[@def transparent] under (limit : int) (label : int) = { limit; included = false; label }

let rain = { tests = [: upto 10_000_000 5; upto 13_000_000 4; upto 15_000_000 3; upto 20_000_000 2 :]; otherwise = 1 }
let temperature = { tests = [: upto 50_000 5; upto 100_000 4; upto 150_000 3; upto 200_000 2 :]; otherwise = 1 }
let aridity = { tests = [: upto 50_000_000 5; upto 100_000_000 4; upto 150_000_000 3; upto 350_000_000 2 :]; otherwise = 1 }
let evapotranspiration = { tests = [: upto 10_000_000 5; upto 11_000_000 4; upto 12_500_000 3; upto 14_500_000 2 :]; otherwise = 1 }
let ph = { tests = [: upto 46_000 5; upto 55_000 2; under 72_000 1; under 74_000 2; under 76_000 3 :]; otherwise = 5 }
let topsoil_carbon = { tests = [: upto 6_000 4; upto 10_000 3; upto 20_000 2; under 37_100 1 :]; otherwise = 5 }
let topsoil_cec = { tests = [: upto 50_000 4; upto 100_000 3; upto 130_000 2; under 260_000 1 :]; otherwise = 5 }
let topsoil_density = { tests = [: under 14_000 1; under 14_400 2; under 14_800 3 :]; otherwise = 4 }
let subsoil_carbon = { tests = [: upto 2_000 4; upto 4_000 3; upto 6_000 2; under 10_300 1 :]; otherwise = 5 }
let subsoil_cec = { tests = [: upto 10_000 4; upto 50_000 3; upto 100_000 2 :]; otherwise = 1 }
let subsoil_density = { tests = [: under 12_000 1; under 14_000 2; under 15_800 3; under 16_600 4 :]; otherwise = 5 }
let elevation = { tests = [: under 15_000_000 1; under 22_000_000 2; under 35_000_000 3; under 45_000_000 4 :]; otherwise = 5 }
let slope = { tests = [: under 0 unlisted; under 50_000 1; under 100_000 2; under 150_000 3; under 200_000 4 :]; otherwise = 5 }
let aspect = { tests = [: under 0 unlisted; under 675_000 3; under 2_925_000 1; upto 3_600_000 3 :]; otherwise = unlisted }
let ndvi = { tests = [: upto 1_000 5; upto 2_000 4; upto 4_000 3; upto 6_000 2; upto 9_000 1 :]; otherwise = unlisted }
let metres_away = { tests = [: under 600_000 1; under 1_200_000 2; under 1_800_000 3; under 2_400_000 4 :]; otherwise = 5 }

let tables = [: rain; temperature; aridity; evapotranspiration; ph; topsoil_carbon; topsoil_cec;
  topsoil_density; ph; subsoil_carbon; subsoil_cec; subsoil_density; elevation; slope; aspect; ndvi;
  metres_away; metres_away; metres_away :]

let[@def transparent] line (code : int) (gives : int) = { code; gives }

let topsoil_texture_lines = [: line 0 5; line 1 3; line 2 2; line 3 1 :]
let subsoil_texture_lines = [: line 0 5; line 1 3; line 2 5; line 3 3; line 4 2; line 5 1; line 6 5; line 7 1; line 8 5; line 9 1;
     line 10 3; line 11 5; line 12 2; line 13 5 :]
let drainage_lines = [: line 0 4; line 1 4; line 2 3; line 3 2; line 4 1; line 5 2; line 6 2 :]
let water_lines = [: line 0 5; line 1 1; line 2 1; line 3 2; line 4 2; line 5 3; line 6 4; line 7 5 :]
let land_cover_lines = [: line 0 5; line 1 5; line 2 5; line 3 5; line 4 5; line 5 5; line 6 5; line 7 1; line 8 5; line 9 5;
     line 10 5; line 11 5; line 12 1 :]

let lines = [: topsoil_texture_lines; subsoil_texture_lines; drainage_lines; water_lines; land_cover_lines :]

let profile = Default { tables; lines }

let weights = {
  climate = [: 35; 35; 15; 15 :]; topsoil = [: 25; 25; 25; 25 :]; subsoil = [: 25; 25; 25; 25 :];
  rooting = [: 25; 25; 25; 25 :]; soil = [: 20; 20; 20; 20; 20 :]; topography = [: 40; 40; 20 :];
  ecology = [: 50; 50 :]; distances = [: 34; 33; 33 :]; final = [: 35; 20; 25; 10; 10 :] }

(* {1 The tables against the rule} *)

let numbers : {u : unit | absent = -1 && unlisted = -1 && no_value = -2_000_000_000 && no_code = -1 && road = 16
    && Spec.land_cover = 4} =
  let _a = absent in let _b = unlisted in let _c = no_value in let _d = no_code in let _e = road in let _f = Spec.land_cover in ()

let (step @ total) (t : table) (v : int) (k : int) (s : {s : test | match Vox_iarray.at t.tests k with Some a -> a === s | None -> false}) :
    {u : unit | first_label t (Value v) k = (if v < s.limit || (s.included && v = s.limit) then s.label else first_label t (Value v) (k + 1))
      && worst_test t k = (if s.label < worst_test t (k + 1) then worst_test t (k + 1) else s.label)} =
  first_label_def t (Value v) k; holds_def s (Value v); below_def (Value v) s.limit; equal_to_def (Value v) s.limit;
  worst_test_def t k; larger_def s.label (worst_test t (k + 1));
  Vox_iarray.at_outside t.tests k; Vox_iarray.at_get t.tests k

let (rain_ok @ total) (v : int) : {u : unit | first_label rain (Value v) 0 = Default_rule.rain v && worst_test rain 0 = 5} =
  Default_rule.rain_def v;
  Vox_iarray.at_get rain.tests 0; step rain v 0 (upto 10_000_000 5);
  Vox_iarray.at_get rain.tests 1; step rain v 1 (upto 13_000_000 4);
  Vox_iarray.at_get rain.tests 2; step rain v 2 (upto 15_000_000 3);
  Vox_iarray.at_get rain.tests 3; step rain v 3 (upto 20_000_000 2);
  first_label_def rain (Value v) 4; worst_test_def rain 4

let (temperature_ok @ total) (v : int) : {u : unit | first_label temperature (Value v) 0 = Default_rule.temperature v && worst_test temperature 0 = 5} =
  Default_rule.temperature_def v;
  Vox_iarray.at_get temperature.tests 0; step temperature v 0 (upto 50_000 5);
  Vox_iarray.at_get temperature.tests 1; step temperature v 1 (upto 100_000 4);
  Vox_iarray.at_get temperature.tests 2; step temperature v 2 (upto 150_000 3);
  Vox_iarray.at_get temperature.tests 3; step temperature v 3 (upto 200_000 2);
  first_label_def temperature (Value v) 4; worst_test_def temperature 4

let (aridity_ok @ total) (v : int) : {u : unit | first_label aridity (Value v) 0 = Default_rule.aridity v && worst_test aridity 0 = 5} =
  Default_rule.aridity_def v;
  Vox_iarray.at_get aridity.tests 0; step aridity v 0 (upto 50_000_000 5);
  Vox_iarray.at_get aridity.tests 1; step aridity v 1 (upto 100_000_000 4);
  Vox_iarray.at_get aridity.tests 2; step aridity v 2 (upto 150_000_000 3);
  Vox_iarray.at_get aridity.tests 3; step aridity v 3 (upto 350_000_000 2);
  first_label_def aridity (Value v) 4; worst_test_def aridity 4

let (evapotranspiration_ok @ total) (v : int) : {u : unit | first_label evapotranspiration (Value v) 0 = Default_rule.evapotranspiration v && worst_test evapotranspiration 0 = 5} =
  Default_rule.evapotranspiration_def v;
  Vox_iarray.at_get evapotranspiration.tests 0; step evapotranspiration v 0 (upto 10_000_000 5);
  Vox_iarray.at_get evapotranspiration.tests 1; step evapotranspiration v 1 (upto 11_000_000 4);
  Vox_iarray.at_get evapotranspiration.tests 2; step evapotranspiration v 2 (upto 12_500_000 3);
  Vox_iarray.at_get evapotranspiration.tests 3; step evapotranspiration v 3 (upto 14_500_000 2);
  first_label_def evapotranspiration (Value v) 4; worst_test_def evapotranspiration 4

let (ph_ok @ total) (v : int) : {u : unit | first_label ph (Value v) 0 = Default_rule.ph v && worst_test ph 0 = 5} =
  Default_rule.ph_def v;
  Vox_iarray.at_get ph.tests 0; step ph v 0 (upto 46_000 5);
  Vox_iarray.at_get ph.tests 1; step ph v 1 (upto 55_000 2);
  Vox_iarray.at_get ph.tests 2; step ph v 2 (under 72_000 1);
  Vox_iarray.at_get ph.tests 3; step ph v 3 (under 74_000 2);
  Vox_iarray.at_get ph.tests 4; step ph v 4 (under 76_000 3);
  first_label_def ph (Value v) 5; worst_test_def ph 5

let (topsoil_carbon_ok @ total) (v : int) : {u : unit | first_label topsoil_carbon (Value v) 0 = Default_rule.topsoil_carbon v && worst_test topsoil_carbon 0 = 5} =
  Default_rule.topsoil_carbon_def v;
  Vox_iarray.at_get topsoil_carbon.tests 0; step topsoil_carbon v 0 (upto 6_000 4);
  Vox_iarray.at_get topsoil_carbon.tests 1; step topsoil_carbon v 1 (upto 10_000 3);
  Vox_iarray.at_get topsoil_carbon.tests 2; step topsoil_carbon v 2 (upto 20_000 2);
  Vox_iarray.at_get topsoil_carbon.tests 3; step topsoil_carbon v 3 (under 37_100 1);
  first_label_def topsoil_carbon (Value v) 4; worst_test_def topsoil_carbon 4

let (topsoil_cec_ok @ total) (v : int) : {u : unit | first_label topsoil_cec (Value v) 0 = Default_rule.topsoil_cec v && worst_test topsoil_cec 0 = 5} =
  Default_rule.topsoil_cec_def v;
  Vox_iarray.at_get topsoil_cec.tests 0; step topsoil_cec v 0 (upto 50_000 4);
  Vox_iarray.at_get topsoil_cec.tests 1; step topsoil_cec v 1 (upto 100_000 3);
  Vox_iarray.at_get topsoil_cec.tests 2; step topsoil_cec v 2 (upto 130_000 2);
  Vox_iarray.at_get topsoil_cec.tests 3; step topsoil_cec v 3 (under 260_000 1);
  first_label_def topsoil_cec (Value v) 4; worst_test_def topsoil_cec 4

let (topsoil_density_ok @ total) (v : int) : {u : unit | first_label topsoil_density (Value v) 0 = Default_rule.topsoil_density v && worst_test topsoil_density 0 = 4} =
  Default_rule.topsoil_density_def v;
  Vox_iarray.at_get topsoil_density.tests 0; step topsoil_density v 0 (under 14_000 1);
  Vox_iarray.at_get topsoil_density.tests 1; step topsoil_density v 1 (under 14_400 2);
  Vox_iarray.at_get topsoil_density.tests 2; step topsoil_density v 2 (under 14_800 3);
  first_label_def topsoil_density (Value v) 3; worst_test_def topsoil_density 3

let (subsoil_carbon_ok @ total) (v : int) : {u : unit | first_label subsoil_carbon (Value v) 0 = Default_rule.subsoil_carbon v && worst_test subsoil_carbon 0 = 5} =
  Default_rule.subsoil_carbon_def v;
  Vox_iarray.at_get subsoil_carbon.tests 0; step subsoil_carbon v 0 (upto 2_000 4);
  Vox_iarray.at_get subsoil_carbon.tests 1; step subsoil_carbon v 1 (upto 4_000 3);
  Vox_iarray.at_get subsoil_carbon.tests 2; step subsoil_carbon v 2 (upto 6_000 2);
  Vox_iarray.at_get subsoil_carbon.tests 3; step subsoil_carbon v 3 (under 10_300 1);
  first_label_def subsoil_carbon (Value v) 4; worst_test_def subsoil_carbon 4

let (subsoil_cec_ok @ total) (v : int) : {u : unit | first_label subsoil_cec (Value v) 0 = Default_rule.subsoil_cec v && worst_test subsoil_cec 0 = 4} =
  Default_rule.subsoil_cec_def v;
  Vox_iarray.at_get subsoil_cec.tests 0; step subsoil_cec v 0 (upto 10_000 4);
  Vox_iarray.at_get subsoil_cec.tests 1; step subsoil_cec v 1 (upto 50_000 3);
  Vox_iarray.at_get subsoil_cec.tests 2; step subsoil_cec v 2 (upto 100_000 2);
  first_label_def subsoil_cec (Value v) 3; worst_test_def subsoil_cec 3

let (subsoil_density_ok @ total) (v : int) : {u : unit | first_label subsoil_density (Value v) 0 = Default_rule.subsoil_density v && worst_test subsoil_density 0 = 5} =
  Default_rule.subsoil_density_def v;
  Vox_iarray.at_get subsoil_density.tests 0; step subsoil_density v 0 (under 12_000 1);
  Vox_iarray.at_get subsoil_density.tests 1; step subsoil_density v 1 (under 14_000 2);
  Vox_iarray.at_get subsoil_density.tests 2; step subsoil_density v 2 (under 15_800 3);
  Vox_iarray.at_get subsoil_density.tests 3; step subsoil_density v 3 (under 16_600 4);
  first_label_def subsoil_density (Value v) 4; worst_test_def subsoil_density 4

let (elevation_ok @ total) (v : int) : {u : unit | first_label elevation (Value v) 0 = Default_rule.elevation v && worst_test elevation 0 = 5} =
  Default_rule.elevation_def v;
  Vox_iarray.at_get elevation.tests 0; step elevation v 0 (under 15_000_000 1);
  Vox_iarray.at_get elevation.tests 1; step elevation v 1 (under 22_000_000 2);
  Vox_iarray.at_get elevation.tests 2; step elevation v 2 (under 35_000_000 3);
  Vox_iarray.at_get elevation.tests 3; step elevation v 3 (under 45_000_000 4);
  first_label_def elevation (Value v) 4; worst_test_def elevation 4

let (slope_ok @ total) (v : int) : {u : unit | first_label slope (Value v) 0 = Default_rule.slope v && worst_test slope 0 = 5} =
  Default_rule.slope_def v;
  Vox_iarray.at_get slope.tests 0; step slope v 0 (under 0 unlisted);
  Vox_iarray.at_get slope.tests 1; step slope v 1 (under 50_000 1);
  Vox_iarray.at_get slope.tests 2; step slope v 2 (under 100_000 2);
  Vox_iarray.at_get slope.tests 3; step slope v 3 (under 150_000 3);
  Vox_iarray.at_get slope.tests 4; step slope v 4 (under 200_000 4);
  first_label_def slope (Value v) 5; worst_test_def slope 5

let (aspect_ok @ total) (v : int) : {u : unit | first_label aspect (Value v) 0 = Default_rule.aspect v && worst_test aspect 0 = 3} =
  Default_rule.aspect_def v;
  Vox_iarray.at_get aspect.tests 0; step aspect v 0 (under 0 unlisted);
  Vox_iarray.at_get aspect.tests 1; step aspect v 1 (under 675_000 3);
  Vox_iarray.at_get aspect.tests 2; step aspect v 2 (under 2_925_000 1);
  Vox_iarray.at_get aspect.tests 3; step aspect v 3 (upto 3_600_000 3);
  first_label_def aspect (Value v) 4; worst_test_def aspect 4

let (ndvi_ok @ total) (v : int) : {u : unit | first_label ndvi (Value v) 0 = Default_rule.ndvi v && worst_test ndvi 0 = 5} =
  Default_rule.ndvi_def v;
  Vox_iarray.at_get ndvi.tests 0; step ndvi v 0 (upto 1_000 5);
  Vox_iarray.at_get ndvi.tests 1; step ndvi v 1 (upto 2_000 4);
  Vox_iarray.at_get ndvi.tests 2; step ndvi v 2 (upto 4_000 3);
  Vox_iarray.at_get ndvi.tests 3; step ndvi v 3 (upto 6_000 2);
  Vox_iarray.at_get ndvi.tests 4; step ndvi v 4 (upto 9_000 1);
  first_label_def ndvi (Value v) 5; worst_test_def ndvi 5

(* {2 Distances}  The three tables are one. *)

module Further = struct
  open Bigint
  let (squares @ total) (m : {m : t | of_int 0 <= m}) (l : {l : t | m <= l}) : {u : unit | m * m <= l * l} = ()
end

let (far_step @ total) (n : int) (a : int) (k : int) (m : {m : int | 0 <= m && m <= 10_000}) (s : {s : test | s.limit = 10_000 * m && not s.included
      && (match Vox_iarray.at metres_away.tests k with Some a -> a === s | None -> false)}) :
    {u : unit | first_label metres_away (Distance (n, a)) k
      = (if Default_rule.Metres.at_least n a m then first_label metres_away (Distance (n, a)) (k + 1) else s.label)
      && first_label metres_away Nowhere k = first_label metres_away Nowhere (k + 1)
      && worst_test metres_away k = (if s.label < worst_test metres_away (k + 1) then worst_test metres_away (k + 1) else s.label)} =
  let q = Distance (n, a) in
  first_label_def metres_away q k; holds_def s q; below_def q s.limit; metres_def s.limit;
  first_label_def metres_away Nowhere k; holds_def s Nowhere; below_def Nowhere s.limit; equal_to_def Nowhere s.limit;
  Exact.nearer_def n a m; Default_rule.Metres.at_least_def n a m;
  worst_test_def metres_away k; larger_def s.label (worst_test metres_away (k + 1));
  Vox_iarray.at_outside metres_away.tests k; Vox_iarray.at_get metres_away.tests k

let (further @ total) (n : int) (a : int) (m : {m : int | 0 <= m}) (l : {l : int | m <= l && l <= 10_000}) :
    {u : unit | Default_rule.Metres.at_least n a m || not (Default_rule.Metres.at_least n a l)} =
  Default_rule.Metres.at_least_def n a m; Default_rule.Metres.at_least_def n a l; Further.squares (Bigint.of_int m) (Bigint.of_int l)

let (metres_ok @ total) (n : int) (a : int) :
    {u : unit | first_label metres_away (Distance (n, a)) 0 = Default_rule.distance n a
      && first_label metres_away Nowhere 0 = 5 && worst_test metres_away 0 = 5} =
  Default_rule.distance_def n a;
  Vox_iarray.at_get metres_away.tests 0; far_step n a 0 60 (under 600_000 1);
  Vox_iarray.at_get metres_away.tests 1; far_step n a 1 120 (under 1_200_000 2);
  Vox_iarray.at_get metres_away.tests 2; far_step n a 2 180 (under 1_800_000 3);
  Vox_iarray.at_get metres_away.tests 3; far_step n a 3 240 (under 2_400_000 4);
  first_label_def metres_away (Distance (n, a)) 4; first_label_def metres_away Nowhere 4; worst_test_def metres_away 4;
  further n a 60 120; further n a 120 180; further n a 180 240

(* {2 Codes} *)

let (code_step @ total) (t : line iarray) (c : int) (k : int) (s : {s : line | match Vox_iarray.at t k with Some a -> a === s | None -> false}) :
    {u : unit | code_label t c k = (if s.code = c then s.gives else code_label t c (k + 1))
      && worst_line t k = (if s.gives < worst_line t (k + 1) then worst_line t (k + 1) else s.gives)
      && lines_ok t k = (0 <= s.code && s.code <= 255 && 1 <= s.gives && s.gives <= 5 && code_label t s.code (k + 1) = -1
        && lines_ok t (k + 1))} =
  code_label_def t c k; worst_line_def t k; larger_def s.gives (worst_line t (k + 1)); lines_ok_def t k; label_ok_def s.gives;
  Vox_iarray.at_outside t k; Vox_iarray.at_get t k

let (topsoil_texture_ok @ total) (c : int) : {u : unit | code_label topsoil_texture_lines c 0 = Default_rule.code 0 c && worst_line topsoil_texture_lines 0 = 5} =
  Default_rule.code_def 0 c;
  Vox_iarray.at_get topsoil_texture_lines 0; code_step topsoil_texture_lines c 0 (line 0 5);
  Vox_iarray.at_get topsoil_texture_lines 1; code_step topsoil_texture_lines c 1 (line 1 3);
  Vox_iarray.at_get topsoil_texture_lines 2; code_step topsoil_texture_lines c 2 (line 2 2);
  Vox_iarray.at_get topsoil_texture_lines 3; code_step topsoil_texture_lines c 3 (line 3 1);
  code_label_def topsoil_texture_lines c 4; worst_line_def topsoil_texture_lines 4

let (subsoil_texture_ok @ total) (c : int) : {u : unit | code_label subsoil_texture_lines c 0 = Default_rule.code 1 c && worst_line subsoil_texture_lines 0 = 5} =
  Default_rule.code_def 1 c;
  Vox_iarray.at_get subsoil_texture_lines 0; code_step subsoil_texture_lines c 0 (line 0 5);
  Vox_iarray.at_get subsoil_texture_lines 1; code_step subsoil_texture_lines c 1 (line 1 3);
  Vox_iarray.at_get subsoil_texture_lines 2; code_step subsoil_texture_lines c 2 (line 2 5);
  Vox_iarray.at_get subsoil_texture_lines 3; code_step subsoil_texture_lines c 3 (line 3 3);
  Vox_iarray.at_get subsoil_texture_lines 4; code_step subsoil_texture_lines c 4 (line 4 2);
  Vox_iarray.at_get subsoil_texture_lines 5; code_step subsoil_texture_lines c 5 (line 5 1);
  Vox_iarray.at_get subsoil_texture_lines 6; code_step subsoil_texture_lines c 6 (line 6 5);
  Vox_iarray.at_get subsoil_texture_lines 7; code_step subsoil_texture_lines c 7 (line 7 1);
  Vox_iarray.at_get subsoil_texture_lines 8; code_step subsoil_texture_lines c 8 (line 8 5);
  Vox_iarray.at_get subsoil_texture_lines 9; code_step subsoil_texture_lines c 9 (line 9 1);
  Vox_iarray.at_get subsoil_texture_lines 10; code_step subsoil_texture_lines c 10 (line 10 3);
  Vox_iarray.at_get subsoil_texture_lines 11; code_step subsoil_texture_lines c 11 (line 11 5);
  Vox_iarray.at_get subsoil_texture_lines 12; code_step subsoil_texture_lines c 12 (line 12 2);
  Vox_iarray.at_get subsoil_texture_lines 13; code_step subsoil_texture_lines c 13 (line 13 5);
  code_label_def subsoil_texture_lines c 14; worst_line_def subsoil_texture_lines 14

let (drainage_ok @ total) (c : int) : {u : unit | code_label drainage_lines c 0 = Default_rule.code 2 c && worst_line drainage_lines 0 = 4} =
  Default_rule.code_def 2 c;
  Vox_iarray.at_get drainage_lines 0; code_step drainage_lines c 0 (line 0 4);
  Vox_iarray.at_get drainage_lines 1; code_step drainage_lines c 1 (line 1 4);
  Vox_iarray.at_get drainage_lines 2; code_step drainage_lines c 2 (line 2 3);
  Vox_iarray.at_get drainage_lines 3; code_step drainage_lines c 3 (line 3 2);
  Vox_iarray.at_get drainage_lines 4; code_step drainage_lines c 4 (line 4 1);
  Vox_iarray.at_get drainage_lines 5; code_step drainage_lines c 5 (line 5 2);
  Vox_iarray.at_get drainage_lines 6; code_step drainage_lines c 6 (line 6 2);
  code_label_def drainage_lines c 7; worst_line_def drainage_lines 7

let (water_ok @ total) (c : int) : {u : unit | code_label water_lines c 0 = Default_rule.code 3 c && worst_line water_lines 0 = 5} =
  Default_rule.code_def 3 c;
  Vox_iarray.at_get water_lines 0; code_step water_lines c 0 (line 0 5);
  Vox_iarray.at_get water_lines 1; code_step water_lines c 1 (line 1 1);
  Vox_iarray.at_get water_lines 2; code_step water_lines c 2 (line 2 1);
  Vox_iarray.at_get water_lines 3; code_step water_lines c 3 (line 3 2);
  Vox_iarray.at_get water_lines 4; code_step water_lines c 4 (line 4 2);
  Vox_iarray.at_get water_lines 5; code_step water_lines c 5 (line 5 3);
  Vox_iarray.at_get water_lines 6; code_step water_lines c 6 (line 6 4);
  Vox_iarray.at_get water_lines 7; code_step water_lines c 7 (line 7 5);
  code_label_def water_lines c 8; worst_line_def water_lines 8

let (land_cover_ok @ total) (c : int) : {u : unit | code_label land_cover_lines c 0 = Default_rule.code 4 c && worst_line land_cover_lines 0 = 5} =
  Default_rule.code_def 4 c;
  Vox_iarray.at_get land_cover_lines 0; code_step land_cover_lines c 0 (line 0 5);
  Vox_iarray.at_get land_cover_lines 1; code_step land_cover_lines c 1 (line 1 5);
  Vox_iarray.at_get land_cover_lines 2; code_step land_cover_lines c 2 (line 2 5);
  Vox_iarray.at_get land_cover_lines 3; code_step land_cover_lines c 3 (line 3 5);
  Vox_iarray.at_get land_cover_lines 4; code_step land_cover_lines c 4 (line 4 5);
  Vox_iarray.at_get land_cover_lines 5; code_step land_cover_lines c 5 (line 5 5);
  Vox_iarray.at_get land_cover_lines 6; code_step land_cover_lines c 6 (line 6 5);
  Vox_iarray.at_get land_cover_lines 7; code_step land_cover_lines c 7 (line 7 1);
  Vox_iarray.at_get land_cover_lines 8; code_step land_cover_lines c 8 (line 8 5);
  Vox_iarray.at_get land_cover_lines 9; code_step land_cover_lines c 9 (line 9 5);
  Vox_iarray.at_get land_cover_lines 10; code_step land_cover_lines c 10 (line 10 5);
  Vox_iarray.at_get land_cover_lines 11; code_step land_cover_lines c 11 (line 11 5);
  Vox_iarray.at_get land_cover_lines 12; code_step land_cover_lines c 12 (line 12 1);
  code_label_def land_cover_lines c 13; worst_line_def land_cover_lines 13

(* {1 The profile is accepted} *)

(* Line [j] has code [j], from [k] on. *)
let[@def] rec numbered (t : line iarray) (k : int) =
  if 0 <= k && k < Iarray.length t then
    (match Vox_iarray.at t k with Some l -> l.code = k && 1 <= l.gives && l.gives <= 5 | None -> false) && numbered t (k + 1)
  else true
[@@decreases let k : int = k in if 0 <= k && k < Iarray.length t then Iarray.length t - k else 0]

let rec (no_earlier @ total) (t : line iarray) (c : int) (k : {k : int | c < k && 0 <= k && numbered t k}) : {u : unit | code_label t c k = -1} =
  numbered_def t k; code_label_def t c k;
  if k < Iarray.length t then begin Vox_iarray.at_get t k; no_earlier t c (k + 1) end else ()
[@@decreases let k : int = k in if k < Iarray.length t then Iarray.length t - k else 0]

let rec (numbered_ok @ total) (t : {t : line iarray | Iarray.length t <= 256}) (k : {k : int | 0 <= k && numbered t k}) : {u : unit | lines_ok t k} =
  numbered_def t k; lines_ok_def t k;
  if k < Iarray.length t then begin
    let l = Iarray.Refined.get t k in
    Vox_iarray.at_get t k; label_ok_def l.gives; no_earlier t k (k + 1); numbered_ok t (k + 1) end else ()
[@@decreases let k : int = k in if k < Iarray.length t then Iarray.length t - k else 0]

(* The tests of [t] from [k] on are in order. *)
let (rises @ total) (t : table) (far : bool) (k : {k : int | 0 <= k}) (s : {s : test | match Vox_iarray.at t.tests k with Some a -> a === s | None -> false}) :
    {u : unit | tests_ok t.tests far k = (limit_ok far s.limit && ((1 <= s.label && s.label <= 5) || s.label = -1)
      && (match Vox_iarray.at t.tests (k + 1) with Some m -> s.limit < m.limit | None -> true) && tests_ok t.tests far (k + 1))} =
  tests_ok_def t.tests far k; label_ok_def s.label;
  Vox_iarray.at_outside t.tests k; Vox_iarray.at_get t.tests k; Vox_iarray.at_outside t.tests (k + 1);
  if k + 1 < Iarray.length t.tests then Vox_iarray.at_get t.tests (k + 1) else ()

let (near_limit @ total) (v : {v : int | -1_000_000_000 <= v && v <= 1_000_000_000}) : {u : unit | limit_ok false v} =
  limit_ok_def false v; value_ok_def v

let (far_limit @ total) (m : {m : int | 0 <= m && m <= 10_000}) : {u : unit | limit_ok true (10_000 * m)} =
  let v = 10_000 * m in limit_ok_def true v; value_ok_def v; metres_def v

let (rain_sound @ total) (_ : unit) : {u : unit | table_ok rain false} =
  table_ok_def rain false; label_ok_def rain.otherwise; rain_ok 0; tests_ok_def rain.tests false 4; Vox_iarray.at_outside rain.tests 4;
  Vox_iarray.at_get rain.tests 0; near_limit 10_000_000; rises rain false 0 (upto 10_000_000 5);
  Vox_iarray.at_get rain.tests 1; near_limit 13_000_000; rises rain false 1 (upto 13_000_000 4);
  Vox_iarray.at_get rain.tests 2; near_limit 15_000_000; rises rain false 2 (upto 15_000_000 3);
  Vox_iarray.at_get rain.tests 3; near_limit 20_000_000; rises rain false 3 (upto 20_000_000 2)

let (temperature_sound @ total) (_ : unit) : {u : unit | table_ok temperature false} =
  table_ok_def temperature false; label_ok_def temperature.otherwise; temperature_ok 0; tests_ok_def temperature.tests false 4; Vox_iarray.at_outside temperature.tests 4;
  Vox_iarray.at_get temperature.tests 0; near_limit 50_000; rises temperature false 0 (upto 50_000 5);
  Vox_iarray.at_get temperature.tests 1; near_limit 100_000; rises temperature false 1 (upto 100_000 4);
  Vox_iarray.at_get temperature.tests 2; near_limit 150_000; rises temperature false 2 (upto 150_000 3);
  Vox_iarray.at_get temperature.tests 3; near_limit 200_000; rises temperature false 3 (upto 200_000 2)

let (aridity_sound @ total) (_ : unit) : {u : unit | table_ok aridity false} =
  table_ok_def aridity false; label_ok_def aridity.otherwise; aridity_ok 0; tests_ok_def aridity.tests false 4; Vox_iarray.at_outside aridity.tests 4;
  Vox_iarray.at_get aridity.tests 0; near_limit 50_000_000; rises aridity false 0 (upto 50_000_000 5);
  Vox_iarray.at_get aridity.tests 1; near_limit 100_000_000; rises aridity false 1 (upto 100_000_000 4);
  Vox_iarray.at_get aridity.tests 2; near_limit 150_000_000; rises aridity false 2 (upto 150_000_000 3);
  Vox_iarray.at_get aridity.tests 3; near_limit 350_000_000; rises aridity false 3 (upto 350_000_000 2)

let (evapotranspiration_sound @ total) (_ : unit) : {u : unit | table_ok evapotranspiration false} =
  table_ok_def evapotranspiration false; label_ok_def evapotranspiration.otherwise; evapotranspiration_ok 0; tests_ok_def evapotranspiration.tests false 4; Vox_iarray.at_outside evapotranspiration.tests 4;
  Vox_iarray.at_get evapotranspiration.tests 0; near_limit 10_000_000; rises evapotranspiration false 0 (upto 10_000_000 5);
  Vox_iarray.at_get evapotranspiration.tests 1; near_limit 11_000_000; rises evapotranspiration false 1 (upto 11_000_000 4);
  Vox_iarray.at_get evapotranspiration.tests 2; near_limit 12_500_000; rises evapotranspiration false 2 (upto 12_500_000 3);
  Vox_iarray.at_get evapotranspiration.tests 3; near_limit 14_500_000; rises evapotranspiration false 3 (upto 14_500_000 2)

let (ph_sound @ total) (_ : unit) : {u : unit | table_ok ph false} =
  table_ok_def ph false; label_ok_def ph.otherwise; ph_ok 0; tests_ok_def ph.tests false 5; Vox_iarray.at_outside ph.tests 5;
  Vox_iarray.at_get ph.tests 0; near_limit 46_000; rises ph false 0 (upto 46_000 5);
  Vox_iarray.at_get ph.tests 1; near_limit 55_000; rises ph false 1 (upto 55_000 2);
  Vox_iarray.at_get ph.tests 2; near_limit 72_000; rises ph false 2 (under 72_000 1);
  Vox_iarray.at_get ph.tests 3; near_limit 74_000; rises ph false 3 (under 74_000 2);
  Vox_iarray.at_get ph.tests 4; near_limit 76_000; rises ph false 4 (under 76_000 3)

let (topsoil_carbon_sound @ total) (_ : unit) : {u : unit | table_ok topsoil_carbon false} =
  table_ok_def topsoil_carbon false; label_ok_def topsoil_carbon.otherwise; topsoil_carbon_ok 0; tests_ok_def topsoil_carbon.tests false 4; Vox_iarray.at_outside topsoil_carbon.tests 4;
  Vox_iarray.at_get topsoil_carbon.tests 0; near_limit 6_000; rises topsoil_carbon false 0 (upto 6_000 4);
  Vox_iarray.at_get topsoil_carbon.tests 1; near_limit 10_000; rises topsoil_carbon false 1 (upto 10_000 3);
  Vox_iarray.at_get topsoil_carbon.tests 2; near_limit 20_000; rises topsoil_carbon false 2 (upto 20_000 2);
  Vox_iarray.at_get topsoil_carbon.tests 3; near_limit 37_100; rises topsoil_carbon false 3 (under 37_100 1)

let (topsoil_cec_sound @ total) (_ : unit) : {u : unit | table_ok topsoil_cec false} =
  table_ok_def topsoil_cec false; label_ok_def topsoil_cec.otherwise; topsoil_cec_ok 0; tests_ok_def topsoil_cec.tests false 4; Vox_iarray.at_outside topsoil_cec.tests 4;
  Vox_iarray.at_get topsoil_cec.tests 0; near_limit 50_000; rises topsoil_cec false 0 (upto 50_000 4);
  Vox_iarray.at_get topsoil_cec.tests 1; near_limit 100_000; rises topsoil_cec false 1 (upto 100_000 3);
  Vox_iarray.at_get topsoil_cec.tests 2; near_limit 130_000; rises topsoil_cec false 2 (upto 130_000 2);
  Vox_iarray.at_get topsoil_cec.tests 3; near_limit 260_000; rises topsoil_cec false 3 (under 260_000 1)

let (topsoil_density_sound @ total) (_ : unit) : {u : unit | table_ok topsoil_density false} =
  table_ok_def topsoil_density false; label_ok_def topsoil_density.otherwise; topsoil_density_ok 0; tests_ok_def topsoil_density.tests false 3; Vox_iarray.at_outside topsoil_density.tests 3;
  Vox_iarray.at_get topsoil_density.tests 0; near_limit 14_000; rises topsoil_density false 0 (under 14_000 1);
  Vox_iarray.at_get topsoil_density.tests 1; near_limit 14_400; rises topsoil_density false 1 (under 14_400 2);
  Vox_iarray.at_get topsoil_density.tests 2; near_limit 14_800; rises topsoil_density false 2 (under 14_800 3)

let (subsoil_carbon_sound @ total) (_ : unit) : {u : unit | table_ok subsoil_carbon false} =
  table_ok_def subsoil_carbon false; label_ok_def subsoil_carbon.otherwise; subsoil_carbon_ok 0; tests_ok_def subsoil_carbon.tests false 4; Vox_iarray.at_outside subsoil_carbon.tests 4;
  Vox_iarray.at_get subsoil_carbon.tests 0; near_limit 2_000; rises subsoil_carbon false 0 (upto 2_000 4);
  Vox_iarray.at_get subsoil_carbon.tests 1; near_limit 4_000; rises subsoil_carbon false 1 (upto 4_000 3);
  Vox_iarray.at_get subsoil_carbon.tests 2; near_limit 6_000; rises subsoil_carbon false 2 (upto 6_000 2);
  Vox_iarray.at_get subsoil_carbon.tests 3; near_limit 10_300; rises subsoil_carbon false 3 (under 10_300 1)

let (subsoil_cec_sound @ total) (_ : unit) : {u : unit | table_ok subsoil_cec false} =
  table_ok_def subsoil_cec false; label_ok_def subsoil_cec.otherwise; subsoil_cec_ok 0; tests_ok_def subsoil_cec.tests false 3; Vox_iarray.at_outside subsoil_cec.tests 3;
  Vox_iarray.at_get subsoil_cec.tests 0; near_limit 10_000; rises subsoil_cec false 0 (upto 10_000 4);
  Vox_iarray.at_get subsoil_cec.tests 1; near_limit 50_000; rises subsoil_cec false 1 (upto 50_000 3);
  Vox_iarray.at_get subsoil_cec.tests 2; near_limit 100_000; rises subsoil_cec false 2 (upto 100_000 2)

let (subsoil_density_sound @ total) (_ : unit) : {u : unit | table_ok subsoil_density false} =
  table_ok_def subsoil_density false; label_ok_def subsoil_density.otherwise; subsoil_density_ok 0; tests_ok_def subsoil_density.tests false 4; Vox_iarray.at_outside subsoil_density.tests 4;
  Vox_iarray.at_get subsoil_density.tests 0; near_limit 12_000; rises subsoil_density false 0 (under 12_000 1);
  Vox_iarray.at_get subsoil_density.tests 1; near_limit 14_000; rises subsoil_density false 1 (under 14_000 2);
  Vox_iarray.at_get subsoil_density.tests 2; near_limit 15_800; rises subsoil_density false 2 (under 15_800 3);
  Vox_iarray.at_get subsoil_density.tests 3; near_limit 16_600; rises subsoil_density false 3 (under 16_600 4)

let (elevation_sound @ total) (_ : unit) : {u : unit | table_ok elevation false} =
  table_ok_def elevation false; label_ok_def elevation.otherwise; elevation_ok 0; tests_ok_def elevation.tests false 4; Vox_iarray.at_outside elevation.tests 4;
  Vox_iarray.at_get elevation.tests 0; near_limit 15_000_000; rises elevation false 0 (under 15_000_000 1);
  Vox_iarray.at_get elevation.tests 1; near_limit 22_000_000; rises elevation false 1 (under 22_000_000 2);
  Vox_iarray.at_get elevation.tests 2; near_limit 35_000_000; rises elevation false 2 (under 35_000_000 3);
  Vox_iarray.at_get elevation.tests 3; near_limit 45_000_000; rises elevation false 3 (under 45_000_000 4)

let (slope_sound @ total) (_ : unit) : {u : unit | table_ok slope false} =
  table_ok_def slope false; label_ok_def slope.otherwise; slope_ok 0; tests_ok_def slope.tests false 5; Vox_iarray.at_outside slope.tests 5;
  Vox_iarray.at_get slope.tests 0; near_limit 0; rises slope false 0 (under 0 unlisted);
  Vox_iarray.at_get slope.tests 1; near_limit 50_000; rises slope false 1 (under 50_000 1);
  Vox_iarray.at_get slope.tests 2; near_limit 100_000; rises slope false 2 (under 100_000 2);
  Vox_iarray.at_get slope.tests 3; near_limit 150_000; rises slope false 3 (under 150_000 3);
  Vox_iarray.at_get slope.tests 4; near_limit 200_000; rises slope false 4 (under 200_000 4)

let (aspect_sound @ total) (_ : unit) : {u : unit | table_ok aspect false} =
  table_ok_def aspect false; label_ok_def aspect.otherwise; aspect_ok 0; tests_ok_def aspect.tests false 4; Vox_iarray.at_outside aspect.tests 4;
  Vox_iarray.at_get aspect.tests 0; near_limit 0; rises aspect false 0 (under 0 unlisted);
  Vox_iarray.at_get aspect.tests 1; near_limit 675_000; rises aspect false 1 (under 675_000 3);
  Vox_iarray.at_get aspect.tests 2; near_limit 2_925_000; rises aspect false 2 (under 2_925_000 1);
  Vox_iarray.at_get aspect.tests 3; near_limit 3_600_000; rises aspect false 3 (upto 3_600_000 3)

let (ndvi_sound @ total) (_ : unit) : {u : unit | table_ok ndvi false} =
  table_ok_def ndvi false; label_ok_def ndvi.otherwise; ndvi_ok 0; tests_ok_def ndvi.tests false 5; Vox_iarray.at_outside ndvi.tests 5;
  Vox_iarray.at_get ndvi.tests 0; near_limit 1_000; rises ndvi false 0 (upto 1_000 5);
  Vox_iarray.at_get ndvi.tests 1; near_limit 2_000; rises ndvi false 1 (upto 2_000 4);
  Vox_iarray.at_get ndvi.tests 2; near_limit 4_000; rises ndvi false 2 (upto 4_000 3);
  Vox_iarray.at_get ndvi.tests 3; near_limit 6_000; rises ndvi false 3 (upto 6_000 2);
  Vox_iarray.at_get ndvi.tests 4; near_limit 9_000; rises ndvi false 4 (upto 9_000 1)

let (metres_away_sound @ total) (_ : unit) : {u : unit | table_ok metres_away true} =
  table_ok_def metres_away true; label_ok_def metres_away.otherwise; metres_ok 0 1; tests_ok_def metres_away.tests true 4; Vox_iarray.at_outside metres_away.tests 4;
  Vox_iarray.at_get metres_away.tests 0; far_limit 60; rises metres_away true 0 (under 600_000 1);
  Vox_iarray.at_get metres_away.tests 1; far_limit 120; rises metres_away true 1 (under 1_200_000 2);
  Vox_iarray.at_get metres_away.tests 2; far_limit 180; rises metres_away true 2 (under 1_800_000 3);
  Vox_iarray.at_get metres_away.tests 3; far_limit 240; rises metres_away true 3 (under 2_400_000 4)

let (topsoil_texture_sound @ total) (_ : unit) : {u : unit | lines_ok topsoil_texture_lines 0} =
  Vox_iarray.at_get topsoil_texture_lines 0; numbered_def topsoil_texture_lines 0;  Vox_iarray.at_get topsoil_texture_lines 1; numbered_def topsoil_texture_lines 1;
  Vox_iarray.at_get topsoil_texture_lines 2; numbered_def topsoil_texture_lines 2;  Vox_iarray.at_get topsoil_texture_lines 3; numbered_def topsoil_texture_lines 3;
  numbered_def topsoil_texture_lines 4; numbered_ok topsoil_texture_lines 0

let (subsoil_texture_sound @ total) (_ : unit) : {u : unit | lines_ok subsoil_texture_lines 0} =
  Vox_iarray.at_get subsoil_texture_lines 0; numbered_def subsoil_texture_lines 0;  Vox_iarray.at_get subsoil_texture_lines 1; numbered_def subsoil_texture_lines 1;
  Vox_iarray.at_get subsoil_texture_lines 2; numbered_def subsoil_texture_lines 2;  Vox_iarray.at_get subsoil_texture_lines 3; numbered_def subsoil_texture_lines 3;
  Vox_iarray.at_get subsoil_texture_lines 4; numbered_def subsoil_texture_lines 4;  Vox_iarray.at_get subsoil_texture_lines 5; numbered_def subsoil_texture_lines 5;
  Vox_iarray.at_get subsoil_texture_lines 6; numbered_def subsoil_texture_lines 6;  Vox_iarray.at_get subsoil_texture_lines 7; numbered_def subsoil_texture_lines 7;
  Vox_iarray.at_get subsoil_texture_lines 8; numbered_def subsoil_texture_lines 8;  Vox_iarray.at_get subsoil_texture_lines 9; numbered_def subsoil_texture_lines 9;
  Vox_iarray.at_get subsoil_texture_lines 10; numbered_def subsoil_texture_lines 10;  Vox_iarray.at_get subsoil_texture_lines 11; numbered_def subsoil_texture_lines 11;
  Vox_iarray.at_get subsoil_texture_lines 12; numbered_def subsoil_texture_lines 12;  Vox_iarray.at_get subsoil_texture_lines 13; numbered_def subsoil_texture_lines 13;
  numbered_def subsoil_texture_lines 14; numbered_ok subsoil_texture_lines 0

let (drainage_sound @ total) (_ : unit) : {u : unit | lines_ok drainage_lines 0} =
  Vox_iarray.at_get drainage_lines 0; numbered_def drainage_lines 0;  Vox_iarray.at_get drainage_lines 1; numbered_def drainage_lines 1;
  Vox_iarray.at_get drainage_lines 2; numbered_def drainage_lines 2;  Vox_iarray.at_get drainage_lines 3; numbered_def drainage_lines 3;
  Vox_iarray.at_get drainage_lines 4; numbered_def drainage_lines 4;  Vox_iarray.at_get drainage_lines 5; numbered_def drainage_lines 5;
  Vox_iarray.at_get drainage_lines 6; numbered_def drainage_lines 6;
  numbered_def drainage_lines 7; numbered_ok drainage_lines 0

let (water_sound @ total) (_ : unit) : {u : unit | lines_ok water_lines 0} =
  Vox_iarray.at_get water_lines 0; numbered_def water_lines 0;  Vox_iarray.at_get water_lines 1; numbered_def water_lines 1;
  Vox_iarray.at_get water_lines 2; numbered_def water_lines 2;  Vox_iarray.at_get water_lines 3; numbered_def water_lines 3;
  Vox_iarray.at_get water_lines 4; numbered_def water_lines 4;  Vox_iarray.at_get water_lines 5; numbered_def water_lines 5;
  Vox_iarray.at_get water_lines 6; numbered_def water_lines 6;  Vox_iarray.at_get water_lines 7; numbered_def water_lines 7;
  numbered_def water_lines 8; numbered_ok water_lines 0

let (land_cover_sound @ total) (_ : unit) : {u : unit | lines_ok land_cover_lines 0} =
  Vox_iarray.at_get land_cover_lines 0; numbered_def land_cover_lines 0;  Vox_iarray.at_get land_cover_lines 1; numbered_def land_cover_lines 1;
  Vox_iarray.at_get land_cover_lines 2; numbered_def land_cover_lines 2;  Vox_iarray.at_get land_cover_lines 3; numbered_def land_cover_lines 3;
  Vox_iarray.at_get land_cover_lines 4; numbered_def land_cover_lines 4;  Vox_iarray.at_get land_cover_lines 5; numbered_def land_cover_lines 5;
  Vox_iarray.at_get land_cover_lines 6; numbered_def land_cover_lines 6;  Vox_iarray.at_get land_cover_lines 7; numbered_def land_cover_lines 7;
  Vox_iarray.at_get land_cover_lines 8; numbered_def land_cover_lines 8;  Vox_iarray.at_get land_cover_lines 9; numbered_def land_cover_lines 9;
  Vox_iarray.at_get land_cover_lines 10; numbered_def land_cover_lines 10;  Vox_iarray.at_get land_cover_lines 11; numbered_def land_cover_lines 11;
  Vox_iarray.at_get land_cover_lines 12; numbered_def land_cover_lines 12;
  numbered_def land_cover_lines 13; numbered_ok land_cover_lines 0

let (profile_sound @ total) (_ : unit) : {u : unit | profile_ok profile} =
  profile_ok_def profile;
  Vox_iarray.at_get tables 0; tables_ok_def tables 0; rain_sound ();
  Vox_iarray.at_get tables 1; tables_ok_def tables 1; temperature_sound ();
  Vox_iarray.at_get tables 2; tables_ok_def tables 2; aridity_sound ();
  Vox_iarray.at_get tables 3; tables_ok_def tables 3; evapotranspiration_sound ();
  Vox_iarray.at_get tables 4; tables_ok_def tables 4; ph_sound ();
  Vox_iarray.at_get tables 5; tables_ok_def tables 5; topsoil_carbon_sound ();
  Vox_iarray.at_get tables 6; tables_ok_def tables 6; topsoil_cec_sound ();
  Vox_iarray.at_get tables 7; tables_ok_def tables 7; topsoil_density_sound ();
  Vox_iarray.at_get tables 8; tables_ok_def tables 8; ph_sound ();
  Vox_iarray.at_get tables 9; tables_ok_def tables 9; subsoil_carbon_sound ();
  Vox_iarray.at_get tables 10; tables_ok_def tables 10; subsoil_cec_sound ();
  Vox_iarray.at_get tables 11; tables_ok_def tables 11; subsoil_density_sound ();
  Vox_iarray.at_get tables 12; tables_ok_def tables 12; elevation_sound ();
  Vox_iarray.at_get tables 13; tables_ok_def tables 13; slope_sound ();
  Vox_iarray.at_get tables 14; tables_ok_def tables 14; aspect_sound ();
  Vox_iarray.at_get tables 15; tables_ok_def tables 15; ndvi_sound ();
  Vox_iarray.at_get tables 16; tables_ok_def tables 16; metres_away_sound ();
  Vox_iarray.at_get tables 17; tables_ok_def tables 17; metres_away_sound ();
  Vox_iarray.at_get tables 18; tables_ok_def tables 18; metres_away_sound ();
  tables_ok_def tables 19;
  Vox_iarray.at_get lines 0; code_tables_ok_def lines 0; topsoil_texture_sound ();
  Vox_iarray.at_get lines 1; code_tables_ok_def lines 1; subsoil_texture_sound ();
  Vox_iarray.at_get lines 2; code_tables_ok_def lines 2; drainage_sound ();
  Vox_iarray.at_get lines 3; code_tables_ok_def lines 3; water_sound ();
  Vox_iarray.at_get lines 4; code_tables_ok_def lines 4; land_cover_sound ();
  code_tables_ok_def lines 5

(* {1 The weights}  Each by name, and each group adds up to 100. *)

let (weights_sound @ total) (total : total) :
    {u : unit | weights_ok total weights} =
  weights_ok_def total weights;
  group_ok_def total weights.climate 4; added_def weights.climate 0; added_def weights.climate 1; added_def weights.climate 2; added_def weights.climate 3; added_def weights.climate 4;
    numbers_ok_def weights.climate 0 100 0 0; numbers_ok_def weights.climate 0 100 0 1; numbers_ok_def weights.climate 0 100 0 2; numbers_ok_def weights.climate 0 100 0 3; numbers_ok_def weights.climate 0 100 0 4;
    Values.item_def weights.climate 0; Values.item_def weights.climate 1; Values.item_def weights.climate 2; Values.item_def weights.climate 3;
  group_ok_def total weights.topsoil 4; added_def weights.topsoil 0; added_def weights.topsoil 1; added_def weights.topsoil 2; added_def weights.topsoil 3; added_def weights.topsoil 4;
    numbers_ok_def weights.topsoil 0 100 0 0; numbers_ok_def weights.topsoil 0 100 0 1; numbers_ok_def weights.topsoil 0 100 0 2; numbers_ok_def weights.topsoil 0 100 0 3; numbers_ok_def weights.topsoil 0 100 0 4;
    Values.item_def weights.topsoil 0; Values.item_def weights.topsoil 1; Values.item_def weights.topsoil 2; Values.item_def weights.topsoil 3;
  group_ok_def total weights.subsoil 4; added_def weights.subsoil 0; added_def weights.subsoil 1; added_def weights.subsoil 2; added_def weights.subsoil 3; added_def weights.subsoil 4;
    numbers_ok_def weights.subsoil 0 100 0 0; numbers_ok_def weights.subsoil 0 100 0 1; numbers_ok_def weights.subsoil 0 100 0 2; numbers_ok_def weights.subsoil 0 100 0 3; numbers_ok_def weights.subsoil 0 100 0 4;
    Values.item_def weights.subsoil 0; Values.item_def weights.subsoil 1; Values.item_def weights.subsoil 2; Values.item_def weights.subsoil 3;
  group_ok_def total weights.rooting 4; added_def weights.rooting 0; added_def weights.rooting 1; added_def weights.rooting 2; added_def weights.rooting 3; added_def weights.rooting 4;
    numbers_ok_def weights.rooting 0 100 0 0; numbers_ok_def weights.rooting 0 100 0 1; numbers_ok_def weights.rooting 0 100 0 2; numbers_ok_def weights.rooting 0 100 0 3; numbers_ok_def weights.rooting 0 100 0 4;
    Values.item_def weights.rooting 0; Values.item_def weights.rooting 1; Values.item_def weights.rooting 2; Values.item_def weights.rooting 3;
  group_ok_def total weights.soil 5; added_def weights.soil 0; added_def weights.soil 1; added_def weights.soil 2; added_def weights.soil 3; added_def weights.soil 4; added_def weights.soil 5;
    numbers_ok_def weights.soil 0 100 0 0; numbers_ok_def weights.soil 0 100 0 1; numbers_ok_def weights.soil 0 100 0 2; numbers_ok_def weights.soil 0 100 0 3; numbers_ok_def weights.soil 0 100 0 4; numbers_ok_def weights.soil 0 100 0 5;
    Values.item_def weights.soil 0; Values.item_def weights.soil 1; Values.item_def weights.soil 2; Values.item_def weights.soil 3; Values.item_def weights.soil 4;
  group_ok_def total weights.topography 3; added_def weights.topography 0; added_def weights.topography 1; added_def weights.topography 2; added_def weights.topography 3;
    numbers_ok_def weights.topography 0 100 0 0; numbers_ok_def weights.topography 0 100 0 1; numbers_ok_def weights.topography 0 100 0 2; numbers_ok_def weights.topography 0 100 0 3;
    Values.item_def weights.topography 0; Values.item_def weights.topography 1; Values.item_def weights.topography 2;
  group_ok_def total weights.ecology 2; added_def weights.ecology 0; added_def weights.ecology 1; added_def weights.ecology 2;
    numbers_ok_def weights.ecology 0 100 0 0; numbers_ok_def weights.ecology 0 100 0 1; numbers_ok_def weights.ecology 0 100 0 2;
    Values.item_def weights.ecology 0; Values.item_def weights.ecology 1;
  group_ok_def total weights.distances 3; added_def weights.distances 0; added_def weights.distances 1; added_def weights.distances 2; added_def weights.distances 3;
    numbers_ok_def weights.distances 0 100 0 0; numbers_ok_def weights.distances 0 100 0 1; numbers_ok_def weights.distances 0 100 0 2; numbers_ok_def weights.distances 0 100 0 3;
    Values.item_def weights.distances 0; Values.item_def weights.distances 1; Values.item_def weights.distances 2;
  group_ok_def total weights.final 5; added_def weights.final 0; added_def weights.final 1; added_def weights.final 2; added_def weights.final 3; added_def weights.final 4; added_def weights.final 5;
    numbers_ok_def weights.final 0 100 0 0; numbers_ok_def weights.final 0 100 0 1; numbers_ok_def weights.final 0 100 0 2; numbers_ok_def weights.final 0 100 0 3; numbers_ok_def weights.final 0 100 0 4; numbers_ok_def weights.final 0 100 0 5;
    Values.item_def weights.final 0; Values.item_def weights.final 1; Values.item_def weights.final 2; Values.item_def weights.final 3; Values.item_def weights.final 4

(* The weight of each variable, and of each theme, as the rule names them. *)
let (weights_named @ total) (_ : unit) :
    {u : unit | let w = weights in let at = Values.item in
      at w.climate 0 = 35 && at w.climate 1 = 35 && at w.climate 2 = 15 && at w.climate 3 = 15 &&
      at w.topsoil 0 = 25 && at w.topsoil 1 = 25 && at w.topsoil 2 = 25 && at w.topsoil 3 = 25 &&
      at w.subsoil 0 = 25 && at w.subsoil 1 = 25 && at w.subsoil 2 = 25 && at w.subsoil 3 = 25 &&
      at w.rooting 0 = 25 && at w.rooting 1 = 25 && at w.rooting 2 = 25 && at w.rooting 3 = 25 &&
      at w.soil 0 = 20 && at w.soil 1 = 20 && at w.soil 2 = 20 && at w.soil 3 = 20 && at w.soil 4 = 20 &&
      at w.topography 0 = 40 && at w.topography 1 = 40 && at w.topography 2 = 20 &&
      at w.ecology 0 = 50 && at w.ecology 1 = 50 &&
      at w.distances 0 = 34 && at w.distances 1 = 33 && at w.distances 2 = 33 &&
      at w.final 0 = 35 && at w.final 1 = 20 && at w.final 2 = 25 && at w.final 3 = 10 && at w.final 4 = 10} =
  Values.item_def weights.climate 0; Values.item_def weights.climate 1; Values.item_def weights.climate 2; Values.item_def weights.climate 3;
  Values.item_def weights.topsoil 0; Values.item_def weights.topsoil 1; Values.item_def weights.topsoil 2; Values.item_def weights.topsoil 3;
  Values.item_def weights.subsoil 0; Values.item_def weights.subsoil 1; Values.item_def weights.subsoil 2; Values.item_def weights.subsoil 3;
  Values.item_def weights.rooting 0; Values.item_def weights.rooting 1; Values.item_def weights.rooting 2; Values.item_def weights.rooting 3;
  Values.item_def weights.soil 0; Values.item_def weights.soil 1; Values.item_def weights.soil 2; Values.item_def weights.soil 3; Values.item_def weights.soil 4;
  Values.item_def weights.topography 0; Values.item_def weights.topography 1; Values.item_def weights.topography 2;
  Values.item_def weights.ecology 0; Values.item_def weights.ecology 1;
  Values.item_def weights.distances 0; Values.item_def weights.distances 1; Values.item_def weights.distances 2;
  Values.item_def weights.final 0; Values.item_def weights.final 1; Values.item_def weights.final 2; Values.item_def weights.final 3; Values.item_def weights.final 4

(* {1 The label of a value, with the default profile} *)

(* What a choice gives where the rule has no label. *)
let[@def] chosen (how : stand_in) (worst : int) = match how with Best -> 1 | Worst -> worst | No_label -> -1

let (from_table @ total) (c : choices) (k : {k : int | 0 <= k && k < 19}) (q : quantity)
    (t : {t : table | match Vox_iarray.at tables k with Some a -> a === t | None -> false}) :
    {u : unit | label profile c k q = (if is_missing q then chosen c.missing (worst_test t 0)
      else let l = first_label t q 0 in if l = -1 then chosen c.unknown (worst_test t 0) else l)} =
  label_def profile c k q; Vox_iarray.at_get tables k; settled_def c.missing (worst_test t 0); settled_def c.unknown (worst_test t 0);
  chosen_def c.missing (worst_test t 0); chosen_def c.unknown (worst_test t 0)

let (measured @ total) (c : choices) (k : {k : int | 0 <= k && k < 16}) (v : int) :
    {u : unit | label profile c k (Value v) = (if v = -2_000_000_000 then chosen c.missing (Default_rule.worst k)
      else let l = Default_rule.value k v in if l = -1 then chosen c.unknown (Default_rule.worst k) else l)} =
  let q = Value v in
  is_missing_def q; Default_rule.value_def k v; Default_rule.worst_def k;
  if k = 0 then begin Vox_iarray.at_get tables 0; rain_ok v; from_table c 0 q rain end
  else if k = 1 then begin Vox_iarray.at_get tables 1; temperature_ok v; from_table c 1 q temperature end
  else if k = 2 then begin Vox_iarray.at_get tables 2; aridity_ok v; from_table c 2 q aridity end
  else if k = 3 then begin Vox_iarray.at_get tables 3; evapotranspiration_ok v; from_table c 3 q evapotranspiration end
  else if k = 4 then begin Vox_iarray.at_get tables 4; ph_ok v; from_table c 4 q ph end
  else if k = 5 then begin Vox_iarray.at_get tables 5; topsoil_carbon_ok v; from_table c 5 q topsoil_carbon end
  else if k = 6 then begin Vox_iarray.at_get tables 6; topsoil_cec_ok v; from_table c 6 q topsoil_cec end
  else if k = 7 then begin Vox_iarray.at_get tables 7; topsoil_density_ok v; from_table c 7 q topsoil_density end
  else if k = 8 then begin Vox_iarray.at_get tables 8; ph_ok v; from_table c 8 q ph end
  else if k = 9 then begin Vox_iarray.at_get tables 9; subsoil_carbon_ok v; from_table c 9 q subsoil_carbon end
  else if k = 10 then begin Vox_iarray.at_get tables 10; subsoil_cec_ok v; from_table c 10 q subsoil_cec end
  else if k = 11 then begin Vox_iarray.at_get tables 11; subsoil_density_ok v; from_table c 11 q subsoil_density end
  else if k = 12 then begin Vox_iarray.at_get tables 12; elevation_ok v; from_table c 12 q elevation end
  else if k = 13 then begin Vox_iarray.at_get tables 13; slope_ok v; from_table c 13 q slope end
  else if k = 14 then begin Vox_iarray.at_get tables 14; aspect_ok v; from_table c 14 q aspect end
  else  begin Vox_iarray.at_get tables 15; ndvi_ok v; from_table c 15 q ndvi end

let (far_away @ total) (c : choices) (k : {k : int | 16 <= k && k < 19}) (n : int) (a : int) :
    {u : unit | label profile c k (Distance (n, a)) = Default_rule.distance n a && label profile c k Nowhere = 5} =
  let q = Distance (n, a) in
  is_missing_def q; is_missing_def Nowhere; metres_ok n a; Default_rule.distance_def n a;
  (if k = 16 then Vox_iarray.at_get tables 16 else if k = 17 then Vox_iarray.at_get tables 17 else Vox_iarray.at_get tables 18);
  from_table c k q metres_away; from_table c k Nowhere metres_away

let (from_lines @ total) (c : choices) (k : {k : int | 0 <= k && k < 5}) (v : int)
    (t : {t : line iarray | match Vox_iarray.at lines k with Some a -> a === t | None -> false}) :
    {u : unit | label_of_code profile c k v = (if v = -1 then chosen c.missing (worst_line t 0)
      else let l = code_label t v 0 in if l = -1 then chosen c.unknown (worst_line t 0) else l)} =
  label_of_code_def profile c k v; Vox_iarray.at_get lines k; settled_def c.missing (worst_line t 0); settled_def c.unknown (worst_line t 0);
  chosen_def c.missing (worst_line t 0); chosen_def c.unknown (worst_line t 0)

let (coded @ total) (c : choices) (k : {k : int | 0 <= k && k < 5}) (v : int) :
    {u : unit | label_of_code profile c k v = (if v = -1 then chosen c.missing (Default_rule.worst_code k)
      else let l = Default_rule.code k v in if l = -1 then chosen c.unknown (Default_rule.worst_code k) else l)} =
  Default_rule.worst_code_def k;
  if k = 0 then begin Vox_iarray.at_get lines 0; topsoil_texture_ok v; from_lines c 0 v topsoil_texture_lines end
  else if k = 1 then begin Vox_iarray.at_get lines 1; subsoil_texture_ok v; from_lines c 1 v subsoil_texture_lines end
  else if k = 2 then begin Vox_iarray.at_get lines 2; drainage_ok v; from_lines c 2 v drainage_lines end
  else if k = 3 then begin Vox_iarray.at_get lines 3; water_ok v; from_lines c 3 v water_lines end
  else  begin Vox_iarray.at_get lines 4; land_cover_ok v; from_lines c 4 v land_cover_lines end
