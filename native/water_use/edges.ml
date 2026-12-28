(* Worked examples of rule_2.md, proved. examples.py runs all fourteen. *)
open Values
open Water_spec

(* 1. July is the first month, December the sixth, January the seventh and June the last. *)
let (places @ total) () : {u : unit | place 7 = 0 && place 12 = 5 && place 1 = 6 && place 6 = 11} = ghost_ (place_def 7; place_def 12; place_def 1; place_def 6)

(* 2. 5, M, 8, M, M, M, 4 gives 5, 7, 8, 8, M, 4, 4, and M, 3 gives 3, 3. *)
let (fill @ total) (a : {a : row | item a 0 = 5 && item a 1 = gone && item a 2 = 8 && item a 3 = gone && item a 4 = gone && item a 5 = gone && item a 6 = 4})
    (b : {b : row | item b 0 = gone && item b 1 = 3}) :
    {u : unit | filled (item a) 7 0 = 5 && filled (item a) 7 1 = 7 && filled (item a) 7 2 = 8 && filled (item a) 7 3 = 8 && filled (item a) 7 4 = gone
      && filled (item a) 7 5 = 4 && filled (item a) 7 6 = 4 && filled (item b) 2 0 = 3 && filled (item b) 2 1 = 3} =
  ghost_ (filled_def (item a) 7 0; filled_def (item a) 7 1; filled_def (item a) 7 2; filled_def (item a) 7 3; filled_def (item a) 7 4; filled_def (item a) 7 5; filled_def (item a) 7 6;
    filled_def (item b) 2 0; filled_def (item b) 2 1; Plain.round_says 13 2; Plain.Exact.nearest_def 13 2 (round 13 2); Water.one 8 (round 8 1); Water.one 4 (round 4 1); Water.one 3 (round 3 1))

(* 4. A year of 3,000 a day is 1,095,000 with the February of 2023 and 1,098,000 with that of 2024. *)
let (leap_years @ total) () : {u : unit | leap 2024 && not (leap 2023) && leap 2000 && not (leap 1900) && not (leap 2100)} =
  ghost_ (leap_def 2024; leap_def 2023; leap_def 2000; leap_def 1900; leap_def 2100)

let (totals @ total) (a : {a : row | row_good 12 0 100_000 a && item a 0 = 3000 && item a 1 = 3000 && item a 2 = 3000 && item a 3 = 3000 && item a 4 = 3000 && item a 5 = 3000
      && item a 6 = 3000 && item a 7 = 3000 && item a 8 = 3000 && item a 9 = 3000 && item a 10 = 3000 && item a 11 = 3000}) :
    {u : unit | annual_total 2022 1 a = 1_095_000 && annual_total 2023 1 a = 1_098_000} =
  ghost_ (Plain.total_law 2022 1 a; Plain.total_law 2023 1 a; Plain.total_says_def 2022 1 a (annual_total 2022 1 a); Plain.total_says_def 2023 1 a (annual_total 2023 1 a);
    Plain.how_many_def a; Plain.one_def 3000; 
    let l (y : {y : int | y = 2022 || y = 2023}) : {u : unit | Plain.long_february y = (y = 2023)} = Plain.long_february_def y in l 2022; l 2023;
    let _ : {u : unit | gone = -1_000_000_000_000 && Plain.one 3000 = 1} = () in
    let _ : {u : unit | Plain.how_many a = 12} = () in ())

(* 8. At 0 degrees Celsius saturated vapour has 611.2 Pa. *)
let (freezing @ total) () : {u : unit | Air.saturation 273_150Z = 611_200_000_000Z} =
  ghost_ (let one = 10_000_000_000_000_000Z in
    Air.saturation_def 273_150Z; Air.part_def 273_150Z; Air.away_def 273_150Z; Air.series_def true 0Z; Air.squared_def one;
    let s (k : {k : Bigint.t | Bigint.( < ) 0Z k}) : {u : unit | Air.step true 0Z k one = one} = Air.step_def true 0Z k one in
    s 1Z; s 2Z; s 3Z; s 4Z; s 5Z; s 6Z; s 7Z; s 8Z; s 9Z; s 10Z; s 11Z; s 12Z; s 13Z)

(* 5. The usual weather: 3046.6194 Pa, and a growth of 4,442,591 on cropland, or the number before or after it. *)
let (usual_vapour @ total) () : {u : unit | Air.saturation 297_500Z = 3_046_619_438_933Z} =
  ghost_ (
    Air.saturation_def 297_500Z; Air.part_def 297_500Z; Air.away_def 297_500Z;
    let y = 501_988_636_363_636Z in let _ : {u : unit | Air.part 297_500Z = y} = () in Air.series_def true y;
    Air.step_def true y 13Z 10_000_000_000_000_000Z; let _ : {u : unit | Air.step true y 13Z 10_000_000_000_000_000Z = 10_038_614_510_489_510Z} = () in
    Air.step_def true y 12Z 10_038_614_510_489_510Z; let _ : {u : unit | Air.step true y 12Z 10_038_614_510_489_510Z = 10_041_993_920_075_840Z} = () in
    Air.step_def true y 11Z 10_041_993_920_075_840Z; let _ : {u : unit | Air.step true y 11Z 10_041_993_920_075_840Z = 10_045_826_971_221_007Z} = () in
    Air.step_def true y 10Z 10_045_826_971_221_007Z; let _ : {u : unit | Air.step true y 10Z 10_045_826_971_221_007Z = 10_050_428_909_824_282Z} = () in
    Air.step_def true y 9Z 10_050_428_909_824_282Z; let _ : {u : unit | Air.step true y 9Z 10_050_428_909_824_282Z = 10_056_057_790_036_803Z} = () in
    Air.step_def true y 8Z 10_056_057_790_036_803Z; let _ : {u : unit | Air.step true y 8Z 10_056_057_790_036_803Z = 10_063_100_334_215_181Z} = () in
    Air.step_def true y 7Z 10_063_100_334_215_181Z; let _ : {u : unit | Air.step true y 7Z 10_063_100_334_215_181Z = 10_072_165_171_633_758Z} = () in
    Air.step_def true y 6Z 10_072_165_171_633_758Z; let _ : {u : unit | Air.step true y 6Z 10_072_165_171_633_758Z = 10_084_268_540_995_628Z} = () in
    Air.step_def true y 5Z 10_084_268_540_995_628Z; let _ : {u : unit | Air.step true y 5Z 10_084_268_540_995_628Z = 10_101_243_764_272_382Z} = () in
    Air.step_def true y 4Z 10_101_243_764_272_382Z; let _ : {u : unit | Air.step true y 4Z 10_101_243_764_272_382Z = 10_126_767_739_570_094Z} = () in
    Air.step_def true y 3Z 10_126_767_739_570_094Z; let _ : {u : unit | Air.step true y 3Z 10_126_767_739_570_094Z = 10_169_450_744_278_601Z} = () in
    Air.step_def true y 2Z 10_169_450_744_278_601Z; let _ : {u : unit | Air.step true y 2Z 10_169_450_744_278_601Z = 10_255_247_435_584_378Z} = () in
    Air.step_def true y 1Z 10_255_247_435_584_378Z; let _ : {u : unit | Air.step true y 1Z 10_255_247_435_584_378Z = 10_514_801_767_576_067Z} = () in
    Air.squared_def 10_514_801_767_576_067Z; let _ : {u : unit | Air.squared 10_514_801_767_576_067Z = 11_056_105_621_142_078Z} = () in
    Air.squared_def 11_056_105_621_142_078Z; let _ : {u : unit | Air.squared 11_056_105_621_142_078Z = 12_223_747_150_584_945Z} = () in
    Air.squared_def 12_223_747_150_584_945Z; let _ : {u : unit | Air.squared 12_223_747_150_584_945Z = 14_941_999_440_143_356Z} = () in
    Air.squared_def 14_941_999_440_143_356Z; let _ : {u : unit | Air.squared 14_941_999_440_143_356Z = 22_326_334_726_924_436Z} = () in
    Air.squared_def 22_326_334_726_924_436Z; let _ : {u : unit | Air.squared 22_326_334_726_924_436Z = 49_846_522_233_867_203Z} = () in
    ())

(* The usual weather on cropland: 4,442,591, or at most 1 beside it. *)
let (usual_growth @ total) (g : {g : int | Light.is_close 230_000 600_000 297_500 289_500 1_200_000 92_000 (of_class 12) g}) : {u : unit | 4_442_590 <= g && g <= 4_442_592} =
  ghost_ (
    let c = of_class 12 in of_class_def 12; Light.is_close_def 230_000 600_000 297_500 289_500 1_200_000 92_000 c g;
    let w (v : int) : {u : unit | Vapour.whole v = Bigint.of_int v} = Vapour.whole_def v in
    w 230_000; w 600_000; w 297_500; w 289_500; w 1_200_000; w 92_000; w 1044; w (-800); w 1202; w 650; w 4300; w g; usual_vapour ();
    let low = -800Z in let bg = Bigint.of_int g in
    Air.close_def 230_000Z 600_000Z 297_500Z 289_500Z 1_200_000Z 92_000Z 1_044Z low 1_202Z 650Z 4_300Z bg;
    Air.moist_def 1_200_000Z; Air.light_def 230_000Z 1_044Z; Air.leaf_def 600_000Z; Air.mild_def 289_500Z low 1_202Z;
    Air.clamp_def 14_400_000Z 25_000_000Z; Air.clamp_def 24_350Z 20_020Z;
    Air.below_def 1_200_000Z low 1_202Z 650Z 4_300Z;
    Air.above_def 3_046_619_438_931Z 230_000Z 600_000Z 289_500Z 1_200_000Z 92_000Z 1_044Z low 1_202Z 650Z 4_300Z; Air.damp_air_def 3_046_619_438_931Z 1_200_000Z 92_000Z 650Z 4_300Z;
    Air.clamp_def 188_928_804_320_992_698_400_000Z 228_685_640_000_000_000_000_000Z;
    let _ : {u : unit | Air.above 3_046_619_438_931Z 230_000Z 600_000Z 289_500Z 1_200_000Z 92_000Z 1_044Z low 1_202Z 650Z 4_300Z = 50_848_638_884_196_381_444_515_868_721_152_000_000_000_000_000Z} = () in
    Air.above_def 3_046_619_438_935Z 230_000Z 600_000Z 289_500Z 1_200_000Z 92_000Z 1_044Z low 1_202Z 650Z 4_300Z; Air.damp_air_def 3_046_619_438_935Z 1_200_000Z 92_000Z 650Z 4_300Z;
    Air.clamp_def 188_928_804_320_742_084_000_000Z 228_685_640_000_000_000_000_000Z;
    let _ : {u : unit | Air.above 3_046_619_438_935Z 230_000Z 600_000Z 289_500Z 1_200_000Z 92_000Z 1_044Z low 1_202Z 650Z 4_300Z = 50_848_638_884_128_930_633_240_271_339_520_000_000_000_000_000Z} = () in
    let _ : {u : unit | Air.below 1_200_000Z low 1_202Z 650Z 4_300Z = 11_445_716_282_000_000_000_000_000_000_000_000_000_000Z} = () in
    ())

(* 10. *)
let (ratios @ total) () : {u : unit | round 2_500_000_000 5_000 = 500_000 && round 2_000_000 3 = 666_667 && round 6_000_000_000 5_000 = 1_200_000} =
  ghost_ (Plain.round_says 2_500_000_000 5_000; Plain.Exact.nearest_def 2_500_000_000 5_000 (round 2_500_000_000 5_000); Plain.round_says 2_000_000 3; Plain.Exact.nearest_def 2_000_000 3 (round 2_000_000 3);
    Plain.round_says 6_000_000_000 5_000; Plain.Exact.nearest_def 6_000_000_000 5_000 (round 6_000_000_000 5_000))

(* 12. For B and F with [dry] 1: 487,500.5 goes up; and halves below 0 go up too. *)
let (halves @ total) () : {u : unit | round 975_001 2 = 487_501 && round (-7) 2 = -3} =
  ghost_ (Plain.round_says 975_001 2; Plain.Exact.nearest_def 975_001 2 (round 975_001 2); Plain.round_says (-7) 2; Plain.Exact.nearest_def (-7) 2 (round (-7) 2))
