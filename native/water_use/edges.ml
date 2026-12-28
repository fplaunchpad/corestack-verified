(* Worked examples of rule_2.md, proved. examples.py runs all fourteen. *)
open Values
open Water_spec
open Plain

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
    Air.saturation_def 273_150Z; Air.power_def 273_150Z; Air.part_def 273_150Z; Air.away_def 273_150Z; Air.series_def true 0Z; Air.later_steps_def true 0Z; Air.squared_def one;
    let s (k : {k : Bigint.t | Bigint.( < ) 0Z k}) : {u : unit | Air.step true 0Z k one = one} = Air.step_def true 0Z k one in
    s 1Z; s 2Z; s 3Z; s 4Z; s 5Z; s 6Z; s 7Z; s 8Z; s 9Z; s 10Z; s 11Z; s 12Z; s 13Z)

(* 5. The usual weather: 3046.6194 Pa. *)
let (usual_vapour @ total) () : {u : unit | Air.saturation 297_500Z = 3_046_619_438_933Z} =
  ghost_ (
    Air.saturation_def 297_500Z; Air.power_def 297_500Z; Air.part_def 297_500Z; Air.away_def 297_500Z;
    let y = 501_988_636_363_636Z in let _ : {u : unit | Air.part 297_500Z = y} = () in Air.series_def true y; Air.later_steps_def true y;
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

(* 16.35 degrees: 1859 Pa. *)
let (cool_vapour @ total) () : {u : unit | Air.saturation 289_500Z = 1_857_964_517_484Z} =
  ghost_ (
    Air.saturation_def 289_500Z; Air.power_def 289_500Z; Air.part_def 289_500Z; Air.away_def 289_500Z;
    let y = 347_441_432_557_244Z in let _ : {u : unit | Air.part 289_500Z = y} = () in Air.series_def true y; Air.later_steps_def true y;
    Air.step_def true y 13Z 10_000_000_000_000_000Z; let _ : {u : unit | Air.step true y 13Z 10_000_000_000_000_000Z = 10_026_726_264_042_864Z} = () in
    Air.step_def true y 12Z 10_026_726_264_042_864Z; let _ : {u : unit | Air.step true y 12Z 10_026_726_264_042_864Z = 10_029_030_834_475_319Z} = () in
    Air.step_def true y 11Z 10_029_030_834_475_319Z; let _ : {u : unit | Air.step true y 11Z 10_029_030_834_475_319Z = 10_031_677_280_366_280Z} = () in
    Air.step_def true y 10Z 10_031_677_280_366_280Z; let _ : {u : unit | Air.step true y 10Z 10_031_677_280_366_280Z = 10_034_854_203_252_424Z} = () in
    Air.step_def true y 9Z 10_034_854_203_252_424Z; let _ : {u : unit | Air.step true y 9Z 10_034_854_203_252_424Z = 10_038_739_156_887_567Z} = () in
    Air.step_def true y 8Z 10_038_739_156_887_567Z; let _ : {u : unit | Air.step true y 8Z 10_038_739_156_887_567Z = 10_043_598_423_921_718Z} = () in
    Air.step_def true y 7Z 10_043_598_423_921_718Z; let _ : {u : unit | Air.step true y 7Z 10_043_598_423_921_718Z = 10_049_850_888_920_529Z} = () in
    Air.step_def true y 6Z 10_049_850_888_920_529Z; let _ : {u : unit | Air.step true y 6Z 10_049_850_888_920_529Z = 10_058_195_576_497_220Z} = () in
    Air.step_def true y 5Z 10_058_195_576_497_220Z; let _ : {u : unit | Air.step true y 5Z 10_058_195_576_497_220Z = 10_069_892_677_600_782Z} = () in
    Air.step_def true y 4Z 10_069_892_677_600_782Z; let _ : {u : unit | Air.step true y 4Z 10_069_892_677_600_782Z = 10_087_467_448_440_082Z} = () in
    Air.step_def true y 3Z 10_087_467_448_440_082Z; let _ : {u : unit | Air.step true y 3Z 10_087_467_448_440_082Z = 10_116_826_804_705_352Z} = () in
    Air.step_def true y 2Z 10_116_826_804_705_352Z; let _ : {u : unit | Air.step true y 2Z 10_116_826_804_705_352Z = 10_175_750_239_898_017Z} = () in
    Air.step_def true y 1Z 10_175_750_239_898_017Z; let _ : {u : unit | Air.step true y 1Z 10_175_750_239_898_017Z = 10_353_547_724_069_488Z} = () in
    Air.squared_def 10_353_547_724_069_488Z; let _ : {u : unit | Air.squared 10_353_547_724_069_488Z = 10_719_595_047_458_447Z} = () in
    Air.squared_def 10_719_595_047_458_447Z; let _ : {u : unit | Air.squared 10_719_595_047_458_447Z = 11_490_971_798_149_566Z} = () in
    Air.squared_def 11_490_971_798_149_566Z; let _ : {u : unit | Air.squared 11_490_971_798_149_566Z = 13_204_243_286_586_867Z} = () in
    Air.squared_def 13_204_243_286_586_867Z; let _ : {u : unit | Air.squared 13_204_243_286_586_867Z = 17_435_204_077_137_434Z} = () in
    Air.squared_def 17_435_204_077_137_434Z; let _ : {u : unit | Air.squared 17_435_204_077_137_434Z = 30_398_634_121_142_980Z} = () in
    ())

(* {1 Growth}  The usual weather, and weathers that differ from it in one value alone. Month 3 of the 14 has these values, and [g] is
   right for it by [growth_says]. So here is what each argument does, and in which unit. *)

(* 5. Cropland: 4,442,591, or at most 1 beside it. *)
let (usual @ total) (y : {y : year | item y.sun 3 = 230_000 && item y.ndvi 3 = 600_000 && item y.warm 3 = 297_500 && item y.cold 3 = 289_500 && item y.damp 3 = 1_200_000 && item y.press 3 = 92_000 && y.kind = 12}) (g : {g : int | growth_says 0 y 3 g}) : {u : unit | 4_442_591 <= g && g <= 4_442_592} =
  ghost_ (growth_says_def 0 y 3 g; month_missing_def 0 y 3; no_class_def 0 12; green_def y 3; 
    col_e_def 12; col_cold_def 12; col_mild_def 12; col_damp_def 12; col_dry_def 12; usual_vapour ();
    let bg = Bigint.of_int g in
    Air.close_def 230_000Z 600_000Z 297_500Z 289_500Z 1_200_000Z 92_000Z 1_044Z (-800Z) 1_202Z 650Z 4_300Z bg;
    Air.moist_def 1_200_000Z; Air.light_def 230_000Z 1_044Z; Air.leaf_def 600_000Z; Air.mild_def 289_500Z (-800Z) 1_202Z;
    Air.clamp_def 14_400_000Z 25_000_000Z; Air.clamp_def 24_350Z 20_020Z;
    Air.below_def 1_200_000Z (-800Z) 1_202Z 650Z 4_300Z;
    Air.above_def 3_046_619_438_931Z 230_000Z 600_000Z 289_500Z 1_200_000Z 92_000Z 1_044Z (-800Z) 1_202Z 650Z 4_300Z; Air.damp_air_def 3_046_619_438_931Z 1_200_000Z 92_000Z 650Z 4_300Z; Air.clamp_def 188_928_804_320_992_698_400_000Z 228_685_640_000_000_000_000_000Z;
    let _ : {u : unit | Air.above 3_046_619_438_931Z 230_000Z 600_000Z 289_500Z 1_200_000Z 92_000Z 1_044Z (-800Z) 1_202Z 650Z 4_300Z = 50_848_638_884_196_381_444_515_868_721_152_000_000_000_000_000Z} = () in
    Air.above_def 3_046_619_438_935Z 230_000Z 600_000Z 289_500Z 1_200_000Z 92_000Z 1_044Z (-800Z) 1_202Z 650Z 4_300Z; Air.damp_air_def 3_046_619_438_935Z 1_200_000Z 92_000Z 650Z 4_300Z; Air.clamp_def 188_928_804_320_742_084_000_000Z 228_685_640_000_000_000_000_000Z;
    let _ : {u : unit | Air.above 3_046_619_438_935Z 230_000Z 600_000Z 289_500Z 1_200_000Z 92_000Z 1_044Z (-800Z) 1_202Z 650Z 4_300Z = 50_848_638_884_128_930_633_240_271_339_520_000_000_000_000_000Z} = () in
    let _ : {u : unit | gone = -1_000_000_000_000} = () in let _ : {u : unit | not (month_missing 0 y 3)} = () in
    let _ : {u : unit | Air.close 230_000Z 600_000Z 297_500Z 289_500Z 1_200_000Z 92_000Z 1_044Z (-800Z) 1_202Z 650Z 4_300Z bg} = () in
    let _ : {u : unit | Air.below 1_200_000Z (-800Z) 1_202Z 650Z 4_300Z = 11_445_716_282_000_000_000_000_000_000_000_000_000_000Z} = () in
    ())

(* Sun of 1500 W, in place of 230. *)
let (bright @ total) (y : {y : year | item y.sun 3 = 1_500_000 && item y.ndvi 3 = 600_000 && item y.warm 3 = 297_500 && item y.cold 3 = 289_500 && item y.damp 3 = 1_200_000 && item y.press 3 = 92_000 && y.kind = 12}) (g : {g : int | growth_says 0 y 3 g}) : {u : unit | 28_973_421 <= g && g <= 28_973_422} =
  ghost_ (growth_says_def 0 y 3 g; month_missing_def 0 y 3; no_class_def 0 12; green_def y 3; 
    col_e_def 12; col_cold_def 12; col_mild_def 12; col_damp_def 12; col_dry_def 12; usual_vapour ();
    let bg = Bigint.of_int g in
    Air.close_def 1_500_000Z 600_000Z 297_500Z 289_500Z 1_200_000Z 92_000Z 1_044Z (-800Z) 1_202Z 650Z 4_300Z bg;
    Air.moist_def 1_200_000Z; Air.light_def 1_500_000Z 1_044Z; Air.leaf_def 600_000Z; Air.mild_def 289_500Z (-800Z) 1_202Z;
    Air.clamp_def 14_400_000Z 25_000_000Z; Air.clamp_def 24_350Z 20_020Z;
    Air.below_def 1_200_000Z (-800Z) 1_202Z 650Z 4_300Z;
    Air.above_def 3_046_619_438_931Z 1_500_000Z 600_000Z 289_500Z 1_200_000Z 92_000Z 1_044Z (-800Z) 1_202Z 650Z 4_300Z; Air.damp_air_def 3_046_619_438_931Z 1_200_000Z 92_000Z 650Z 4_300Z; Air.clamp_def 188_928_804_320_992_698_400_000Z 228_685_640_000_000_000_000_000Z;
    let _ : {u : unit | Air.above 3_046_619_438_931Z 1_500_000Z 600_000Z 289_500Z 1_200_000Z 92_000Z 1_044Z (-800Z) 1_202Z 650Z 4_300Z = 331_621_557_940_411_183_333_799_143_833_600_000_000_000_000_000Z} = () in
    Air.above_def 3_046_619_438_935Z 1_500_000Z 600_000Z 289_500Z 1_200_000Z 92_000Z 1_044Z (-800Z) 1_202Z 650Z 4_300Z; Air.damp_air_def 3_046_619_438_935Z 1_200_000Z 92_000Z 650Z 4_300Z; Air.clamp_def 188_928_804_320_742_084_000_000Z 228_685_640_000_000_000_000_000Z;
    let _ : {u : unit | Air.above 3_046_619_438_935Z 1_500_000Z 600_000Z 289_500Z 1_200_000Z 92_000Z 1_044Z (-800Z) 1_202Z 650Z 4_300Z = 331_621_557_939_971_286_738_523_508_736_000_000_000_000_000_000Z} = () in
    let _ : {u : unit | gone = -1_000_000_000_000} = () in let _ : {u : unit | not (month_missing 0 y 3)} = () in
    let _ : {u : unit | Air.close 1_500_000Z 600_000Z 297_500Z 289_500Z 1_200_000Z 92_000Z 1_044Z (-800Z) 1_202Z 650Z 4_300Z bg} = () in
    let _ : {u : unit | Air.below 1_200_000Z (-800Z) 1_202Z 650Z 4_300Z = 11_445_716_282_000_000_000_000_000_000_000_000_000_000Z} = () in
    ())

(* NDVI 0.3. *)
let (bare @ total) (y : {y : year | item y.sun 3 = 230_000 && item y.ndvi 3 = 300_000 && item y.warm 3 = 297_500 && item y.cold 3 = 289_500 && item y.damp 3 = 1_200_000 && item y.press 3 = 92_000 && y.kind = 12}) (g : {g : int | growth_says 0 y 3 g}) : {u : unit | 1_573_417 <= g && g <= 1_573_418} =
  ghost_ (growth_says_def 0 y 3 g; month_missing_def 0 y 3; no_class_def 0 12; green_def y 3; 
    col_e_def 12; col_cold_def 12; col_mild_def 12; col_damp_def 12; col_dry_def 12; usual_vapour ();
    let bg = Bigint.of_int g in
    Air.close_def 230_000Z 300_000Z 297_500Z 289_500Z 1_200_000Z 92_000Z 1_044Z (-800Z) 1_202Z 650Z 4_300Z bg;
    Air.moist_def 1_200_000Z; Air.light_def 230_000Z 1_044Z; Air.leaf_def 300_000Z; Air.mild_def 289_500Z (-800Z) 1_202Z;
    Air.clamp_def 5_100_000Z 25_000_000Z; Air.clamp_def 24_350Z 20_020Z;
    Air.below_def 1_200_000Z (-800Z) 1_202Z 650Z 4_300Z;
    Air.above_def 3_046_619_438_931Z 230_000Z 300_000Z 289_500Z 1_200_000Z 92_000Z 1_044Z (-800Z) 1_202Z 650Z 4_300Z; Air.damp_air_def 3_046_619_438_931Z 1_200_000Z 92_000Z 650Z 4_300Z; Air.clamp_def 188_928_804_320_992_698_400_000Z 228_685_640_000_000_000_000_000Z;
    let _ : {u : unit | Air.above 3_046_619_438_931Z 230_000Z 300_000Z 289_500Z 1_200_000Z 92_000Z 1_044Z (-800Z) 1_202Z 650Z 4_300Z = 18_008_892_938_152_885_094_932_703_505_408_000_000_000_000_000Z} = () in
    Air.above_def 3_046_619_438_935Z 230_000Z 300_000Z 289_500Z 1_200_000Z 92_000Z 1_044Z (-800Z) 1_202Z 650Z 4_300Z; Air.damp_air_def 3_046_619_438_935Z 1_200_000Z 92_000Z 650Z 4_300Z; Air.clamp_def 188_928_804_320_742_084_000_000Z 228_685_640_000_000_000_000_000Z;
    let _ : {u : unit | Air.above 3_046_619_438_935Z 230_000Z 300_000Z 289_500Z 1_200_000Z 92_000Z 1_044Z (-800Z) 1_202Z 650Z 4_300Z = 18_008_892_938_128_996_265_939_262_766_080_000_000_000_000_000Z} = () in
    let _ : {u : unit | gone = -1_000_000_000_000} = () in let _ : {u : unit | not (month_missing 0 y 3)} = () in
    let _ : {u : unit | Air.close 230_000Z 300_000Z 297_500Z 289_500Z 1_200_000Z 92_000Z 1_044Z (-800Z) 1_202Z 650Z 4_300Z bg} = () in
    let _ : {u : unit | Air.below 1_200_000Z (-800Z) 1_202Z 650Z 4_300Z = 11_445_716_282_000_000_000_000_000_000_000_000_000_000Z} = () in
    ())

(* 16.35 degrees, as the coldest hour. *)
let (cool @ total) (y : {y : year | item y.sun 3 = 230_000 && item y.ndvi 3 = 600_000 && item y.warm 3 = 289_500 && item y.cold 3 = 289_500 && item y.damp 3 = 1_200_000 && item y.press 3 = 92_000 && y.kind = 12}) (g : {g : int | growth_says 0 y 3 g}) : {u : unit | 5_377_458 <= g && g <= 5_377_459} =
  ghost_ (growth_says_def 0 y 3 g; month_missing_def 0 y 3; no_class_def 0 12; green_def y 3; 
    col_e_def 12; col_cold_def 12; col_mild_def 12; col_damp_def 12; col_dry_def 12; cool_vapour ();
    let bg = Bigint.of_int g in
    Air.close_def 230_000Z 600_000Z 289_500Z 289_500Z 1_200_000Z 92_000Z 1_044Z (-800Z) 1_202Z 650Z 4_300Z bg;
    Air.moist_def 1_200_000Z; Air.light_def 230_000Z 1_044Z; Air.leaf_def 600_000Z; Air.mild_def 289_500Z (-800Z) 1_202Z;
    Air.clamp_def 14_400_000Z 25_000_000Z; Air.clamp_def 24_350Z 20_020Z;
    Air.below_def 1_200_000Z (-800Z) 1_202Z 650Z 4_300Z;
    Air.above_def 1_857_964_517_482Z 230_000Z 600_000Z 289_500Z 1_200_000Z 92_000Z 1_044Z (-800Z) 1_202Z 650Z 4_300Z; Air.damp_air_def 1_857_964_517_482Z 1_200_000Z 92_000Z 650Z 4_300Z; Air.clamp_def 263_402_314_307_489_764_800_000Z 228_685_640_000_000_000_000_000Z;
    let _ : {u : unit | Air.above 1_857_964_517_482Z 230_000Z 600_000Z 289_500Z 1_200_000Z 92_000Z 1_044Z (-800Z) 1_202Z 650Z 4_300Z = 61_548_865_288_982_610_739_200_000_000_000_000_000_000_000_000Z} = () in
    Air.above_def 1_857_964_517_486Z 230_000Z 600_000Z 289_500Z 1_200_000Z 92_000Z 1_044Z (-800Z) 1_202Z 650Z 4_300Z; Air.damp_air_def 1_857_964_517_486Z 1_200_000Z 92_000Z 650Z 4_300Z; Air.clamp_def 263_402_314_307_239_150_400_000Z 228_685_640_000_000_000_000_000Z;
    let _ : {u : unit | Air.above 1_857_964_517_486Z 230_000Z 600_000Z 289_500Z 1_200_000Z 92_000Z 1_044Z (-800Z) 1_202Z 650Z 4_300Z = 61_548_865_288_982_610_739_200_000_000_000_000_000_000_000_000Z} = () in
    let _ : {u : unit | gone = -1_000_000_000_000} = () in let _ : {u : unit | not (month_missing 0 y 3)} = () in
    let _ : {u : unit | Air.close 230_000Z 600_000Z 289_500Z 289_500Z 1_200_000Z 92_000Z 1_044Z (-800Z) 1_202Z 650Z 4_300Z bg} = () in
    let _ : {u : unit | Air.below 1_200_000Z (-800Z) 1_202Z 650Z 4_300Z = 11_445_716_282_000_000_000_000_000_000_000_000_000_000Z} = () in
    ())

(* The coldest hour has -3 degrees. *)
let (cold_night @ total) (y : {y : year | item y.sun 3 = 230_000 && item y.ndvi 3 = 600_000 && item y.warm 3 = 297_500 && item y.cold 3 = 270_150 && item y.damp 3 = 1_200_000 && item y.press 3 = 92_000 && y.kind = 12}) (g : {g : int | growth_says 0 y 3 g}) : {u : unit | 1_109_538 <= g && g <= 1_109_539} =
  ghost_ (growth_says_def 0 y 3 g; month_missing_def 0 y 3; no_class_def 0 12; green_def y 3; 
    col_e_def 12; col_cold_def 12; col_mild_def 12; col_damp_def 12; col_dry_def 12; usual_vapour ();
    let bg = Bigint.of_int g in
    Air.close_def 230_000Z 600_000Z 297_500Z 270_150Z 1_200_000Z 92_000Z 1_044Z (-800Z) 1_202Z 650Z 4_300Z bg;
    Air.moist_def 1_200_000Z; Air.light_def 230_000Z 1_044Z; Air.leaf_def 600_000Z; Air.mild_def 270_150Z (-800Z) 1_202Z;
    Air.clamp_def 14_400_000Z 25_000_000Z; Air.clamp_def 5_000Z 20_020Z;
    Air.below_def 1_200_000Z (-800Z) 1_202Z 650Z 4_300Z;
    Air.above_def 3_046_619_438_931Z 230_000Z 600_000Z 270_150Z 1_200_000Z 92_000Z 1_044Z (-800Z) 1_202Z 650Z 4_300Z; Air.damp_air_def 3_046_619_438_931Z 1_200_000Z 92_000Z 650Z 4_300Z; Air.clamp_def 188_928_804_320_992_698_400_000Z 228_685_640_000_000_000_000_000Z;
    let _ : {u : unit | Air.above 3_046_619_438_931Z 230_000Z 600_000Z 270_150Z 1_200_000Z 92_000Z 1_044Z (-800Z) 1_202Z 650Z 4_300Z = 12_699_460_260_788_307_054_074_892_288_000_000_000_000_000_000Z} = () in
    Air.above_def 3_046_619_438_935Z 230_000Z 600_000Z 270_150Z 1_200_000Z 92_000Z 1_044Z (-800Z) 1_202Z 650Z 4_300Z; Air.damp_air_def 3_046_619_438_935Z 1_200_000Z 92_000Z 650Z 4_300Z; Air.clamp_def 188_928_804_320_742_084_000_000Z 228_685_640_000_000_000_000_000Z;
    let _ : {u : unit | Air.above 3_046_619_438_935Z 230_000Z 600_000Z 270_150Z 1_200_000Z 92_000Z 1_044Z (-800Z) 1_202Z 650Z 4_300Z = 12_699_460_260_771_461_197_112_954_880_000_000_000_000_000_000Z} = () in
    let _ : {u : unit | gone = -1_000_000_000_000} = () in let _ : {u : unit | not (month_missing 0 y 3)} = () in
    let _ : {u : unit | Air.close 230_000Z 600_000Z 297_500Z 270_150Z 1_200_000Z 92_000Z 1_044Z (-800Z) 1_202Z 650Z 4_300Z bg} = () in
    let _ : {u : unit | Air.below 1_200_000Z (-800Z) 1_202Z 650Z 4_300Z = 11_445_716_282_000_000_000_000_000_000_000_000_000_000Z} = () in
    ())

(* The lowest temperature above the mean: nothing exchanges or lifts them. *)
let (crossed @ total) (y : {y : year | item y.sun 3 = 230_000 && item y.ndvi 3 = 600_000 && item y.warm 3 = 289_500 && item y.cold 3 = 297_500 && item y.damp 3 = 1_200_000 && item y.press 3 = 92_000 && y.kind = 12}) (g : {g : int | growth_says 0 y 3 g}) : {u : unit | 5_377_458 <= g && g <= 5_377_459} =
  ghost_ (growth_says_def 0 y 3 g; month_missing_def 0 y 3; no_class_def 0 12; green_def y 3; 
    col_e_def 12; col_cold_def 12; col_mild_def 12; col_damp_def 12; col_dry_def 12; cool_vapour ();
    let bg = Bigint.of_int g in
    Air.close_def 230_000Z 600_000Z 289_500Z 297_500Z 1_200_000Z 92_000Z 1_044Z (-800Z) 1_202Z 650Z 4_300Z bg;
    Air.moist_def 1_200_000Z; Air.light_def 230_000Z 1_044Z; Air.leaf_def 600_000Z; Air.mild_def 297_500Z (-800Z) 1_202Z;
    Air.clamp_def 14_400_000Z 25_000_000Z; Air.clamp_def 32_350Z 20_020Z;
    Air.below_def 1_200_000Z (-800Z) 1_202Z 650Z 4_300Z;
    Air.above_def 1_857_964_517_482Z 230_000Z 600_000Z 297_500Z 1_200_000Z 92_000Z 1_044Z (-800Z) 1_202Z 650Z 4_300Z; Air.damp_air_def 1_857_964_517_482Z 1_200_000Z 92_000Z 650Z 4_300Z; Air.clamp_def 263_402_314_307_489_764_800_000Z 228_685_640_000_000_000_000_000Z;
    let _ : {u : unit | Air.above 1_857_964_517_482Z 230_000Z 600_000Z 297_500Z 1_200_000Z 92_000Z 1_044Z (-800Z) 1_202Z 650Z 4_300Z = 61_548_865_288_982_610_739_200_000_000_000_000_000_000_000_000Z} = () in
    Air.above_def 1_857_964_517_486Z 230_000Z 600_000Z 297_500Z 1_200_000Z 92_000Z 1_044Z (-800Z) 1_202Z 650Z 4_300Z; Air.damp_air_def 1_857_964_517_486Z 1_200_000Z 92_000Z 650Z 4_300Z; Air.clamp_def 263_402_314_307_239_150_400_000Z 228_685_640_000_000_000_000_000Z;
    let _ : {u : unit | Air.above 1_857_964_517_486Z 230_000Z 600_000Z 297_500Z 1_200_000Z 92_000Z 1_044Z (-800Z) 1_202Z 650Z 4_300Z = 61_548_865_288_982_610_739_200_000_000_000_000_000_000_000_000Z} = () in
    let _ : {u : unit | gone = -1_000_000_000_000} = () in let _ : {u : unit | not (month_missing 0 y 3)} = () in
    let _ : {u : unit | Air.close 230_000Z 600_000Z 289_500Z 297_500Z 1_200_000Z 92_000Z 1_044Z (-800Z) 1_202Z 650Z 4_300Z bg} = () in
    let _ : {u : unit | Air.below 1_200_000Z (-800Z) 1_202Z 650Z 4_300Z = 11_445_716_282_000_000_000_000_000_000_000_000_000_000Z} = () in
    ())

(* 3 g of water in a kg of air. *)
let (dry @ total) (y : {y : year | item y.sun 3 = 230_000 && item y.ndvi 3 = 600_000 && item y.warm 3 = 297_500 && item y.cold 3 = 289_500 && item y.damp 3 = 300_000 && item y.press 3 = 92_000 && y.kind = 12}) (g : {g : int | growth_says 0 y 3 g}) : {u : unit | 2_499_122 <= g && g <= 2_499_123} =
  ghost_ (growth_says_def 0 y 3 g; month_missing_def 0 y 3; no_class_def 0 12; green_def y 3; 
    col_e_def 12; col_cold_def 12; col_mild_def 12; col_damp_def 12; col_dry_def 12; usual_vapour ();
    let bg = Bigint.of_int g in
    Air.close_def 230_000Z 600_000Z 297_500Z 289_500Z 300_000Z 92_000Z 1_044Z (-800Z) 1_202Z 650Z 4_300Z bg;
    Air.moist_def 300_000Z; Air.light_def 230_000Z 1_044Z; Air.leaf_def 600_000Z; Air.mild_def 289_500Z (-800Z) 1_202Z;
    Air.clamp_def 14_400_000Z 25_000_000Z; Air.clamp_def 24_350Z 20_020Z;
    Air.below_def 300_000Z (-800Z) 1_202Z 650Z 4_300Z;
    Air.above_def 3_046_619_438_931Z 230_000Z 600_000Z 289_500Z 300_000Z 92_000Z 1_044Z (-800Z) 1_202Z 650Z 4_300Z; Air.damp_air_def 3_046_619_438_931Z 300_000Z 92_000Z 650Z 4_300Z; Air.clamp_def 105_702_404_254_117_024_600_000Z 227_443_910_000_000_000_000_000Z;
    let _ : {u : unit | Air.above 3_046_619_438_931Z 230_000Z 600_000Z 289_500Z 300_000Z 92_000Z 1_044Z (-800Z) 1_202Z 650Z 4_300Z = 28_448_935_578_806_921_082_023_940_108_288_000_000_000_000_000Z} = () in
    Air.above_def 3_046_619_438_935Z 230_000Z 600_000Z 289_500Z 300_000Z 92_000Z 1_044Z (-800Z) 1_202Z 650Z 4_300Z; Air.damp_air_def 3_046_619_438_935Z 300_000Z 92_000Z 650Z 4_300Z; Air.clamp_def 105_702_404_253_867_771_000_000Z 227_443_910_000_000_000_000_000Z;
    let _ : {u : unit | Air.above 3_046_619_438_935Z 230_000Z 600_000Z 289_500Z 300_000Z 92_000Z 1_044Z (-800Z) 1_202Z 650Z 4_300Z = 28_448_935_578_739_836_518_912_789_114_880_000_000_000_000_000Z} = () in
    let _ : {u : unit | gone = -1_000_000_000_000} = () in let _ : {u : unit | not (month_missing 0 y 3)} = () in
    let _ : {u : unit | Air.close 230_000Z 600_000Z 297_500Z 289_500Z 300_000Z 92_000Z 1_044Z (-800Z) 1_202Z 650Z 4_300Z bg} = () in
    let _ : {u : unit | Air.below 300_000Z (-800Z) 1_202Z 650Z 4_300Z = 11_383_567_695_500_000_000_000_000_000_000_000_000_000Z} = () in
    ())

(* 110,000 Pa, more than at the sea. *)
let (high_pressure @ total) (y : {y : year | item y.sun 3 = 230_000 && item y.ndvi 3 = 600_000 && item y.warm 3 = 297_500 && item y.cold 3 = 289_500 && item y.damp 3 = 1_200_000 && item y.press 3 = 110_000 && y.kind = 12}) (g : {g : int | growth_says 0 y 3 g}) : {u : unit | 4_950_507 <= g && g <= 4_950_508} =
  ghost_ (growth_says_def 0 y 3 g; month_missing_def 0 y 3; no_class_def 0 12; green_def y 3; 
    col_e_def 12; col_cold_def 12; col_mild_def 12; col_damp_def 12; col_dry_def 12; usual_vapour ();
    let bg = Bigint.of_int g in
    Air.close_def 230_000Z 600_000Z 297_500Z 289_500Z 1_200_000Z 110_000Z 1_044Z (-800Z) 1_202Z 650Z 4_300Z bg;
    Air.moist_def 1_200_000Z; Air.light_def 230_000Z 1_044Z; Air.leaf_def 600_000Z; Air.mild_def 289_500Z (-800Z) 1_202Z;
    Air.clamp_def 14_400_000Z 25_000_000Z; Air.clamp_def 24_350Z 20_020Z;
    Air.below_def 1_200_000Z (-800Z) 1_202Z 650Z 4_300Z;
    Air.above_def 3_046_619_438_931Z 230_000Z 600_000Z 289_500Z 1_200_000Z 110_000Z 1_044Z (-800Z) 1_202Z 650Z 4_300Z; Air.damp_air_def 3_046_619_438_931Z 1_200_000Z 110_000Z 650Z 4_300Z; Air.clamp_def 210_528_804_320_992_698_400_000Z 228_685_640_000_000_000_000_000Z;
    let _ : {u : unit | Air.above 3_046_619_438_931Z 230_000Z 600_000Z 289_500Z 1_200_000Z 110_000Z 1_044Z (-800Z) 1_202Z 650Z 4_300Z = 56_662_101_811_916_829_444_515_868_721_152_000_000_000_000_000Z} = () in
    Air.above_def 3_046_619_438_935Z 230_000Z 600_000Z 289_500Z 1_200_000Z 110_000Z 1_044Z (-800Z) 1_202Z 650Z 4_300Z; Air.damp_air_def 3_046_619_438_935Z 1_200_000Z 110_000Z 650Z 4_300Z; Air.clamp_def 210_528_804_320_742_084_000_000Z 228_685_640_000_000_000_000_000Z;
    let _ : {u : unit | Air.above 3_046_619_438_935Z 230_000Z 600_000Z 289_500Z 1_200_000Z 110_000Z 1_044Z (-800Z) 1_202Z 650Z 4_300Z = 56_662_101_811_849_378_633_240_271_339_520_000_000_000_000_000Z} = () in
    let _ : {u : unit | gone = -1_000_000_000_000} = () in let _ : {u : unit | not (month_missing 0 y 3)} = () in
    let _ : {u : unit | Air.close 230_000Z 600_000Z 297_500Z 289_500Z 1_200_000Z 110_000Z 1_044Z (-800Z) 1_202Z 650Z 4_300Z bg} = () in
    let _ : {u : unit | Air.below 1_200_000Z (-800Z) 1_202Z 650Z 4_300Z = 11_445_716_282_000_000_000_000_000_000_000_000_000_000Z} = () in
    ())

(* 40,000 Pa. *)
let (low_pressure @ total) (y : {y : year | item y.sun 3 = 230_000 && item y.ndvi 3 = 600_000 && item y.warm 3 = 297_500 && item y.cold 3 = 289_500 && item y.damp 3 = 1_200_000 && item y.press 3 = 40_000 && y.kind = 12}) (g : {g : int | growth_says 0 y 3 g}) : {u : unit | 2_975_278 <= g && g <= 2_975_279} =
  ghost_ (growth_says_def 0 y 3 g; month_missing_def 0 y 3; no_class_def 0 12; green_def y 3; 
    col_e_def 12; col_cold_def 12; col_mild_def 12; col_damp_def 12; col_dry_def 12; usual_vapour ();
    let bg = Bigint.of_int g in
    Air.close_def 230_000Z 600_000Z 297_500Z 289_500Z 1_200_000Z 40_000Z 1_044Z (-800Z) 1_202Z 650Z 4_300Z bg;
    Air.moist_def 1_200_000Z; Air.light_def 230_000Z 1_044Z; Air.leaf_def 600_000Z; Air.mild_def 289_500Z (-800Z) 1_202Z;
    Air.clamp_def 14_400_000Z 25_000_000Z; Air.clamp_def 24_350Z 20_020Z;
    Air.below_def 1_200_000Z (-800Z) 1_202Z 650Z 4_300Z;
    Air.above_def 3_046_619_438_931Z 230_000Z 600_000Z 289_500Z 1_200_000Z 40_000Z 1_044Z (-800Z) 1_202Z 650Z 4_300Z; Air.damp_air_def 3_046_619_438_931Z 1_200_000Z 40_000Z 650Z 4_300Z; Air.clamp_def 126_528_804_320_992_698_400_000Z 228_685_640_000_000_000_000_000Z;
    let _ : {u : unit | Air.above 3_046_619_438_931Z 230_000Z 600_000Z 289_500Z 1_200_000Z 40_000Z 1_044Z (-800Z) 1_202Z 650Z 4_300Z = 34_054_190_426_337_309_444_515_868_721_152_000_000_000_000_000Z} = () in
    Air.above_def 3_046_619_438_935Z 230_000Z 600_000Z 289_500Z 1_200_000Z 40_000Z 1_044Z (-800Z) 1_202Z 650Z 4_300Z; Air.damp_air_def 3_046_619_438_935Z 1_200_000Z 40_000Z 650Z 4_300Z; Air.clamp_def 126_528_804_320_742_084_000_000Z 228_685_640_000_000_000_000_000Z;
    let _ : {u : unit | Air.above 3_046_619_438_935Z 230_000Z 600_000Z 289_500Z 1_200_000Z 40_000Z 1_044Z (-800Z) 1_202Z 650Z 4_300Z = 34_054_190_426_269_858_633_240_271_339_520_000_000_000_000_000Z} = () in
    let _ : {u : unit | gone = -1_000_000_000_000} = () in let _ : {u : unit | not (month_missing 0 y 3)} = () in
    let _ : {u : unit | Air.close 230_000Z 600_000Z 297_500Z 289_500Z 1_200_000Z 40_000Z 1_044Z (-800Z) 1_202Z 650Z 4_300Z bg} = () in
    let _ : {u : unit | Air.below 1_200_000Z (-800Z) 1_202Z 650Z 4_300Z = 11_445_716_282_000_000_000_000_000_000_000_000_000_000Z} = () in
    ())

(* 2, evergreen broadleaf: the only class with other limits of dryness at the lower end. *)
let (forest @ total) (y : {y : year | item y.sun 3 = 230_000 && item y.ndvi 3 = 600_000 && item y.warm 3 = 297_500 && item y.cold 3 = 289_500 && item y.damp 3 = 1_200_000 && item y.press 3 = 92_000 && y.kind = 2}) (g : {g : int | growth_says 0 y 3 g}) : {u : unit | 5_155_280 <= g && g <= 5_155_281} =
  ghost_ (growth_says_def 0 y 3 g; month_missing_def 0 y 3; no_class_def 0 2; green_def y 3; 
    col_e_def 2; col_cold_def 2; col_mild_def 2; col_damp_def 2; col_dry_def 2; usual_vapour ();
    let bg = Bigint.of_int g in
    Air.close_def 230_000Z 600_000Z 297_500Z 289_500Z 1_200_000Z 92_000Z 1_268Z (-800Z) 909Z 800Z 3_100Z bg;
    Air.moist_def 1_200_000Z; Air.light_def 230_000Z 1_268Z; Air.leaf_def 600_000Z; Air.mild_def 289_500Z (-800Z) 909Z;
    Air.clamp_def 14_400_000Z 25_000_000Z; Air.clamp_def 24_350Z 17_090Z;
    Air.below_def 1_200_000Z (-800Z) 909Z 800Z 3_100Z;
    Air.above_def 3_046_619_438_931Z 230_000Z 600_000Z 289_500Z 1_200_000Z 92_000Z 1_268Z (-800Z) 909Z 800Z 3_100Z; Air.damp_air_def 3_046_619_438_931Z 1_200_000Z 92_000Z 800Z 3_100Z; Air.clamp_def 113_744_484_320_992_698_400_000Z 144_103_280_000_000_000_000_000Z;
    let _ : {u : unit | Air.above 3_046_619_438_931Z 230_000Z 600_000Z 289_500Z 1_200_000Z 92_000Z 1_268Z (-800Z) 909Z 800Z 3_100Z = 31_740_096_786_610_764_234_475_364_917_248_000_000_000_000_000Z} = () in
    Air.above_def 3_046_619_438_935Z 230_000Z 600_000Z 289_500Z 1_200_000Z 92_000Z 1_268Z (-800Z) 909Z 800Z 3_100Z; Air.damp_air_def 3_046_619_438_935Z 1_200_000Z 92_000Z 800Z 3_100Z; Air.clamp_def 113_744_484_320_742_084_000_000Z 144_103_280_000_000_000_000_000Z;
    let _ : {u : unit | Air.above 3_046_619_438_935Z 230_000Z 600_000Z 289_500Z 1_200_000Z 92_000Z 1_268Z (-800Z) 909Z 800Z 3_100Z = 31_740_096_786_540_830_950_592_602_644_480_000_000_000_000_000Z} = () in
    let _ : {u : unit | gone = -1_000_000_000_000} = () in let _ : {u : unit | not (month_missing 0 y 3)} = () in
    let _ : {u : unit | Air.close 230_000Z 600_000Z 297_500Z 289_500Z 1_200_000Z 92_000Z 1_268Z (-800Z) 909Z 800Z 3_100Z bg} = () in
    let _ : {u : unit | Air.below 1_200_000Z (-800Z) 909Z 800Z 3_100Z = 6_156_812_638_000_000_000_000_000_000_000_000_000_000Z} = () in
    ())

(* 8. At 0 degrees: 1,343,022. *)
let (frost @ total) (y : {y : year | item y.sun 3 = 230_000 && item y.ndvi 3 = 600_000 && item y.warm 3 = 273_150 && item y.cold 3 = 270_150 && item y.damp 3 = 200_000 && item y.press 3 = 92_000 && y.kind = 12}) (g : {g : int | growth_says 0 y 3 g}) : {u : unit | 1_343_021 <= g && g <= 1_343_022} =
  ghost_ (growth_says_def 0 y 3 g; month_missing_def 0 y 3; no_class_def 0 12; green_def y 3; 
    col_e_def 12; col_cold_def 12; col_mild_def 12; col_damp_def 12; col_dry_def 12; freezing ();
    let bg = Bigint.of_int g in
    Air.close_def 230_000Z 600_000Z 273_150Z 270_150Z 200_000Z 92_000Z 1_044Z (-800Z) 1_202Z 650Z 4_300Z bg;
    Air.moist_def 200_000Z; Air.light_def 230_000Z 1_044Z; Air.leaf_def 600_000Z; Air.mild_def 270_150Z (-800Z) 1_202Z;
    Air.clamp_def 14_400_000Z 25_000_000Z; Air.clamp_def 5_000Z 20_020Z;
    Air.below_def 200_000Z (-800Z) 1_202Z 650Z 4_300Z;
    Air.above_def 611_199_999_998Z 230_000Z 600_000Z 270_150Z 200_000Z 92_000Z 1_044Z (-800Z) 1_202Z 650Z 4_300Z; Air.damp_air_def 611_199_999_998Z 200_000Z 92_000Z 650Z 4_300Z; Air.clamp_def 248_122_233_280_124_551_200_000Z 227_305_940_000_000_000_000_000Z;
    let _ : {u : unit | Air.above 611_199_999_998Z 230_000Z 600_000Z 270_150Z 200_000Z 92_000Z 1_044Z (-800Z) 1_202Z 650Z 4_300Z = 15_279_103_482_635_980_800_000_000_000_000_000_000_000_000_000Z} = () in
    Air.above_def 611_200_000_002Z 230_000Z 600_000Z 270_150Z 200_000Z 92_000Z 1_044Z (-800Z) 1_202Z 650Z 4_300Z; Air.damp_air_def 611_200_000_002Z 200_000Z 92_000Z 650Z 4_300Z; Air.clamp_def 248_122_233_279_875_448_800_000Z 227_305_940_000_000_000_000_000Z;
    let _ : {u : unit | Air.above 611_200_000_002Z 230_000Z 600_000Z 270_150Z 200_000Z 92_000Z 1_044Z (-800Z) 1_202Z 650Z 4_300Z = 15_279_103_482_635_980_800_000_000_000_000_000_000_000_000_000Z} = () in
    let _ : {u : unit | gone = -1_000_000_000_000} = () in let _ : {u : unit | not (month_missing 0 y 3)} = () in
    let _ : {u : unit | Air.close 230_000Z 600_000Z 273_150Z 270_150Z 200_000Z 92_000Z 1_044Z (-800Z) 1_202Z 650Z 4_300Z bg} = () in
    let _ : {u : unit | Air.below 200_000Z (-800Z) 1_202Z 650Z 4_300Z = 11_376_662_297_000_000_000_000_000_000_000_000_000_000Z} = () in
    ())

(* 6. Just below the NDVI where a leaf takes in all: 7,712,827. *)
let (below_cap @ total) (y : {y : year | item y.sun 3 = 230_000 && item y.ndvi 3 = 941_935 && item y.warm 3 = 297_500 && item y.cold 3 = 289_500 && item y.damp 3 = 1_200_000 && item y.press 3 = 92_000 && y.kind = 12}) (g : {g : int | growth_says 0 y 3 g}) : {u : unit | 7_712_827 <= g && g <= 7_712_828} =
  ghost_ (growth_says_def 0 y 3 g; month_missing_def 0 y 3; no_class_def 0 12; green_def y 3; 
    col_e_def 12; col_cold_def 12; col_mild_def 12; col_damp_def 12; col_dry_def 12; usual_vapour ();
    let bg = Bigint.of_int g in
    Air.close_def 230_000Z 941_935Z 297_500Z 289_500Z 1_200_000Z 92_000Z 1_044Z (-800Z) 1_202Z 650Z 4_300Z bg;
    Air.moist_def 1_200_000Z; Air.light_def 230_000Z 1_044Z; Air.leaf_def 941_935Z; Air.mild_def 289_500Z (-800Z) 1_202Z;
    Air.clamp_def 24_999_985Z 25_000_000Z; Air.clamp_def 24_350Z 20_020Z;
    Air.below_def 1_200_000Z (-800Z) 1_202Z 650Z 4_300Z;
    Air.above_def 3_046_619_438_931Z 230_000Z 941_935Z 289_500Z 1_200_000Z 92_000Z 1_044Z (-800Z) 1_202Z 650Z 4_300Z; Air.damp_air_def 3_046_619_438_931Z 1_200_000Z 92_000Z 650Z 4_300Z; Air.clamp_def 188_928_804_320_992_698_400_000Z 228_685_640_000_000_000_000_000Z;
    let _ : {u : unit | Air.above 3_046_619_438_931Z 230_000Z 941_935Z 289_500Z 1_200_000Z 92_000Z 1_044Z (-800Z) 1_202Z 650Z 4_300Z = 88_278_833_984_397_657_858_831_600_714_636_748_800_000_000_000Z} = () in
    Air.above_def 3_046_619_438_935Z 230_000Z 941_935Z 289_500Z 1_200_000Z 92_000Z 1_044Z (-800Z) 1_202Z 650Z 4_300Z; Air.damp_air_def 3_046_619_438_935Z 1_200_000Z 92_000Z 650Z 4_300Z; Air.clamp_def 188_928_804_320_742_084_000_000Z 228_685_640_000_000_000_000_000Z;
    let _ : {u : unit | Air.above 3_046_619_438_935Z 230_000Z 941_935Z 289_500Z 1_200_000Z 92_000Z 1_044Z (-800Z) 1_202Z 650Z 4_300Z = 88_278_833_984_280_555_826_183_839_228_050_688_000_000_000_000Z} = () in
    let _ : {u : unit | gone = -1_000_000_000_000} = () in let _ : {u : unit | not (month_missing 0 y 3)} = () in
    let _ : {u : unit | Air.close 230_000Z 941_935Z 297_500Z 289_500Z 1_200_000Z 92_000Z 1_044Z (-800Z) 1_202Z 650Z 4_300Z bg} = () in
    let _ : {u : unit | Air.below 1_200_000Z (-800Z) 1_202Z 650Z 4_300Z = 11_445_716_282_000_000_000_000_000_000_000_000_000_000Z} = () in
    ())

(* 6. From there on, up to 1,000,000: 7,712,832. *)
let (full_leaf @ total) (y : {y : year | item y.sun 3 = 230_000 && 941_936 <= item y.ndvi 3 && item y.ndvi 3 <= 1_000_000 && item y.warm 3 = 297_500 && item y.cold 3 = 289_500 && item y.damp 3 = 1_200_000 && item y.press 3 = 92_000 && y.kind = 12}) (g : {g : int | growth_says 0 y 3 g}) : {u : unit | 7_712_832 <= g && g <= 7_712_833} =
  ghost_ (growth_says_def 0 y 3 g; month_missing_def 0 y 3; no_class_def 0 12; green_def y 3; 
    col_e_def 12; col_cold_def 12; col_mild_def 12; col_damp_def 12; col_dry_def 12; usual_vapour ();
    let bg = Bigint.of_int g in let bn = Bigint.of_int (item y.ndvi 3) in
    Air.close_def 230_000Z bn 297_500Z 289_500Z 1_200_000Z 92_000Z 1_044Z (-800Z) 1_202Z 650Z 4_300Z bg;
    Air.moist_def 1_200_000Z; Air.light_def 230_000Z 1_044Z; Air.leaf_def bn; Air.mild_def 289_500Z (-800Z) 1_202Z;
    Air.clamp_def (Bigint.sub (Bigint.mul 31Z bn) 4_200_000Z) 25_000_000Z; Air.clamp_def 24_350Z 20_020Z;
    Air.below_def 1_200_000Z (-800Z) 1_202Z 650Z 4_300Z;
    Air.above_def 3_046_619_438_931Z 230_000Z bn 289_500Z 1_200_000Z 92_000Z 1_044Z (-800Z) 1_202Z 650Z 4_300Z; Air.damp_air_def 3_046_619_438_931Z 1_200_000Z 92_000Z 650Z 4_300Z; Air.clamp_def 188_928_804_320_992_698_400_000Z 228_685_640_000_000_000_000_000Z;
    let _ : {u : unit | Air.above 3_046_619_438_931Z 230_000Z bn 289_500Z 1_200_000Z 92_000Z 1_044Z (-800Z) 1_202Z 650Z 4_300Z = 88_278_886_951_729_828_896_728_938_752_000_000_000_000_000_000Z} = () in
    Air.above_def 3_046_619_438_935Z 230_000Z bn 289_500Z 1_200_000Z 92_000Z 1_044Z (-800Z) 1_202Z 650Z 4_300Z; Air.damp_air_def 3_046_619_438_935Z 1_200_000Z 92_000Z 650Z 4_300Z; Air.clamp_def 188_928_804_320_742_084_000_000Z 228_685_640_000_000_000_000_000Z;
    let _ : {u : unit | Air.above 3_046_619_438_935Z 230_000Z bn 289_500Z 1_200_000Z 92_000Z 1_044Z (-800Z) 1_202Z 650Z 4_300Z = 88_278_886_951_612_726_793_819_915_520_000_000_000_000_000_000Z} = () in
    let _ : {u : unit | gone = -1_000_000_000_000} = () in let _ : {u : unit | not (month_missing 0 y 3)} = () in
    let _ : {u : unit | Air.close 230_000Z bn 297_500Z 289_500Z 1_200_000Z 92_000Z 1_044Z (-800Z) 1_202Z 650Z 4_300Z bg} = () in
    let _ : {u : unit | Air.below 1_200_000Z (-800Z) 1_202Z 650Z 4_300Z = 11_445_716_282_000_000_000_000_000_000_000_000_000_000Z} = () in
    ())

(* 10. *)
let (ratios @ total) () : {u : unit | round 2_500_000_000 5_000 = 500_000 && round 2_000_000 3 = 666_667 && round 6_000_000_000 5_000 = 1_200_000} =
  ghost_ (Plain.round_says 2_500_000_000 5_000; Plain.Exact.nearest_def 2_500_000_000 5_000 (round 2_500_000_000 5_000); Plain.round_says 2_000_000 3; Plain.Exact.nearest_def 2_000_000 3 (round 2_000_000 3);
    Plain.round_says 6_000_000_000 5_000; Plain.Exact.nearest_def 6_000_000_000 5_000 (round 6_000_000_000 5_000))

(* 12. For B and F with [dry] 1: 487,500.5 goes up; and halves below 0 go up too. *)
let (halves @ total) () : {u : unit | round 975_001 2 = 487_501 && round (-7) 2 = -3} =
  ghost_ (Plain.round_says 975_001 2; Plain.Exact.nearest_def 975_001 2 (round 975_001 2); Plain.round_says (-7) 2; Plain.Exact.nearest_def (-7) 2 (round (-7) 2))
