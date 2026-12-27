(* The examples of section 7 of the rule, and cases at the limits of the ranges. Not a proof: it runs
   the code, and the definition as well, which has to accept the expected figure and no other near it. *)
open Tools
open Report_spec

let m = missing
let crit = 384_145_882
let ran = ref 0
let wrong = ref 0
let check name ok = incr ran; if not ok then begin incr wrong; Printf.printf "WRONG: %s\n" name end
let ia l : int iarray = Iarray.of_list l
let big = Bigint.of_int

(* {1 The tools} *)

let whole : Slope.top = 100_000_000_000
let every : Values.range = { Values.low = -100_000_000_000; high = 100_000_000_000 }

let mean l least expected =
  let a = ia l in let n = List.length l in
  let r : Means.small = green in
  let places : {n : int | 0 <= n && n <= 100} = assume_ n in
  check (Printf.sprintf "mean %d" expected) (Means.mean_of Rounding.Nearest r a 0 places least m = expected);
  let is q = Means.is_mean Rounding.Nearest r a 0 n least m q in
  check (Printf.sprintf "the definition takes only the mean %d" expected) (is expected && not (is (expected + 1)) && not (is (expected - 1)))

let slope name l expected =
  let a = ia l in let n = List.length l in
  let places : Slope.length = assume_ n in
  check (Printf.sprintf "%s: slope %d" name expected) (Slope.slope_of whole every a places = expected);
  let is q = is_slope every a n q in
  check (Printf.sprintf "%s: the definition takes only the slope %d" name expected) (is expected && not (is (expected + 1)) && not (is (expected - 1)))

let trend_is name l expected = check (Printf.sprintf "%s: trend %d" name expected) (trend every (ia l) (List.length l) crit = expected)
let s_and_v name l expected variance =
  let a = ia l in let n = List.length l in
  check (Printf.sprintf "%s: S = %d and V = %d" name expected variance) (s every a n = expected && Bigint.equal (v every a n) (big variance))

let () =
  mean [ 800_000; m; 1_000_000; 900_001 ] 1 900_000; mean [ 800_000; m; 1_000_000; 900_001 ] 4 m;
  mean [ m; m ] 1 m; mean [] 1 m; mean [ 0; 0 ] 1 0; mean [ 3; 4 ] 1 4; mean [ -3; -4 ] 1 (-3);
  let up = [ 1; 2; 3; 8; 4; 5; 6; 7 ] in
  s_and_v "example 3" up 20 1_176; trend_is "example 3" up 1; slope "example 3" up 83;
  let sixteen = [ 1; 2; 8; 3; 4; 5; 7; 6 ] in
  s_and_v "example 3, less" sixteen 16 1_176; trend_is "example 3, less" sixteen 0; slope "example 3, less" sixteen 75;
  let eighteen = [ 1; 2; 3; 8; 4; 5; 7; 6 ] in
  s_and_v "example 3, between" eighteen 18 1_176; trend_is "example 3, between" eighteen 1;
  trend_is "four values" [ 1; 2; 3; 4 ] m; slope "four values" [ 1; 2; 3; 4 ] 100;
  s_and_v "five values" [ 1; 2; 3; 4; 5 ] 10 300; trend_is "five values" [ 1; 2; 3; 4; 5 ] 1;
  let gaps = [ m; 1; 2; m; 3; 4; 5 ] in
  s_and_v "gaps" gaps 10 300; trend_is "gaps" gaps 1; slope "gaps" gaps 78;
  s_and_v "ties" [ 1; 1; 2; 3; 4 ] 9 282; trend_is "ties" [ 1; 1; 2; 3; 4 ] 1;
  let flat = [ 1; 1; 1; 1; 1; 1; 1; 2; 3 ] in
  s_and_v "trend with slope 0" flat 15 858; trend_is "trend with slope 0" flat 1; slope "trend with slope 0" flat 0;
  let same = List.init 8 (fun _ -> 5) in
  s_and_v "all equal" same 0 0; trend_is "all equal" same 0; slope "all equal" same 0;
  let down = List.init 8 (fun i -> 8 - i) in
  s_and_v "falling" down (-28) 1_176; trend_is "falling" down (-1); slope "falling" down (-100);
  slope "example 8" [ 10; m; 14; 10 ] 0; slope "example 8, falling" [ 10; 0; m; 4 ] (-200); slope "example 8, halves" [ 0; 1; 1 ] 50;
  slope "one value" [ 7 ] m; slope "one value and gaps" [ m; 7; m ] m; slope "no value" [] m;
  (* Equality is no trend: 18 x 19^2 x 10^8 = crit x 1,176 has no whole solution, 18 x 16 x 10^8 = crit x 288 has. *)
  check "equality is by chance" (Big.by_chance 5 (big 288) 100_000_000 && not (Big.by_chance 5 (big 288) 99_999_999) && Big.by_chance (-5) (big 288) 100_000_000);
  (* The furthest values and distances. *)
  let far = List.init 260 (fun i -> if i = 0 then -100_000_000_000 else if i = 259 then 100_000_000_000 else m) in
  slope "largest values, far apart" far 77_220_077_220; slope "largest values" [ -100_000_000_000; 100_000_000_000 ] 20_000_000_000_000;
  slope "largest fall" [ 100_000_000_000; -100_000_000_000 ] (-20_000_000_000_000);
  (* 1/258 and 1/259 are the two nearest quotients there can be: 100/2 (1/258 + 1/259) is 0.387. *)
  let near = List.init 260 (fun i -> if i = 0 then 0 else if i >= 258 then 100_000_000 else m) in
  slope "nearest quotients" near 38_610_039

(* {1 Whole watersheds} *)

let gone n = ia (List.init n (fun _ -> m))
let weeks_with (a, b) = ia (List.init a (fun _ -> 2) @ List.init b (fun _ -> 3) @ [ 0; 1 ])

let blank n = {
  n; k = 0; rain = gone n; kharif = gone n; runoff = gone n; storage = gone n; intensity = gone n; one = gone n; two = gone n; three = gone n;
  farmland = m; labels = Iarray.of_list (List.init n (fun _ -> ia [])); spell = gone n; onset = gone n; ndvi = ia []; season = ia [];
  least = 1; drop = 0; crit; level = 0; weeks = 5; sure = 0; peak = 0; by = 0; dates = 20 }

let accepts i r = valid i && right i r

(* [get] reads a figure and [put] writes one. *)
let figure name i get put expected =
  match Report.report i with
  | None -> check (name ^ ": refused") false
  | Some r ->
    check (Printf.sprintf "%s: %d and not %d" name expected (get r)) (get r = expected);
    check (Printf.sprintf "%s: the definition takes only %d" name expected)
      (accepts i (put r expected) && not (accepts i (put r (expected + 1))) && not (accepts i (put r (expected - 1))))

let kharif_share name i = figure name i (fun r -> r.kharif_share) (fun r x -> { r with kharif_share = x })
let category name i = figure name i (fun r -> r.drought_category) (fun r x -> { r with drought_category = x })
let drought_weeks name i = figure name i (fun r -> r.drought_weeks) (fun r x -> { r with drought_weeks = x })
let ground name i = figure name i (fun r -> r.ground_trend) (fun r x -> { r with ground_trend = x })
let onset name i a b c =
  figure name i (fun r -> r.onset_range) (fun r x -> { r with onset_range = x }) a;
  figure name i (fun r -> r.onset_first) (fun r x -> { r with onset_first = x }) b;
  figure name i (fun r -> r.onset_last) (fun r x -> { r with onset_last = x }) c

let one_share name i expected =
  match Report.report i with
  | None -> check (name ^ ": refused") false
  | Some r ->
    check (Printf.sprintf "%s: %s" name (Bigint.to_string r.one_share)) (Bigint.to_string r.one_share = expected);
    check (name ^ ": the definition") (accepts i r && not (accepts i { r with one_share = Bigint.add r.one_share (big 1) }))

let () =
  let falls = { (blank 8) with storage = ia (List.init 8 (fun _ -> -10)) } in
  ground "steady fall, yearly change" falls 0; ground "steady fall, running total" { falls with level = 1 } (-1);
  (match Report.report { (blank 4) with storage = ia [ 10; -30; m; 5 ] } with
   | Some r -> check "running total with a gap" (Iarray.to_list r.running = [ 10; -20; m; m ])
   | None -> check "running total" false);
  kharif_share "example 10" { (blank 3) with kharif = ia [ 600; 500; m ]; rain = ia [ 1_000; 1_000; 1_000 ] } 5_500;
  kharif_share "no rain" { (blank 1) with kharif = ia [ 600 ]; rain = ia [ 0 ] } m;
  kharif_share "no kharif rain" { (blank 2) with kharif = ia [ 0; 0 ]; rain = ia [ 5; 5 ] } 0;
  let gap = { (blank 2) with kharif = ia [ 1; 2 ]; rain = ia [ 3; m ] } in
  kharif_share "a year without rain" gap 3_333; kharif_share "too few years" { gap with least = 2 } m;
  let crop l farmland = { (blank (List.length l)) with one = ia l; farmland } in
  one_share "example 11" (crop [ 20; m; 10 ] 40) "375000"; one_share "no farmland" (crop [ 20; m; 10 ] 0) (string_of_int m);
  one_share "farmland missing" (crop [ 20; m; 10 ] m) (string_of_int m);
  one_share "nothing grown" (crop [ 0; 0 ] 40) "0"; one_share "more than the whole" (crop [ 50 ] 40) "1250000";
  one_share "above 63 bits" (crop [ 100_000_000_000_000 ] 1) "100000000000000000000";
  one_share "a product of 10^22" (crop (List.init 100 (fun _ -> 100_000_000_000_000)) 100_000_000_000_000) "1000000";
  let labels l = Iarray.of_list l in
  let five = { (blank 5) with labels = labels [ weeks_with (0, 0); weeks_with (4, 0); weeks_with (5, 0); weeks_with (0, 4); ia [] ] } in
  category "example 12" five 1; category "six weeks" { five with weeks = 6 } 0; category "not sure" { five with sure = 1 } m;
  drought_weeks "example 12" five 9; drought_weeks "worst single year" { five with peak = 1 } 5;
  category "five known years wanted" { five with least = 5 } m; drought_weeks "five known years wanted" { five with least = 5 } m;
  category "four known years wanted" { five with least = 4 } 1;
  let three = { (blank 3) with labels = labels [ weeks_with (5, 0); weeks_with (3, 2); ia [] ]; sure = 1 } in
  category "example 13" three 2; drought_weeks "example 13" three 7;
  category "a week without a class" { (blank 1) with labels = labels [ ia [ 1; 2; -1 ] ]; weeks = 1 } m;
  let onsets = { (blank 4) with onset = ia [ 624; 628; m; 531 ] } in
  onset "example 14" onsets 28 531 628;
  let single = { (blank 1) with onset = ia [ 601 ] } in
  onset "a single onset" single 0 601 601; onset "two onsets wanted" { single with least = 2 } m m m;
  onset "all of the year" { (blank 2) with onset = ia [ 1231; 301 ] } 305 301 1231;
  check "day numbers" (List.for_all (fun (v, d) -> day_number (ia [ v ]) 0 = d) [ (301, 60); (531, 151); (624, 175); (628, 179); (701, 182); (1231, 365) ]);
  let dry = { (blank 4) with spell = ia [ 3; m; 0; 4 ] } in
  figure "spell mean" dry (fun r -> r.spell_mean) (fun r x -> { r with spell_mean = x }) 23_333;
  figure "spell max" dry (fun r -> r.spell_max) (fun r x -> { r with spell_max = x }) 4;
  figure "spells, four wanted" { dry with least = 4 } (fun r -> r.spell_max) (fun r x -> { r with spell_max = x }) m

(* Example 15, without NDVI. *)
let () =
  let rain = [ 937_060; 438_507; 591_844; 1_056_299; 1_306_497; 600_252; 627_215; 817_446 ] in
  let storage = [ 91_934; -46_529; -107_055; 150_150; 206_364; -210_535; 14_685; -32_943 ] in
  let intensity = [ 11_859; 9_800; 9_082; 16_776; 16_410; 14_832; 9_876; 17_010; 13_697 ] in
  let w = List.map (fun x -> weeks_with (x, 0)) [ 0; 4; 0; 0; 0; 0; 4; 4; 4 ] in
  let i = { (blank 9) with rain = ia (rain @ [ m ]); storage = ia (storage @ [ m ]); intensity = ia intensity; labels = Iarray.of_list w } in
  s_and_v "example 15, rain" rain 6 1_176; s_and_v "example 15, storage" storage (-2) 1_176;
  let total = List.rev (fst (List.fold_left (fun (l, t) x -> ((t + x) :: l, t + x)) ([], 0) storage)) in
  s_and_v "example 15, running total" total 2 1_176;
  figure "rain mean" i (fun r -> r.rain_mean) (fun r x -> { r with rain_mean = x }) 796_890;
  figure "rain trend" i (fun r -> r.rain_trend) (fun r x -> { r with rain_trend = x }) 0;
  figure "storage mean" i (fun r -> r.storage_mean) (fun r x -> { r with storage_mean = x }) 8_259;
  ground "storage" i 0; ground "storage, running" { i with level = 1 } 0;
  figure "intensity mean" i (fun r -> r.intensity_mean) (fun r x -> { r with intensity_mean = x }) 13_260;
  let slope i = figure "intensity slope" i (fun r -> r.intensity_slope) (fun r x -> { r with intensity_slope = x }) in
  let trend i = figure "intensity trend" i (fun r -> r.intensity_trend) (fun r x -> { r with intensity_trend = x }) in
  slope i 21_488; trend i 0; slope { i with drop = 3 } 113_775; trend { i with drop = 3 } 0; slope { i with drop = 9 } m; trend { i with drop = 99 } m;
  slope { i with drop = 8 } m; category "example 15" i 0

(* NDVI by date and by year. *)
let () =
  let i = { (blank 3) with k = 7; ndvi = ia [ 1; 2; m; 4; 5; 9; 9 ]; season = ia [ 1; 1; 1; 2; 2; 3; 3 ]; dates = 2 } in
  let slope i = figure "NDVI slope" i (fun r -> r.ndvi_slope) (fun r x -> { r with ndvi_slope = x }) in
  let trend i = figure "NDVI trend" i (fun r -> r.ndvi_trend) (fun r x -> { r with ndvi_trend = x }) in
  (* The fifteen quotients in order: 0, six times 1, 4/3, 7/5, 8/5, 5/3, 7/4, 2, 5/2, 4. *)
  slope i 133; trend i 1;
  (* The years have 1.5, 4.5 and 9, rounded to 2, 5 and 9. *)
  slope { i with by = 1 } 350; trend { i with by = 1 } m;
  slope { i with by = 1; dates = 3 } m;
  figure "NDVI mean" i (fun r -> r.ndvi_mean) (fun r x -> { r with ndvi_mean = x }) 5

(* {1 Refused, and at the limits} *)

let () =
  let good = { (blank 2) with k = 2; ndvi = ia [ 1; m ]; season = ia [ 1; 2 ]; labels = Iarray.of_list [ ia [ 0 ]; ia [ 7; max_int ] ] } in
  let kept name i = check (name ^ " is kept") (Option.is_some (Report.report i)) in
  let refused name i = check (name ^ " is refused") (Option.is_none (Report.report i)) in
  kept "a small watershed" good; kept "one with all missing" (blank 1); kept "100 years" (blank 100);
  refused "no year" (blank 0); refused "101 years" (blank 101); refused "a list of the wrong length" { good with n = 3 };
  let lists = [
    ("rain", (fun a -> { good with rain = a }), 0, 100_000_000); ("kharif", (fun a -> { good with kharif = a }), 0, 100_000_000);
    ("runoff", (fun a -> { good with runoff = a }), 0, 100_000_000); ("storage", (fun a -> { good with storage = a }), -100_000_000, 100_000_000);
    ("intensity", (fun a -> { good with intensity = a }), 0, 30_000); ("one", (fun a -> { good with one = a }), 0, 100_000_000_000_000);
    ("two", (fun a -> { good with two = a }), 0, 100_000_000_000_000); ("three", (fun a -> { good with three = a }), 0, 100_000_000_000_000);
    ("spell", (fun a -> { good with spell = a }), 0, 53); ("ndvi", (fun a -> { good with ndvi = a }), -1_000_000, 1_000_000) ] in
  List.iter (fun (name, put, low, high) ->
    kept name (put (ia [ low; high ])); kept name (put (ia [ m; high ]));
    List.iter (fun v -> refused (Printf.sprintf "%s of %d" name v) (put (ia [ v; low ])); refused (Printf.sprintf "%s of %d" name v) (put (ia [ low; v ])))
      [ low - 1; high + 1; m - 1; m + 1; max_int; min_int ];
    refused (name ^ " with a year too few") (put (ia [ low ])); refused (name ^ " with a year too many") (put (ia [ low; low; low ]))) lists;
  let arguments = [
    ("least", (fun v -> { good with least = v }), 1, 100); ("drop", (fun v -> { good with drop = v }), 0, 99); ("crit", (fun v -> { good with crit = v }), 0, 1_000_000_000);
    ("level", (fun v -> { good with level = v }), 0, 1); ("weeks", (fun v -> { good with weeks = v }), 1, 53); ("sure", (fun v -> { good with sure = v }), 0, 1);
    ("peak", (fun v -> { good with peak = v }), 0, 1); ("by", (fun v -> { good with by = v }), 0, 1); ("dates", (fun v -> { good with dates = v }), 1, 27);
    ("farmland", (fun v -> { good with farmland = v }), 0, 100_000_000_000_000) ] in
  List.iter (fun (name, put, low, high) ->
    kept name (put low); kept name (put high); refused name (put (low - 1)); refused name (put (high + 1));
    if name <> "farmland" then refused (name ^ " missing") (put m)) arguments;
  kept "farmland missing" { good with farmland = m };
  List.iter (fun v -> kept (Printf.sprintf "onset %d" v) { good with onset = ia [ m; v ] }) [ 301; 331; 430; 531; 630; 731; 831; 930; 1031; 1130; 1231 ];
  List.iter (fun v -> refused (Printf.sprintf "onset %d" v) { good with onset = ia [ m; v ] }) [ 300; 332; 431; 532; 631; 732; 832; 931; 1032; 1131; 1232; 1301; 229; 228; 101; 0; -1; -331; 600 ];
  let seasons l = { good with season = ia l } in
  kept "one season" (seasons [ 2; 2 ]); refused "a falling season" (seasons [ 2; 1 ]); refused "season 0" (seasons [ 0; 1 ]); refused "season 3 of 2" (seasons [ 1; 3 ]);
  refused "a missing season" (seasons [ m; 1 ]); refused "a season too few" (seasons [ 1 ]);
  let labels a = { good with labels = Iarray.of_list a } in
  let long n = ia (List.init n (fun _ -> 0)) in
  kept "53 weeks" (labels [ long 53; long 0 ]); refused "54 weeks" (labels [ long 53; long 54 ]); refused "labels of one year" (labels [ long 3 ]);
  let dates k = { (blank 1) with k; ndvi = ia (List.init k (fun i -> i)); season = ia (List.init k (fun _ -> 1)) } in
  kept "260 dates" (dates 260); refused "261 dates" (dates 261)

(* A watershed in which everything is missing. *)
let () =
  match Report.report { (blank 8) with k = 9; ndvi = gone 9; season = ia (List.init 9 (fun _ -> 3)) } with
  | None -> check "all missing" false
  | Some r ->
    check "all missing" (List.for_all (fun v -> v = m) [ r.rain_mean; r.runoff_mean; r.storage_mean; r.intensity_mean; r.rain_trend; r.intensity_trend; r.ground_trend;
      r.ndvi_trend; r.intensity_slope; r.ndvi_slope; r.kharif_share; r.drought_category; r.drought_weeks; r.spell_mean; r.spell_max; r.onset_range; r.onset_first;
      r.onset_last; r.ndvi_mean ] && List.for_all (fun q -> Bigint.equal q (big m)) [ r.one_share; r.two_share; r.three_share ])

let () = Printf.printf "%d checks, %d wrong\n" !ran !wrong; if !wrong > 0 then exit 1
