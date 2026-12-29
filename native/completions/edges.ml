(* The worked examples of rule.md, with answers found by hand. Ends with an error when one is wrong. *)
let count = ref 0 and wrong = ref 0
let is job wanted =
  incr count;
  let a = try Job.answer job with Job.Bad why -> "bad line: " ^ why in
  if a <> wanted then begin incr wrong; Printf.printf "WRONG  %s\n  wanted %s\n  found  %s\n" job wanted a end
let times n w = String.concat " " (List.init n (fun _ -> w))
let say = Printf.sprintf
let none = "-1000000000000"

(* 106 and 116. A pixel of 30 m has 9,000,000 square centimetres. *)
let () =
  List.iter (fun (job, a, b) ->
    is (say "%s 1 5 9000000  %d %d 1 10 11" job a b) "18000000 1800 0";
    is (say "%s 1 4 9000000  %d 0 14 -1" job a) "9000000 900 18000000";
    is (say "%s 2 1 9000000 9000400  %d %d" job a b) "18000400 1800 0";
    is (say "%s 1 1 5000  %d" job b) "5000 1 0"; is (say "%s 1 1 4999  %d" job b) "4999 0 0";
    is (say "%s 1 2 9000000  1 1" job) "0 0 0"; is (say "%s 0 0" job) "0 0 0"; is (say "%s 1 2 9000000  -1 -1" job) "0 0 0";
    is (say "%s 1 1 9000000  -2" job) "refused"; is (say "%s 1 1 0  %d" job a) "refused"; is (say "%s 1 1 2000000001  %d" job a) "refused";
    is (say "%s 1 1 2000000000  %d" job a) "2000000000 200000 0")
    ["trees", 6, 13; "single", 8, 9];
  is "uneven 2 10000 10000 2  2 6 8  2 1 9" "10000 1 0 | 20000 2 0 | 0 1000 1000 1414";
  is "uneven 2 10000 10000 2  2 6 8  1 1" "refused | refused | refused"; is "uneven 1 10000 2  1 6  1 8" "refused | refused | 0 1000";
  (* 0 and every value above 13 are land without data *)
  is "trees 2 3 10000 20000  0 6 200  -1 14 13" "30000 3 40000"

(* 58. Pixels of 100 square centimetres. *)
let () =
  let years n m = times n m in
  let twenty k = times k "8" ^ " " ^ times (20 - k) "7" in
  is ("sown 9 8 1 4 100 " ^ years 8 "8 10 11 8" ^ " 8 8 8 9") "percent 300 3200 7500 2 400 400";
  is ("sown 9 8 1 20 100 " ^ years 8 (twenty 20) ^ " " ^ twenty 17) "percent 1700 16000 8500 0 2000 2000";
  is ("sown 9 8 1 20 100 " ^ years 8 (twenty 20) ^ " " ^ twenty 16) "percent 1600 16000 8000 1 2000 2000";
  is ("sown 9 8 1 3 100 " ^ years 8 "8 8 8" ^ " 8 7 7") "percent 100 2400 3333 2 300 300";
  is ("sown 9 8 1 4 100 " ^ years 8 "8 7 7 7" ^ " 8 8 8 7") "percent 300 800 30000 0 400 400";
  is ("sown 8 2 1 2 100 " ^ years 4 "8 8" ^ " " ^ years 4 "7 7") "percent 200 800 20000 0 200 200";
  is ("sown 9 8 1 1 100 " ^ years 8 "9" ^ " 8") "never 100 100";
  is ("sown 9 8 1 2 100 " ^ years 8 "8 8" ^ " 8 0") "percent 100 800 10000 0 100 200"; is ("sown 10 9 1 1 100 " ^ years 8 "8" ^ " 0 8") "percent 100 800 10000 0 100 100";
  is ("sown 9 8 1 2 100 8 8 8 14 " ^ years 7 "8 8") "percent 100 800 10000 0 100 200";
  is ("sown 7 6 1 1 100 " ^ years 7 "8") "refused"; is ("sown 8 8 1 1 100 " ^ years 8 "8") "refused";
  is ("sown 8 7 1 2 100 " ^ years 7 "8 8" ^ " 8 -1") "refused";
  let field = times 25_000 "8" in
  is ("sown 8 0 1 25000 2000000000 " ^ years 8 field) "percent 50000000000000 400000000000000 10000 0 50000000000000 50000000000000";
  is ("sown 8 0 1 25001 2000000000 " ^ years 8 (field ^ " 8")) "large 0 50002000000000 50002000000000";
  (* a pixel that is not common has no part in the size *)
  is ("sown 9 8 1 1 100 0 " ^ years 7 "8" ^ " 0") "no common land 0 100"; is ("sown 8 0 1 1 100 0 " ^ years 6 "8" ^ " 0") "no common land 0 100";
  is ("sown 8 0 1 1 100 " ^ years 8 "9") "never 100 100"; is ("sown 9 8 1 1 100 " ^ years 8 "9" ^ " 0") "no common land 0 100";
  is ("sown 8 0 1 25002 2000000000 " ^ years 8 (field ^ " 8 0")) "large 0 50002000000000 50004000000000";
  is ("sown 8 0 1 25001 2000000000 " ^ field ^ " 8 " ^ field ^ " 0 " ^ years 6 (field ^ " 7")) "percent 50000000000000 400000000000000 10000 0 50000000000000 50002000000000";
  is ("sown 9 8 1 25001 2000000000 " ^ years 8 (field ^ " 9") ^ " " ^ field ^ " 8") "large 8 50002000000000 50002000000000";
  is ("sown 9 8 1 25001 2000000000 " ^ years 8 (times 25_001 "9") ^ " " ^ field ^ " 8") "large 8 50002000000000 50002000000000";
  let maps n m = times n m in
  is ("sown_of 8 0 1 100 " ^ maps 8 "1 2 8 7") "percent 100 800 10000 0 200 200";
  is ("sown_of 8 0 1 100 " ^ maps 7 "1 2 8 7" ^ " 1 1 8") "refused"; is ("sown_of 8 0 1 100 " ^ maps 7 "1 1 8" ^ " 2 1 8 8") "refused";
  is ("sown_of 8 0 2 100 100 " ^ maps 8 "1 1 8") "refused"

(* The tables of native/source/AREA_SOWN.md. Each pixel is a row with its own area, and 0 stands for no data. *)
let () =
  let table pixels year =
    let values = List.map (fun (_, v) -> Array.of_list (String.split_on_char ' ' v)) pixels in
    say "sown 10 %d %d 1 %s %s" (year - 2017) (List.length pixels) (String.concat " " (List.map (fun (a, _) -> string_of_int a) pixels))
      (String.concat " " (List.init 10 (fun j -> String.concat " " (List.map (fun v -> v.(j)) values)))) in
  let trees = "6 6 6 6 6 6 6 6 6 6" in
  let every pixels = List.iter (fun (year, wanted) -> is (table pixels year) wanted) in
  every [100, "8 8 8 8 8 8 8 8 9 8"; 100, "10 10 9 9 11 11 10 10 10 10"; 50, trees]
    [2017, "percent 200 1400 11428 0 250 250"; 2019, "percent 100 1400 5714 2 250 250"; 2025, "percent 100 1400 5714 2 250 250"];
  every [100, "8 8 8 8 8 8 8 8 9 8"; 100, "10 10 0 9 11 11 10 10 10 10"; 50, trees]
    [2017, "percent 100 800 10000 0 150 250"; 2025, "percent 0 800 0 2 150 250"; 2026, "percent 100 800 10000 0 150 250"];
  every [100, "8 8 8 8 8 8 8 8 8 8"; 100, "10 10 9 9 11 11 10 10 0 10"; 50, trees]
    [2018, "percent 200 1400 11428 0 250 250"; 2025, "percent 100 800 10000 0 150 250"; 2026, "percent 200 1400 11428 0 250 250"];
  every [100, "8 8 8 6 8 8 8 8 8 8"; 80, "8 8 8 0 8 8 8 8 8 8"] [2020, "percent 0 700 0 2 100 180"; 2021, "percent 100 700 11428 0 100 180"];
  every [100, "0 8 8 8 8 8 8 8 8 8"; 80, "8 8 8 8 8 8 0 8 8 8"] [2018, "no common land 0 180"; 2025, "no common land 0 180"];
  every [100, "6 6 6 6 6 6 6 6 8 6"; 80, "8 8 8 8 8 8 8 0 8 8"] [2025, "never 100 180"; 2026, "never 100 180"];
  (* no land at all; and a pixel outside is in neither area *)
  is "sown 8 0 0 0" "no common land 0 0"; is ("sown 8 0 1 3 100 " ^ times 8 "8 0 -1") "percent 100 800 10000 0 100 200"

(* Each season of 16 maps, so to 2032. Four pixels have the classes 8, 9, 10 and 8, but for one map. *)
let () =
  let seasons year other changed rest =
    List.iter (fun s -> is (say "sown 16 %d 1 4 100 %s" s (String.concat " " (List.init 16 (fun j -> if 2017 + j = year then other else "8 9 10 8"))))
      (if 2017 + s = year then changed else rest)) (List.init 16 Fun.id) in
  let full = "percent 300 2400 10000 0 400 400" and less = "percent 200 1600 10000 0 300 400" in
  seasons 0 "" full full; seasons 2019 "0 9 10 8" less less; seasons 2025 "14 9 10 8" less full; seasons 2032 "8 9 10 0" less full;
  seasons 2028 "9 9 9 9" "percent 0 2400 0 2 400 400" full;
  (* 40 maps, so to 2056. In the last year a third of the usual land is sown. *)
  let forty s = is (say "sown 40 %d 1 4 100 %s" s (String.concat " " (List.init 40 (fun j -> if j = 39 then "9 9 10 9" else "8 9 10 8")))) in
  List.iter (fun s -> forty s full) (List.init 39 Fun.id); forty 39 "percent 100 2400 3333 2 400 400"

(* 7. Every class of Dynamic World on every soil. *)
let () =
  List.iter (fun (label, l) ->
    List.iteri (fun g n -> is (say "label 1 %d %d" label (g + 1)) (string_of_int n); is (say "label 0 %d %d" label (g + 11)) (string_of_int n)) l;
    is (say "label 0 %d 0" label) (string_of_int (List.nth l 3)))
    [1, [30; 55; 70; 77]; 2, [39; 61; 74; 80]; 4, [64; 75; 82; 85]; 5, [39; 61; 74; 80]; 6, [82; 88; 91; 93]; 7, [49; 69; 79; 84]];
  List.iter (fun label -> List.iter (fun soil -> is (say "label 1 %d %d" label soil) "100"; is (say "label 0 %d %d" label soil) "holds all") [0; 1; 4; 14]) [0; 3];
  is "label 1 8 1" "no cover"; is "label 1 -1 1" "no cover"; is "label 1 1 5" "no group"; is "label 1 0 5" "no group";
  is "land 1 8 0 2" "75"; is "land 1 8 1 2" "61"; is "land 1 13 0 1" "30"; is "land 0 2 0 1" "holds all"; is "land 1 2 0 1" "100"; is "land 1 0 0 1" "no cover";
  is "land 1 8 3 1" "no season"; is "land 1 1 -1 1" "no season"; is "land 0 14 2 1" "no cover"; is "land 1 10 1 12" "75"; is "land 1 10 2 12" "61"; is "land 1 11 2 3" "82";
  is "units 0 0 6 2 0 8 6 1 7  6 1 1 1 5 0 14" "0 -1 64 -1 93 84"; is "units 1 1 3 4 8 9  3 2 2 13" "100 61 82";
  is "units 1 3 1 6  1 1" "refused"; is "units 1 0 2 6 6  1 1" "refused"; is "units 1 0 0 0" ""

(* 193. A pixel is written as a column of eight numbers. *)
let () =
  let map gap pixels = "density " ^ say "%d %d " gap (List.length pixels) ^ String.concat " " (List.init 8 (fun k -> String.concat " " (List.map (fun p -> string_of_int (List.nth p k)) pixels))) in
  let first = [1; 1; 1; 0; 0; 30; 0; 0] and stays = [1; 1; 1; 1; 1; 30; 30; 30] and later = [1; 1; 1; 1; 0; 30; 30; 0] and outside = [0; 1; 1; 1; 1; 30; 30; 30] in
  is (map 0 [first; stays; later; outside]) "42 208333333 208333333 208333333 -1 0 208333333 208333333 -1 416666666 416666666 416666666 -1 0 416666666 0 -1";
  (* the last pixel has no forest at the start; the one before it no known state in the second year *)
  is (map 0 [first; [1; 1; 1; -1; 1; 30; 0; 30]; [1; 1; 0; 0; 0; 0; 0; 0]]) "42 625000000 -1 0 0 -1 0 312500000 312500000 0 0 312500000 0";
  (* a region without pixels takes the rate of its class: the last pixel is in division 2 *)
  is (map 0 [first; stays; [1; 2; -1; 1; 1; 0; 30; 30]]) "42 312500000 312500000 -1 0 312500000 312500000 312500000 312500000 -1 0 312500000 312500000";
  (* a class without pixels: 100 m is beyond the threshold of 42 *)
  let far = [1; 1; -1; 1; 1; 0; 100; 100] in
  is (map 0 [first; stays; far]) "42 312500000 312500000 -1 0 312500000 -2 312500000 312500000 -1 0 312500000 -2";
  is (map 1 [first; stays; far]) "42 312500000 312500000 -1 0 312500000 312500000 312500000 312500000 -1 0 312500000 312500000";
  is (map 0 [stays; stays]) "no classes"; is (map 0 [[1; 1; 1; 0; 0; 24; 0; 0]]) "refused"; is (map 3 [first]) "refused";
  is (map 2 [first; stays; far]) "42 312500000 312500000 -1 0 312500000 312500000 312500000 312500000 -1 0 312500000 312500000";
  is (map 2 [first]) "42 625000000 0 625000000 0";
  let one = " 0 1  1 1 1 0 0 30 0 0" in
  is ("density_of 2000 2050 2100 100" ^ one) "42 625000000 0 625000000 0"; is ("density_of 2000 2050 2101 1" ^ one) "refused";
  is ("density_of 2005 2005 2015 1" ^ one) "refused"; is ("density_of 2005 2015 2010 1" ^ one) "refused";
  is ("density_of 2005 2010 2015 0" ^ one) "refused"; is ("density_of 2005 2010 2015 101" ^ one) "refused";
  is "density 0 0" "refused"

(* 203. Pixels of 30 m, in millimetres. *)
let () =
  is "target 1 4 0 0 0 30000  0 9 9 9" "0 30000 60000 90000";
  is "target 2 2 0 0 0 30000  0 9 9 9" "0 30000 30000 42426";
  is "target 1 5 1 0 0 30000  1 9 9 9 1" "0 30000 60000 30000 0";
  is "target 3 5 5 0 0 1  5 9 9 9 9  9 9 9 9 9  9 9 9 9 9" "0 1 2 3 4 1 1 2 3 4 2 2 2 3 4";
  is "target 1 2 5 0 0 30000  9 9" "-1 -1"; is "target 1 2 0 1 0 30000  0 9" "-1 -1"; is "target 1 3 1 1 0 30000  0 9 1" "60000 30000 0";
  is "target 1 1 0 0 0 0  0" "refused"; is "target 1 1 0 0 0 1000001  0" "refused"; is "target 1 2 0 0 0 1000000  0 9" "0 1000000"

(* 222. Pixels of 10 m have 1,000,000 square centimetres. *)
let () =
  is "roads 1 4 1000000  1 0 2 -1" "0 10000 20000 30000";
  is "roads 2 2 1000000 4000000  1 0 0 0" "0 10000 20000 28284";
  is "roads 2 1 1000000 4000000  0 1" "10000 0"; is "roads 1 2 2  1 0" "0 14"; is "roads 1 2 1000000  0 0" "-1 -1"; is "roads 1 2 0  1 0" "refused";
  is "drainage 1 5 1000000  2 3 0 7 8" "10000 0 10000 0 10000"; is "drainage 1 3 1000000  1 2 8" "-1 -1 -1";
  is "years 0 3 1 1000000  1 3 6 6 1  1 1 1  1 2 1 1" "refused"; is "years 0 3 1 1000000  1 1 1  1 1 6  2 1 1 1" "refused";
  is "years 0 2 1 1000000  1 1 1  1 1 1" "refused"; is "years 0 3 1 1000000  1 2 6 1  1 2 6 1  1 2 1 6" "10000 0"; is "years 0 3 2 1 1  1 1 1  1 1 1  1 1 1" "refused";
  let years = "1 1 1 1 6  1 6 0 6 1  6 1 0 8 6" in
  is ("settlements 0 1 5 1000000 " ^ years) "0 0 0 0 10000"; is ("settlements 1 1 5 1000000 " ^ years) "0 0 0 10000 20000"; is ("settlements 2 1 5 1000000 " ^ years) "0 0 0 10000 20000";
  is "settlements 1 1 2 1000000  6 6  8 6  1 6" "0 10000"; is "settlements 0 1 1 1000000  14  0  -1" "-1"

(* 121. The small ring has the four neighbours at distance 1, the large one those farther than 1 and up to 2. *)
let () =
  let index ?(clip = 1) c zone heights = say "index %d 0 1 1 2 1 %d 30000 30000 %s %s" clip c zone heights in
  is (index 2 "1 1" "0 100") (say "-99500 100500 %s %s" none none);
  is (index 5 "1 1 1 1 1" "0 0 100 0 0") "500 -90788 183074 -90788 500 -106405 27226 160856 27226 -106405";
  (* Small: 0, -50, 100, -50, 0 cm, mean 0, deviation root 3000. Large: -100, 0, 100, 0, -100, mean -20, deviation root 5600. *)
  is (index 3 "1 1 1" "7 7 7") (times 6 none);
  is (index 1 "1" "7") (times 2 none);
  is (index 3 "1 1 1" (say "0 100 %s" none)) (say "-99500 100500 %s %s" none (times 3 none));
  is (index 3 "1 1 0" "0 100 900") (say "-99500 100500 %s %s" none (times 3 none));
  is (index ~clip:0 3 "1 1 0" "0 100 900") (say "100500 -99500 %s %s" none (times 3 none));
  is "index 1 0 1 1 2 1 1 0 30000 1 5" "refused"; is "index 1 0 1 1 2 1 1 30000 0 1 5" "refused";
  is "index_of 1 0 1 1 2  1 30000 1 30000  1 2 1 1  1 2 0 100" (say "-99500 100500 %s %s" none none);
  is "index_of 1 0 1 1 2  1 30000 1 30000  1 1 1  1 2 0 100" "refused"; is "index_of 1 0 1 1 2  1 30000 1 30000  2 2 1 1 1 1  1 2 0 100" "refused";
  is "index_of 1 0 1 1 2  0 1 30000  1 2 1 1  1 2 0 100" "refused"; is "index_of 1 0 1 1 2  1 30000 2 1 1  1 2 1 1  1 2 0 100" "refused"

(* {1 The runner}  It is not proved. So here each argument of each program has a job in which another reading of it, a
   value for no data, a limit moved by one or another order would change the answer. *)

let bad job = incr count;
  match Job.answer job with
  | a -> incr wrong; Printf.printf "WRONG  %s\n  wanted a bad line\n  found  %s\n" job a
  | exception Job.Bad _ -> ()

(* Lines that are no job. *)
let () =
  List.iter bad [""; "tree 0 0"; "trees"; "trees 1 1 100"; "trees 1 1 100 6 6"; "trees 1 1 100 x"; "trees 1 1 100 6.0"; "trees -1 1"; "trees 1 -1 100";
    "sown -8 0 0 0"; "label 2 1 1"; "label -1 1 1"; "land 2 1 0 1"; "units 2 0 0 0"; "target 1 1 0 2 0 1000 0"; "settlements 3 1 1 100 1 1 1"; "settlements -1 1 1 100 1 1 1";
    "years 3 3 1 100 1 1 1 1 1 1 1 1 1"; "index 2 0 1 1 2 0 0"; "index 1 1 1 1 2 0 0"; "index 1 0 1 -1 2 0 0"; "index 1 0 1 1 101 0 0";
    "index 1 0 1 1 2 1 1 1 1 1 20000000001"; "index 1 0 1 1 2 1 1 1 1 20000000001 1"; "density 0 1 1 1 1 0 0 30 0"]

(* 106 and 116. *)
let () =
  List.iter (fun (job, a, b) ->
    is (say "%s 1 40000 100 %s" job (times 40_000 a)) "4000000 400 0"; is (say "%s 1 40001 100 %s" job (times 40_001 a)) "refused";
    is (say "%s 40000 1 %s %s" job (times 40_000 "100") (times 40_000 b)) "4000000 400 0"; is (say "%s 40001 1 %s %s" job (times 40_001 "100") (times 40_001 b)) "refused";
    is (say "%s 2 3 100 10000  %s 1 1  %s 255 -1" job a b) "10100 1 10000"; is (say "%s 1 1 100 -9999" job) "refused"; is (say "%s 1 1 -100 %s" job a) "refused";
    is (say "%s 1 14 1  0 1 2 3 4 5 6 7 8 9 10 11 12 13" job) "2 0 1")
    ["trees", "6", "13"; "single", "8", "9"];
  is "uneven 1 5000 1  3 13 6 9" "10000 1 0 | 5000 1 0 | 1000 0 1000"; is "uneven 0 0" "0 0 0 | 0 0 0 | "

(* 58. In the first eight years the land sown grows by one pixel a year, so each has another area. *)
let () =
  let grow = String.concat " " (List.init 8 (fun j -> times (j + 1) "10" ^ " " ^ times (9 - j) "12")) in
  is ("sown 8 0 1 10 100 " ^ grow) "percent 100 3600 2222 2 1000 1000"; is ("sown 8 2 1 10 100 " ^ grow) "percent 300 3600 6666 2 1000 1000";
  is ("sown 8 7 1 10 100 " ^ grow) "percent 800 3600 17777 0 1000 1000";
  is ("sown 10 8 1 10 100 " ^ grow ^ " " ^ times 9 "11" ^ " 1 " ^ times 10 "1") "percent 900 3600 20000 0 1000 1000"; is ("sown 10 9 1 10 100 " ^ grow ^ " " ^ times 9 "11" ^ " 1 " ^ times 10 "1") "percent 0 3600 0 2 1000 1000";
  is ("sown_of 8 2 1 100 " ^ String.concat " " (List.init 8 (fun j -> "1 10 " ^ times (j + 1) "10" ^ " " ^ times (9 - j) "12"))) "percent 300 3600 6666 2 1000 1000";
  is ("sown 8 0 2 1 100 300 " ^ times 8 "8 9") "percent 100 800 10000 0 400 400"; is ("sown 8 0 2 1 100 300 " ^ times 8 "9 8") "percent 300 2400 10000 0 400 400";
  is ("sown 8 -1 1 1 100 " ^ times 8 "8") "refused"; is ("sown 8 0 1 1 0 " ^ times 8 "8") "refused"; is ("sown 8 0 1 1 2000000001 " ^ times 8 "8") "refused";
  is ("sown 8 0 1 1 100 " ^ times 7 "8" ^ " 255") "no common land 0 100"; is ("sown 8 0 1 1 100 " ^ times 7 "8" ^ " -2") "refused";
  is ("sown 8 0 1 40001 1 " ^ times (8 * 40_001) "8") "refused"; is ("sown_of 8 0 2 100 100 " ^ times 8 "1 1 8") "refused"

(* 7. *)
let () =
  List.iter (fun soil -> is (say "label 1 1 %d" soil) "no group"; is (say "land 1 6 0 %d" soil) "no group") [-9999; -1; 5; 10; 15; 255];
  List.iter (fun c -> is (say "label 1 %d 1" c) "no cover") [-9999; -1; 8; 9; 255];
  List.iter (fun c -> List.iter (fun s -> is (say "land 1 %d %d 1" c s) "no cover") [0; 1; 2]) [-9999; -1; 0; 14; 255];
  List.iter (fun s -> is (say "land 1 6 %d 1" s) "no season"; is (say "units 1 %d 1 6 1 1" s) "refused") [-9999; -1; 3; 255];
  (* every class on soil A, in kharif, rabi and summer *)
  List.iter (fun (c, answers) -> List.iteri (fun s a -> is (say "land 1 %d %d 1" c s) a) answers)
    [1, ["82"; "82"; "82"]; 2, ["100"; "100"; "100"]; 3, ["100"; "100"; "100"]; 4, ["100"; "100"; "100"]; 5, ["39"; "39"; "39"]; 6, ["30"; "30"; "30"]; 7, ["49"; "49"; "49"];
     8, ["64"; "39"; "39"]; 9, ["39"; "64"; "39"]; 10, ["64"; "64"; "39"]; 11, ["64"; "64"; "64"]; 12, ["39"; "39"; "39"]; 13, ["30"; "30"; "30"]];
  is "units 1 0 6 8 9 3 6 6 255  6 2 2 1 255 -1 1" "75 61 100 -1 -1 -1"; is "units 0 1 4 8 9 3 11  4 2 2 1 0" "61 75 0 85"; is "units 1 2 2 10 11  2 1 1" "39 64"

(* 193. One pixel, lost by the second year, and one entry of it or of the input wrong. *)
let () =
  let one ?(gap = 0) ?(ahead = 1) ?(inside = 1) ?(division = 1) ?(s = "1 0 0") ?(d = "30 0 0") () = say "density_of 2005 2010 2015 %d %d 1 %d %d %s %s" ahead gap inside division s d in
  let fine = "42 625000000 0 625000000 0" in
  is (one ()) fine; is (one ~gap:1 ()) fine; is (one ~gap:(-1) ()) "refused"; is (one ~gap:3 ()) "refused"; is (one ~ahead:100 ()) fine; is (one ~ahead:0 ()) "refused";
  List.iter (fun v -> is (one ~inside:v ()) "refused") [2; -1; 255]; is (one ~inside:0 ~division:(-7) ~s:"9 9 9" ~d:"9 9 9" ()) "no classes";
  is (one ~division:0 ()) fine; is (one ~division:999 ()) fine; is (one ~division:1000 ()) "refused"; is (one ~division:(-1) ()) "refused";
  is (one ~d:"25 0 0" ()) "37 625000000 0 625000000 0"; is (one ~d:"100000 0 0" ()) "100012 625000000 0 625000000 0"; is (one ~d:"24 0 0" ()) "refused"; is (one ~d:"100001 0 0" ()) "refused";
  is (one ~d:"30 1 0" ()) "refused"; is (one ~d:"30 0 1" ()) "refused"; is (one ~s:"1 1 0" ~d:"30 24 0" ()) "refused"; is (one ~s:"1 0 1" ~d:"30 0 24" ()) "refused";
  List.iter (fun s -> is (one ~s ()) "refused") ["2 0 0"; "1 2 0"; "1 0 2"; "-2 0 0"; "1 0 255"];
  (* the second year only: test and application are not the same *)
  is (one ~s:"1 1 0" ~d:"30 30 0" ()) "42 0 0 625000000 0"; is (one ~s:"1 -1 0" ~d:"30 -9999 0" ()) "42 -1 -1 625000000 0"; is (one ~s:"1 0 1" ~d:"30 0 30" ()) "no classes"; is (one ~s:"0 1 0" ~d:"0 30 0" ()) "no classes";
  is "density_of 1 2 101 1 0 1 1 1 1 0 0 30 0 0" fine; is "density_of 1 2 102 1 0 1 1 1 1 0 0 30 0 0" "refused"; is "density_of 2010 2005 2015 1 0 1 1 1 1 0 0 30 0 0" "refused";
  (* two divisions with other rates, the first pixel in division 7 *)
  is "density 0 3  1 1 1  7 8 8  1 1 1  0 0 1  0 0 1  30 30 30  0 0 30  0 0 30" "42 625000000 312500000 312500000 0 0 312500000 625000000 312500000 312500000 0 0 312500000"

(* 203. *)
let () =
  is "target 1 2 -9999 1 -9999 1000  -9999 5" "-1 -1"; is "target 1 2 -9999 0 -9999 1000  -9999 5" "0 1000"; is "target 1 2 5 1 -9999 1000  -9999 5" "1000 0"; is "target 1 2 255 0 0 1000  0 255" "1000 0";
  is "target 2 3 7 0 0 1000  7 0 0  0 0 0" "0 1000 2000 1000 1414 2236"; is "target 3 2 7 0 0 1000  7 0  0 0  0 0" "0 1000 1000 1414 2000 2236";
  is "target 1 2 7 0 0 1  7 0" "0 1"; is "target 1 2 7 0 0 -1  7 0" "refused"; is "target 1 1 1000000 1 7 1000  1000000" "0";
  is ("target 1 1000001 7 0 0 1000 " ^ times 1_000_001 "0") "refused"; is ("target 1000001 1 7 0 0 1000 " ^ times 1_000_001 "0") "refused";
  is ("target 1 1000000 7 0 0 1000 " ^ times 1_000_000 "0") (times 1_000_000 "-1"); is "target 0 0 7 0 0 0" "refused"; is "target 0 0 7 0 0 1000" ""

(* 222. *)
let () =
  is "roads 1 3 1000000  255 1 -9999" "10000 0 10000"; is "roads 2 3 1000000 4000000  1 0 0  0 0 0" "0 10000 20000 20000 28284 44721";
  is "roads 1 2 2000000000  1 0" "0 447213"; is "roads 1 2 2000000001  1 0" "refused"; is "roads 1 2 1  1 0" "0 10"; is "roads 1 2 -1  1 0" "refused"; is "roads 2 1 1000000 0  1 0" "refused";
  is "drainage 2 2 1000000 4000000  4 1  2 255" "0 10000 20000 28284"; is "drainage 1 4 1000000  5 6 1 1" "0 0 10000 20000"; is "drainage 1 2 1000000  -3 1" "-1 -1"; is "drainage 1 2 0  3 1" "refused";
  is ("roads 1 1000001 100 " ^ times 1_000_001 "0") "refused";
  (* the second pixel is built-up in the last year alone, and the first in the first *)
  let last = "1 6  6 8  8 1" in
  is ("settlements 0 1 2 1000000 " ^ last) "0 0"; is ("settlements 1 1 2 1000000 " ^ last) "10000 0"; is ("settlements 2 1 2 1000000 " ^ last) "-1 -1";
  is "years 1 3 1 1000000  1 2 1 6  1 2 6 8  1 2 8 1" "10000 0"; is "years 0 3 1 1000000  1 2 1 6  1 2 6 8  1 2 8 1" "0 0"; is "years 2 3 1 1000000  1 2 1 6  1 2 6 8  1 2 8 1" "-1 -1";
  is "years 1 3 1 1000000  1 2 1 6  1 2 1 8  1 2 6 1" "0 0"; is "years 0 4 1 1000000  1 1 1  1 1 1  1 1 1  1 1 1" "refused"; is "years 0 0 0" "refused";
  (* a year without a class from 1 to 13 has no vote *)
  is "settlements 2 1 4 1000000  1 1 1 6  0 14 -1 255  0 255 -9999 6" "0 0 0 10000";
  is "settlements 0 2 2 1000000 4000000  1 6 6 6  1 6 6 6  1 6 6 6" "0 10000 20000 28284"

(* 121. *)
let () =
  let two h = "index 1 0 1 1 2 1 2 30000 30000 1 1 " ^ h in
  let pair = say "-99500 100500 %s %s" none none and nothing = times 4 none in
  is (two "-9999 -9899") pair; is (two "0 1") pair; is (two "0 -1") (say "100500 -99500 %s %s" none none); is (two "-100000 1000000") pair; is (two "-100001 1000000") nothing; is (two "-100000 1000001") nothing;
  is (two "0 -20000000000") nothing;
  List.iter (fun z -> is (say "index 1 0 1 1 2 1 3 30000 30000 1 1 %d 0 100 900" z) (say "-99500 100500 %s %s" none (times 3 none))) [0; 2; -1; 255];
  (* a column of heights, and three rows of two *)
  is "index 1 0 1 1 2 2 1 30000 30000 30000 30000 1 1 0 100" pair;
  is "index 1 0 1 1 2 3 2 1 1 1 1 1 1  1 1 0 0 0 0  0 100 900 900 900 900" (say "-99500 100500 %s %s" (times 4 none) (times 6 none));
  is "index 1 0 1 1 2 2 1 30000 0 30000 30000 1 1 0 100" "refused"; is "index 1 0 1 1 2 2 1 30000 30000 30000 -1 1 1 0 100" "refused"; is "index 1 0 1 1 2 1 2 1 1 1 1 0 100" pair;
  (* the large ring alone, the small ring alone, and both exchanged: heights 0 0 100 0 0 as above *)
  let five rings = say "index 1 %s 1 5 30000 30000 1 1 1 1 1 0 0 100 0 0" rings in
  let near = "500 -90788 183074 -90788 500" and far = "-106405 27226 160856 27226 -106405" in
  is (five "1 2 0 1") (far ^ " " ^ near); is (five "0 1 0 1") (near ^ " " ^ near); is (five "0 1 5 6") (near ^ " " ^ times 5 none); is (five "99 100 1 2") (times 5 none ^ " " ^ far);
  is "index_of 1 0 1 1 2  1 30000 1 30000  1 3 1 1 0  1 3 0 100 900" (say "-99500 100500 %s %s" none (times 3 none)); is "index_of 0 0 1 1 2  1 30000 1 30000  1 3 1 1 0  1 3 0 100 900" (say "100500 -99500 %s %s" none (times 3 none))

let () = if !wrong > 0 then exit 1 else Printf.printf "%d examples\n" !count
