(* The worked examples of rule.md, with answers found by hand. Ends with an error when one is wrong. *)
let count = ref 0 and wrong = ref 0
let is job wanted =
  incr count;
  let a = Job.answer job in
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
  is ("sown 9 8 1 4 100 " ^ years 8 "8 10 11 8" ^ " 8 8 8 9") "percent 300 3200 7500 2";
  is ("sown 9 8 1 20 100 " ^ years 8 (twenty 20) ^ " " ^ twenty 17) "percent 1700 16000 8500 0";
  is ("sown 9 8 1 20 100 " ^ years 8 (twenty 20) ^ " " ^ twenty 16) "percent 1600 16000 8000 1";
  is ("sown 9 8 1 3 100 " ^ years 8 "8 8 8" ^ " 8 7 7") "percent 100 2400 3333 2";
  is ("sown 9 8 1 4 100 " ^ years 8 "8 7 7 7" ^ " 8 8 8 7") "percent 300 800 30000 0";
  is ("sown 8 2 1 2 100 " ^ years 4 "8 8" ^ " " ^ years 4 "7 7") "percent 200 800 20000 0";
  is ("sown 9 8 1 1 100 " ^ years 8 "9" ^ " 8") "never";
  is ("sown 9 8 1 2 100 " ^ years 8 "8 8" ^ " 8 0") "gap 8"; is ("sown 10 9 1 1 100 " ^ years 8 "8" ^ " 0 8") "percent 100 800 10000 0";
  is ("sown 9 8 1 2 100 8 8 8 14 " ^ years 7 "8 8") "gap 1";
  is ("sown 7 6 1 1 100 " ^ years 7 "8") "refused"; is ("sown 8 8 1 1 100 " ^ years 8 "8") "refused";
  is ("sown 8 7 1 2 100 " ^ years 7 "8 8" ^ " 8 -1") "refused";
  let field = times 25_000 "8" in
  is ("sown 8 0 1 25000 2000000000 " ^ years 8 field) "percent 50000000000000 400000000000000 10000 0";
  is ("sown 8 0 1 25001 2000000000 " ^ years 8 (field ^ " 8")) "large 0";
  (* the first year that is not fine, and in it a gap before the size *)
  is ("sown 9 8 1 1 100 0 " ^ years 7 "8" ^ " 0") "gap 0"; is ("sown 8 0 1 1 100 0 " ^ years 6 "8" ^ " 0") "gap 0";
  is ("sown 8 0 1 1 100 " ^ years 8 "9") "never"; is ("sown 9 8 1 1 100 " ^ years 8 "9" ^ " 0") "gap 8";
  is ("sown 8 0 1 25002 2000000000 " ^ years 8 (field ^ " 8 0")) "gap 0";
  is ("sown 8 0 1 25001 2000000000 " ^ field ^ " 8 " ^ field ^ " 0 " ^ years 6 (field ^ " 7")) "large 0";
  is ("sown 9 8 1 25001 2000000000 " ^ years 8 (field ^ " 9") ^ " " ^ field ^ " 8") "large 8";
  is ("sown 9 8 1 25001 2000000000 " ^ years 8 (times 25_001 "9") ^ " " ^ field ^ " 8") "large 8";
  let maps n m = times n m in
  is ("sown_of 8 0 1 100 " ^ maps 8 "1 2 8 7") "percent 100 800 10000 0";
  is ("sown_of 8 0 1 100 " ^ maps 7 "1 2 8 7" ^ " 1 1 8") "refused"; is ("sown_of 8 0 1 100 " ^ maps 7 "1 1 8" ^ " 2 1 8 8") "refused";
  is ("sown_of 8 0 2 100 100 " ^ maps 8 "1 1 8") "refused"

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

let () = if !wrong > 0 then exit 1 else Printf.printf "%d examples\n" !count
