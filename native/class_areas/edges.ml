(* The worked examples of section 5, and the limits from both sides, given to the program as texts that are written
   by hand and compared with all characters of the answer. A run, not a proof. *)
let codes s = List.init (String.length s) (fun i -> Char.code s.[i])
let m = -1_000_000
let u = 1_000_000 (* the area of a pixel *)
let bad = ref 0 and done_ = ref 0

let all_of output =
  let b = Buffer.create 1_000 in
  let rec add output = match Program.next output with End -> () | Piece (t, later) -> List.iter (fun c -> Buffer.add_char b (Char.chr c)) t; add later in
  add output; Buffer.contents b

let run header pixels =
  all_of (match (Program.header (codes header)).job with Unread -> Refused | Read j -> Program.answer_of (Program.run_text j (codes pixels)).found.sheet)

let say name header pixels wanted =
  incr done_;
  let got = run header pixels in
  if got <> wanted then begin incr bad; Printf.printf "WRONG %s\n  %s\n" name (String.sub got 0 (min 300 (String.length got))) end

let line l = String.concat " " (List.map string_of_int l) ^ "\n"
(* Watershed 1 alone: its area, and the four numbers of each figure. *)
let one name header pixels whole figures = say name header pixels (line (1 :: whole :: List.concat figures))
let refused name header pixels = say name header pixels "refused\n"
let taken name header pixels = incr done_; if run header pixels = "refused\n" then begin incr bad; Printf.printf "REFUSED %s\n" name end

let alone ?(o = 0) a = [a; o; m; m]
let part ?(o = 0) a under share = [a; o; under; share]
let times n s = String.concat " " (List.init n (fun _ -> s))

let () =
  one "1 one class" "0 1 -1000000  1  1 1 1 1 0 1 8 8  1 1 0   1 1 4 1  1000000" "1 1 1 1  8 8 6 -1000000" (4 * u) [part (2 * u) ~o:u (4 * u) 500_000];
  one "2 fill" "0 1 0  1  1 1 1 1 0 1 8 8  1 1 0   1 1 4 1  1000000" "1 1 1 1  8 8 6 -1000000" (4 * u) [part (2 * u) (4 * u) 500_000];
  say "3 rows" "0 1 -1000000  1  1 1 1 1 0 1 8 11  1 1 0   3 2 3 1  1000000 999993" "1 1 0  1 2 2   8 6 8  8 8 6"
    "1 2999993 1999993 0 2999993 666666\n2 1999986 999993 0 1999986 500000\n3 -1000000 -1000000 -1000000 -1000000 -1000000\n";
  one "4 ever" "117 2019  1 1 4 3  1000000" "1 1 1 1   8 6 6 6   6 10 6 -1000000   -1000000 6 6 6" (4 * u) [alone (2 * u) ~o:u];
  let none = alone 0 in
  one "5 intensity" "118 2019  3 2017 2018 2019  1 1 4 3  1000000" "1 1 1 1   8 9 10 6   11 11 11 6   6 6 6 6" (4 * u)
    [alone (3 * u); alone u; alone u; alone u; none; alone (2 * u); none; none; none; alone (3 * u); none; none; none; none; none; none;
     part (4 * u) (3 * u) 1_333_333; part (9 * u) (3 * u) 3_000_000; part 0 (3 * u) 0];
  one "6 never" "118 2018  2 2017 2018  1 1 2 2  1000000" "1 1   6 6   7 1" (2 * u) (List.init 11 (fun _ -> none) @ [part 0 0 m; part 0 0 m]);
  let gap = alone 0 ~o:u in
  one "7 gap" "118 2018  2 2017 2018  1 1 2 2  1000000" "1 1   11 11   11 -1000000" (2 * u)
    [alone (2 * u); none; none; none; alone (2 * u); none; gap; gap; gap; alone u ~o:u; gap; part (6 * u) (2 * u) 3_000_000; part (3 * u) ~o:u (2 * u) 1_500_000];
  one "8 gain" "201  1 1 6 3  1000000" "1 1 1 1 1 1   0 0 0 0 1 -1000000   1 1 1 0 1 1   1 0 -1000000 1 0 0" (6 * u) [alone (2 * u) ~o:(2 * u); part u ~o:(2 * u) (2 * u) 500_000];
  one "9 fringe" "208  1 1 5 4  1000000" "1 1 1 1 1   6 7 6 3 6   -1 -1 0 -1 -1   1 1 1 1 -1000000   1 -1000000 -1000000 1 1" (5 * u)
    [part (3 * u) (5 * u) 600_000; alone (3 * u); alone (3 * u); part u (3 * u) 333_333; part (2 * u) (3 * u) 666_667];
  one "10 no fringe" "208  1 1 1 4  1000000" "1  6  -1  1  -1000000" u [part 0 u 0; alone u; alone u; part 0 0 m; part 0 0 m];
  let third = part u (3 * u) 333_333 and no = part 0 (3 * u) 0 in
  one "11 shrubs" "211  1 1 6 4  1000000" "1 1 1 1 1 1   1 1 1 1 2 0   0 0 0 1 0 0   6 6 6 6 12 12   8 6 13 6 7 12" (6 * u)
    [alone (2 * u); alone u; alone (5 * u); alone (4 * u); part (3 * u) (4 * u) 750_000; no; no; no; no; no; third; no; third; third];
  one "12 change" "214 3  1 1 7 1  1000000" "1 1 1 1 1 1 1   -2 -1 0 3 4 5 -1000000" (7 * u) [alone u; alone u; alone u; none; none; alone (2 * u); alone u];
  one "12 density" "214 1  1 1 4 1  1000000" "1 1 1 1   0 1 1 2" (4 * u) [alone u; alone (2 * u); alone u];
  one "12 height" "214 2  1 1 4 1  1000000" "1 1 1 1   3 1 1 2" (4 * u) [none; alone (2 * u); alone u; alone u];
  one "13 soil" "241  1 1 7 1  1000000" "1 1 1 1 1 1 1   8 11 6 12 13 5 -1000000" (7 * u) [alone (2 * u) ~o:u; alone (3 * u) ~o:u];
  one "14 streams" "31  1 1 6 1  1000000" "1 1 1 1 1 1   1 1 3 -1000000 -1000000 -1000000" (6 * u)
    (List.init 11 (fun k -> if k = 0 then part (2 * u) (6 * u) 333_333 else if k = 2 then part u (6 * u) 166_667 else part 0 (6 * u) 0));
  one "15 one of three" "0 1 -1000000  1  1 1 1 1 0 1 8 8  1 1 0   1 1 3 1  1000000" "1 1 1  8 6 6" (3 * u) [part u (3 * u) 333_333];
  one "15 two of three" "0 1 -1000000  1  1 1 1 1 0 1 8 8  1 1 0   1 1 3 1  1000000" "1 1 1  8 8 6" (3 * u) [part (2 * u) (3 * u) 666_667];
  say "15 half" "0 1 -1000000  1  1 1 1 1 0 1 8 8  1 1 0   1 2 1 1  1 1999999" "1 1 8 6" "1 2000000 1 0 2000000 1\n";
  one "16 no test" "0 1 -1000000  2  1 1 1 0 0  1 1 2 0 0   1 1 2 1  1000000" "1 1  8 -1000000" (2 * u) [alone (2 * u); none];
  one "17 outside below" "0 2 -1000000 0  1  1 1 1 1 0 1 8 11  1 1 1 1 1 1 1   1 1 3 2  1000000" "1 1 1   8 8 6   1 -1000000 1" (3 * u) [part (2 * u) (2 * u) 500_000];
  one "18 two terms" "0 1 -1000000  1  2  1 1 1 0 1 8 11  2 1 1 0 1 8 8  1 1 0   1 1 2 1  1000000" "1 1  8 6" (2 * u) [part (3 * u) (2 * u) 1_500_000];
  one "any and all" "0 2 -1000000 -1000000  2  1 1 1 2 0 1 8 8 1 1 8 8 0  1 1 2 2 0 1 8 8 1 1 8 8 0   1 1 3 2  1000000" "1 1 1   8 8 6   8 6 6" (3 * u) [alone u; alone (2 * u)];
  one "337" "337  2 8 11 5 5   1 1 4 1  1000000" "1 1 1 1   9 5 7 -1000000" (4 * u) [part (2 * u) ~o:u (4 * u) 500_000];
  one "338" "338 2  1 8 11   1 1 3 2  1000000" "1 1 1   9 7 -1000000   7 7 7" (3 * u) [alone u ~o:u];
  (* 19: what is refused, and the same just inside the limit *)
  let class8 = "0 1 -1000000  1  1 1 1 1 0 1 8 8  1 1 0   1 1 1 1  1000000" in
  refused "id" class8 "2 8"; refused "id below 0" class8 "-1 8"; refused "class" class8 "1 40000";
  refused "class + 1" class8 "1 32768"; taken "class" class8 "1 32767"; refused "class - 1" class8 "1 -32769"; taken "class -" class8 "1 -32768";
  refused "one number less" class8 "1"; refused "one number more" class8 "1 8 8"; refused "no numbers" class8 "";
  let pixel area = "0 1 -1000000  1  1 1 1 1 0 1 8 8  1 1 0   1 1 1 1  " ^ area in
  refused "pixel of 0" (pixel "0") "1 8"; taken "largest pixel" (pixel "100000000000") "1 8"; refused "larger pixel" (pixel "100000000001") "1 8";
  refused "two areas" (pixel "1 1") "1 8"; refused "no area" (pixel "") "1 8";
  (* words *)
  List.iter (fun w -> refused ("pixel " ^ w) class8 ("1 " ^ w); refused ("a word more " ^ w) class8 ("1 8 " ^ w); refused ("header " ^ w) (class8 ^ " " ^ w) "1 8"; refused ("area " ^ w) (pixel w) "1 8")
    ["8.5"; "8."; "8,"; "+8"; "x"; "-"; "--8"; "8-"; "0x8"; "1e0"; "8_"; "8;"; "\"8\""; "\0118"; "\0128"; "\0008"; "\194\1608"];
  taken "blanks of all kinds" class8 "\t1\r\n\n  08 \n"; taken "minus zero and zeros" class8 "001 -0008";
  let table rest = "0 1 -1000000  1  " ^ rest ^ "   1 1 1 1  1000000" in
  refused "map 1" (table "1 1 1 1 1 1 8 8 0") "1 8"; refused "map -1" (table "1 1 1 1 -1 1 8 8 0") "1 8";
  refused "9 to 8" (table "1 1 1 1 0 1 9 8 0") "1 8"; taken "8 to 9" (table "1 1 1 1 0 1 8 9 0") "1 8"; refused "no range" (table "1 1 1 1 0 0 0") "1 8";
  taken "64 ranges" (table ("1 1 1 1 0 64 " ^ times 64 "8 8" ^ " 0")) "1 8"; refused "65 ranges" (table ("1 1 1 1 0 65 " ^ times 65 "8 8" ^ " 0")) "1 8";
  refused "range" (table "1 1 1 1 0 1 0 32768 0") "1 8";
  refused "weight 0" (table "1 0 1 0 0") "1 8"; refused "weight 11" (table "1 11 1 0 0") "1 8"; taken "weight 10" (table "1 10 1 0 0") "1 8";
  refused "no term" (table "0 0") "1 8"; taken "20 terms" (table ("20 " ^ times 20 "1 1 0" ^ " 0")) "1 8"; refused "21 terms" (table ("21 " ^ times 21 "1 1 0" ^ " 0")) "1 8";
  taken "20 tests" (table ("1 1 1 20 " ^ times 20 "0 1 8 8" ^ " 0")) "1 8"; refused "21 tests" (table ("1 1 1 21 " ^ times 21 "0 1 8 8" ^ " 0")) "1 8";
  refused "word 3" (table "1 1 3 0 0") "1 8"; refused "word 0" (table "1 1 0 0 0") "1 8"; refused "flag 2" (table "1 1 1 0 2 1 0") "1 8";
  refused "no figures" "0 1 -1000000  0   1 1 1 1  1000000" "1 8";
  taken "200 figures" ("0 1 -1000000  200 " ^ times 200 "1 1 1 0 0" ^ "   1 1 1 1  1000000") "1 8"; refused "201 figures" ("0 1 -1000000  201 " ^ times 201 "1 1 1 0 0" ^ "   1 1 1 1  1000000") "1 8";
  refused "fill" "0 1 40000  1  1 1 1 0 0   1 1 1 1  1000000" "1 8"; refused "two fills" "0 2 0 0  1  1 1 1 0 0   1 1 1 1  1000000" "1 8";
  taken "last year" "117 2036  1 1 1 20  1000000" ("1 " ^ times 20 "8"); refused "2037" "117 2037  1 1 1 21  1000000" ("1 " ^ times 21 "8"); refused "2016" "117 2016  1 1 1 0  1000000" "1";
  refused "wanted" "118 2018  1 2019  1 1 1 2  1000000" "1 8 8"; refused "wanted 2016" "118 2018  1 2016  1 1 1 2  1000000" "1 8 8";
  refused "214 4" "214 4  1 1 1 1  1000000" "1 1"; refused "214 0" "214 0  1 1 1 1  1000000" "1 1"; refused "entry 30" "30  1 1 1 1  1000000" "1 1"; refused "no header" "" "1 1";
  let wide w d area = Printf.sprintf "0 1 -1000000  1  1 1 1 1 0 1 8 8  1 1 0   %d 1 %d 1  %d" w d area in
  taken "100,000 large pixels" (wide 1 100_000 100_000_000_000) (times 100_000 "1" ^ " " ^ times 100_000 "8");
  refused "100,001 large pixels" (wide 1 100_001 100_000_000_000) (times 100_001 "1" ^ " " ^ times 100_001 "8");
  taken "1,000,000 watersheds" (wide 1_000_000 1 1) "1000000 8"; refused "1,000,001 watersheds" (wide 1_000_001 1 1) "1 8"; refused "no watershed" (wide 0 1 1) "0 8";
  say "1,000,000 columns" (wide 1 1_000_000 1) (times 1_000_000 "1" ^ " " ^ times 1_000_000 "8") "1 1000000 1000000 0 1000000 1000000\n";
  refused "1,000,001 columns" (wide 1 1_000_001 1) (times 1_000_001 "1" ^ " " ^ times 1_000_001 "8");
  (* the largest area, 2 x 10^18, and the product 2 x 10^24 *)
  say "largest" ("0 1 -1000000  1  20 " ^ times 20 "10 1 0" ^ " 1 1 0   1 1 100000 1  100000000000") (times 100_000 "1" ^ " " ^ times 100_000 "8")
    "1 10000000000000000 2000000000000000000 0 10000000000000000 200000000\n";
  Printf.printf "%d of %d examples right\n" (!done_ - !bad) !done_;
  if !bad > 0 then exit 1
