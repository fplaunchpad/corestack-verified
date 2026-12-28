(* The worked examples of section 5, given to the program as texts. A run, not a proof. *)
open Area_spec
open Tables

let codes s = List.init (String.length s) (fun i -> Char.code s.[i])
let m = -1_000_000
let u = 1_000_000 (* the area of a pixel *)
let bad = ref 0 and done_ = ref 0

let words l = String.concat " " (List.map string_of_int l)

(* The lines of the answer as numbers, or none when it is refused. *)
let run header pixels =
  match (Program.header (codes header)).job with
  | Unread -> None
  | Read j ->
    match (Program.run_text j (codes pixels)).found.sheet with
    | None -> None
    | Some s -> Some (List.init j.w (fun i ->
      let l = String.concat "" (List.map (fun c -> String.make 1 (Char.chr c)) (Program.print s (i + 1))) in
      List.map int_of_string (String.split_on_char ' ' (String.trim l))))

let say name got wanted =
  incr done_;
  if got <> wanted then begin
    incr bad; Printf.printf "WRONG %s\n" name;
    (match got with None -> print_endline "  refused" | Some l -> List.iter (fun l -> print_endline ("  " ^ words l)) l)
  end

let header ?(w = 1) ?(d = 0) ?(areas = [u]) form maps =
  words (Format.put_job { form; w; h = List.length areas; d = (if d > 0 then d else List.length (List.hd maps) / List.length areas); k = List.length maps; areas })

(* One row of watershed 1. Each figure is its area, what is open, the area below and the share. *)
let one name form maps whole figures =
  let ids = List.map (fun _ -> 1) (List.hd maps) in
  say name (run (header form maps) (words (ids @ List.concat maps))) (Some [1 :: whole :: List.concat figures])

let all1 j ranges = all [on j ranges]
let r = single
let crop = { lo = 8; hi = 11 }
let alone ?(o = 0) a = [a; o; m; m]
let any_of n = all (List.init n (fun _ -> on 0 [r 8]))
let part ?(o = 0) a under share = [a; o; under; share]

let () =
  let class8 fill = Format.Any_table ([fill], [figure (all1 0 [r 8]) of_all]) in
  one "1 one class" (class8 m) [[8; 8; 6; m]] (4 * u) [part (2 * u) ~o:u (4 * u) 500_000];
  one "2 fill" (class8 0) [[8; 8; 6; m]] (4 * u) [part (2 * u) (4 * u) 500_000];
  let crops = Format.Any_table ([m], [figure (all1 0 [crop]) of_all]) in
  say "3 rows" (run (header ~w:3 ~areas:[1_000_000; 999_993] crops [[8; 6; 8; 8; 8; 6]]) (words [1; 1; 0; 1; 2; 2; 8; 6; 8; 8; 8; 6]))
    (Some [[1; 2_999_993; 1_999_993; 0; 2_999_993; 666_666]; [2; 1_999_986; 999_993; 0; 1_999_986; 500_000]; [3; m; m; m; m; m]]);
  one "4 ever" (Entry (Ever_cropped 2019)) [[8; 6; 6; 6]; [6; 10; 6; m]; [m; 6; 6; 6]] (4 * u) [alone (2 * u) ~o:u];
  let none = alone 0 in
  one "5 intensity" (Entry (Intensity (2019, [2017; 2018; 2019]))) [[8; 9; 10; 6]; [11; 11; 11; 6]; [6; 6; 6; 6]] (4 * u)
    [alone (3 * u); alone u; alone u; alone u; none; alone (2 * u); none; none; none; alone (3 * u); none; none; none; none; none; none;
     part (4 * u) (3 * u) 1_333_333; part (9 * u) (3 * u) 3_000_000; part 0 (3 * u) 0];
  one "6 never" (Entry (Intensity (2018, [2017; 2018]))) [[6; 6]; [7; 1]] (2 * u) (List.init 11 (fun _ -> none) @ [part 0 0 m; part 0 0 m]);
  let gap = alone 0 ~o:u in
  one "7 gap" (Entry (Intensity (2018, [2017; 2018]))) [[11; 11]; [11; m]] (2 * u)
    [alone (2 * u); none; none; none; alone (2 * u); none; gap; gap; gap; alone u ~o:u; gap; part (6 * u) (2 * u) 3_000_000; part (3 * u) ~o:u (2 * u) 1_500_000];
  one "8 gain" (Entry Forest_gain) [[0; 0; 0; 0; 1; m]; [1; 1; 1; 0; 1; 1]; [1; 0; m; 1; 0; 0]] (6 * u) [alone (2 * u) ~o:(2 * u); part u ~o:(2 * u) (2 * u) 500_000];
  one "9 fringe" (Entry Forest_edge) [[6; 7; 6; 3; 6]; [-1; -1; 0; -1; -1]; [1; 1; 1; 1; m]; [1; m; m; 1; 1]] (5 * u)
    [part (3 * u) (5 * u) 600_000; alone (3 * u); alone (3 * u); part u (3 * u) 333_333; part (2 * u) (3 * u) 666_667];
  one "10 no fringe" (Entry Forest_edge) [[6]; [-1]; [1]; [m]] u [part 0 u 0; alone u; alone u; part 0 0 m; part 0 0 m];
  let third = part u (3 * u) 333_333 and no = part 0 (3 * u) 0 in
  one "11 shrubs" (Entry Trees_in_shrubs) [[1; 1; 1; 1; 2; 0]; [0; 0; 0; 1; 0; 0]; [6; 6; 6; 6; 12; 12]; [8; 6; 13; 6; 7; 12]] (6 * u)
    [alone (2 * u); alone u; alone (5 * u); alone (4 * u); part (3 * u) (4 * u) 750_000; no; no; no; no; no; third; no; third; third];
  one "12 change" (Entry Tree_change) [[-2; -1; 0; 3; 4; 5; m]] (7 * u) [alone u; alone u; alone u; none; none; alone (2 * u); alone u];
  one "13 soil" (Entry Soil) [[8; 11; 6; 12; 13; 5; m]] (7 * u) [alone (2 * u) ~o:u; alone (3 * u) ~o:u];
  one "14 streams" (Entry Streams) [[1; 1; 3; m; m; m]] (6 * u)
    (List.init 11 (fun k -> if k = 0 then part (2 * u) (6 * u) 333_333 else if k = 2 then part u (6 * u) 166_667 else part 0 (6 * u) 0));
  one "15 one of three" (class8 m) [[8; 6; 6]] (3 * u) [part u (3 * u) 333_333];
  one "15 two of three" (class8 m) [[8; 8; 6]] (3 * u) [part (2 * u) (3 * u) 666_667];
  say "15 half" (run (header ~areas:[1; 1_999_999] (class8 m) [[8; 6]]) (words [1; 1; 8; 6])) (Some [[1; 2_000_000; 1; 0; 2_000_000; 1]]);
  one "16 no test" (Any_table ([m], [figure (all []) None; figure (any []) None])) [[8; m]] (2 * u) [alone (2 * u); none];
  one "17 outside below" (Any_table ([m; 0], [figure (all1 0 [crop]) (Some (all1 1 [r 1]))])) [[8; 8; 6]; [1; m; 1]] (3 * u) [part (2 * u) (2 * u) 500_000];
  one "18 two terms" (Any_table ([m], [{ terms = [{ weight = 1; what = all1 0 [crop] }; { weight = 2; what = all1 0 [r 8] }]; below = of_all }])) [[8; 6]] (2 * u) [part (3 * u) (2 * u) 1_500_000];
  (* 19: what is refused, and the same just inside the limit *)
  let refused name header pixels = say ("19 " ^ name) (run header pixels) None in
  let taken name header pixels = incr done_; if run header pixels = None then begin incr bad; Printf.printf "REFUSED %s\n" name end in
  let any ?(fill = [m]) terms below = Format.Any_table (fill, [{ terms; below }]) in
  let term ?(weight = 1) what = { weight; what } in
  let with_ranges l = any [term (all [on 0 l])] None in
  refused "id" (header (class8 m) [[8]]) "2 8"; refused "id below 0" (header (class8 m) [[8]]) "-1 8";
  refused "class" (header (class8 m) [[8]]) "1 40000"; refused "class + 1" (header (class8 m) [[8]]) "1 32768"; taken "class" (header (class8 m) [[8]]) "1 32767";
  refused "class - 1" (header (class8 m) [[8]]) "1 -32769"; taken "class -" (header (class8 m) [[8]]) "1 -32768";
  refused "pixel of 0" (header ~areas:[0] (class8 m) [[8]]) "1 8"; taken "largest pixel" (header ~areas:[100_000_000_000] (class8 m) [[8]]) "1 8";
  refused "larger pixel" (header ~areas:[100_000_000_001] (class8 m) [[8]]) "1 8";
  refused "two ids" (header ~d:1 (class8 m) [[8]]) "1 1 8"; refused "no number" (header (class8 m) [[8]]) "1 8.5"; refused "a word" ("x " ^ header (class8 m) [[8]]) "1 8";
  refused "map 1" (header (any [term (all1 1 [r 8])] None) [[8]]) "1 8"; refused "map -1" (header (any [term (all1 (-1) [r 8])] None) [[8]]) "1 8";
  refused "9 to 8" (header (with_ranges [{ lo = 9; hi = 8 }]) [[8]]) "1 8"; refused "no range" (header (with_ranges []) [[8]]) "1 8";
  taken "64 ranges" (header (with_ranges (List.init 64 r)) [[8]]) "1 8"; refused "65 ranges" (header (with_ranges (List.init 65 r)) [[8]]) "1 8";
  refused "range" (header (with_ranges [{ lo = 0; hi = 32_768 }]) [[8]]) "1 8";
  refused "weight 0" (header (any [term ~weight:0 (all [])] None) [[8]]) "1 8"; refused "weight 11" (header (any [term ~weight:11 (all [])] None) [[8]]) "1 8";
  taken "weight 10" (header (any [term ~weight:10 (all [])] None) [[8]]) "1 8";
  refused "no term" (header (any [] None) [[8]]) "1 8"; refused "21 terms" (header (any (List.init 21 (fun _ -> term (all []))) None) [[8]]) "1 8";
  taken "20 terms" (header (any (List.init 20 (fun _ -> term (all []))) None) [[8]]) "1 8";
  taken "20 tests" (header (any [term (any_of 20)] None) [[8]]) "1 8"; refused "21 tests" (header (any [term (any_of 21)] None) [[8]]) "1 8";
  refused "word 3" (header (any [term { word = 3; tests = [] }] None) [[8]]) "1 8";
  refused "no figures" (header (Any_table ([m], [])) [[8]]) "1 8"; taken "200 figures" (header (Any_table ([m], List.init 200 (fun _ -> figure (all []) None))) [[8]]) "1 8";
  refused "201 figures" (header (Any_table ([m], List.init 201 (fun _ -> figure (all []) None))) [[8]]) "1 8";
  refused "fill" (header (class8 40_000) [[8]]) "1 8"; refused "two fills" (header (any ~fill:[m; m] [term (all [])] None) [[8]]) "1 8";
  taken "last year" (header (Entry (Ever_cropped 2036)) (List.init 20 (fun _ -> [8]))) (words (1 :: List.init 20 (fun _ -> 8)));
  refused "2037" (header (Entry (Ever_cropped 2037)) (List.init 21 (fun _ -> [8]))) (words (1 :: List.init 21 (fun _ -> 8)));
  refused "wanted" (header (Entry (Intensity (2018, [2019]))) [[8]; [8]]) "1 8 8"; refused "wanted 2016" (header (Entry (Intensity (2018, [2016]))) [[8]; [8]]) "1 8 8";
  taken "100,000 large pixels" (header ~d:100_000 ~areas:[100_000_000_000] (class8 m) [[8]]) (words (List.init 200_000 (fun i -> if i < 100_000 then 1 else 8)));
  refused "100,001 large pixels" (header ~d:100_001 ~areas:[100_000_000_000] (class8 m) [[8]]) (words (List.init 200_002 (fun i -> if i < 100_001 then 1 else 8)));
  (* the largest area, 2 x 10^18, and the product 2 x 10^24 *)
  say "largest" (run (header ~d:100_000 ~areas:[100_000_000_000] (any (List.init 20 (fun _ -> term ~weight:10 (all []))) of_all) [[8]]) (words (List.init 200_000 (fun i -> if i < 100_000 then 1 else 8))))
    (Some [[1; 10_000_000_000_000_000; 2_000_000_000_000_000_000; 0; 10_000_000_000_000_000; 200_000_000]]);
  Printf.printf "%d of %d examples right\n" (!done_ - !bad) !done_;
  if !bad > 0 then exit 1
