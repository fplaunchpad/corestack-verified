(* The worked examples of section 7 of the rule, run through the proved code. A test. *)
open Water_spec

let m = 1_000_000
let bad = ref 0 and run = ref 0
let check name got want =
  incr run;
  if got <> want then begin
    incr bad;
    let show l = String.concat " " (List.map string_of_int l) in
    Printf.printf "WRONG %s: %s, not %s\n" name (show got) (show want)
  end

let int v = match Bigint.to_int_opt v with Some x -> x | None -> failwith "large"
let three (s : seasons) = [int s.kharif; int s.rabi; int s.zaid]
let years l = List.concat_map three l
let table rows = Iarray.of_list (List.map Iarray.of_list rows)
let flat n w v = List.init n (fun _ -> List.init w (fun _ -> v))

(* [pixels] are (area, body, watershed, classes). [crops] has the four areas of each year for
   every watershed. *)
let make ?(gaps = 0) ?(split = 0) ?(base = 0) ?(bare = 0) ?crops ~n ~sheds ~lists source : input =
  let crop j = table (match crops with None -> flat n sheds 0
    | Some c -> List.map (fun four -> List.init sheds (fun _ -> List.nth four j)) c) in
  { years = n; watersheds = sheds; lists = table lists; source; gaps; split; base; bare;
    cropped = { only_kharif = crop 0; only_other = crop 1; double = crop 2; triple = crop 3 } }

let pixels n l =
  let get f = Iarray.of_list (List.map f l) in
  Pixels { ground = get (fun (a, _, _, _) -> a); body = get (fun (_, b, _, _) -> b);
           holder = get (fun (_, _, w, _) -> w);
           classes = table (List.init n (fun y -> List.map (fun (_, _, _, c) -> List.nth c y) l)) }

let answer (i : input) =
  if Iarray.length i.lists < 1_000_000 then Water_kernel.answer_of i else failwith "large"
let results i = match answer i with Water_valid.Accepted r -> r | Refused -> failwith "refused"
let refused name i = check name [match answer i with Water_valid.Refused -> 1 | Accepted _ -> 0] [1]
let accepted name i = check name [match answer i with Water_valid.Refused -> 1 | Accepted _ -> 0] [0]

let one l = List.map (fun c -> (m, 1, 1, c)) l
let single ?gaps ?base ?crops n l = results (make ?gaps ?base ?crops ~n ~sheds:1 ~lists:[[1]] (pixels n (one l)))
let body r = List.hd r.bodies and shed r = List.hd r.sheds
let times k l = List.map (fun x -> if x < 0 then x else k * x) l
let gone = [-1; -1; -1]

let () =
  let first = [[4; 3; 1]; [3; 2; 6]; [2; 2; 6]; [6; 6; 2]; [4; 6; 6]] in
  let r = single 3 first in
  check "1 areas" (years (body r).areas.each) (times m [4; 3; 2; 3; 1; 0; 1; 0; 0]);
  check "1 shares" (years (body r).shares) (times 100_000 [8; 6; 4; 6; 2; 0; 2; 0; 0]);
  check "1 extent, class" [int (body r).areas.extent; (body r).class_] [5 * m; 1];
  check "2 8a" (three (shed r).of_water) [m; 361_111; 166_667];
  check "2 8c 8d" [int (shed r).mean_kharif; int (shed r).mean_rabi; int (shed r).rabi_ratio] [2_666_667; 1_333_333; 5_000];
  check "2 8a base 1" (three (shed (single ~base:1 3 first)).of_water) [533_333; 266_667; 133_333];
  let crops = List.map (times m) [[20; 4; 30; 10]; [40; -1; 0; 0]; [10; 0; 0; 0]] in
  check "3" (three (shed (single ~crops 3 first)).of_crops) [80_556; 68_182; 200_000];
  let crops = List.map (times m) [[20; -1; 30; 10]; [-1; 40; 0; 0]; [10; 0; -1; 10]] in
  check "missing cropped land" (three (shed (single ~crops 3 first)).of_crops) [66_667; 25_000; 100_000];
  let gap = [[2; 0]; [4; 6]; [3; 0]; [6; 2]] in
  let four g = let r = single ~gaps:g 2 gap in
    int (body r).areas.extent :: years (body r).areas.each
    @ [List.nth (three (shed r).of_water) 1; int (shed r).mean_kharif; int (shed r).rabi_ratio] in
  check "4 gaps 0" (four 0) (times m [4; 3; 2; 1; 1; 0; 0] @ [333_334; 2 * m; 5_000]);
  check "4 gaps 1" (four 1) (times m [4; 3; 2; 1; -1; -1; -1] @ [666_667; 3 * m; 6_667]);
  List.iter (fun g ->
    let r = single ~gaps:g 3 [[4; 0; 2]; [3; 255; 6]] in
    check "5" (int (body r).areas.extent :: int (shed r).mean_kharif :: years (body r).areas.each)
      (2 * m :: 1_500_000 :: times m [2; 2; 1; -1; -1; -1; 1; 0; 0])) [0; 1];
  let figures (s : shed_result) = three s.of_water @ three s.of_crops @ [int s.mean_kharif; int s.mean_rabi; int s.rabi_ratio] in
  let some_crops = [[m; m; m; m]; [m; m; m; m]] in
  let dry = [-1; -1; -1; 0; 0; 0; 0; 0; -1] in
  List.iter (fun base ->
    let r = single ~base ~crops:some_crops 2 [[6; 8]; [1; 10]] in
    check "6" (int (body r).areas.extent :: (body r).class_ :: years (body r).areas.each @ years (body r).shares)
      [0; 0; 0; 0; 0; 0; 0; 0; -1; -1; -1; -1; -1; -1];
    check "6 figures" (figures (shed r)) dry) [0; 1];
  let r = single ~crops:some_crops 2 [[0; 0]; [0; 0]] in
  check "7" (int (body r).areas.extent :: (body r).class_ :: years (body r).areas.each @ years (body r).shares @ figures (shed r))
    (List.init 23 (fun _ -> -1));
  let empty bare = results (make ~bare ~crops:some_crops ~n:2 ~sheds:1 ~lists:[] (pixels 2 [])) in
  let all r = int (shed r).water.extent :: years (shed r).water.each @ figures (shed r) in
  check "8 bare 0" (all (empty 0)) (List.init 16 (fun _ -> -1));
  check "8 bare 1" (all (empty 1)) (List.init 7 (fun _ -> 0) @ dry);
  check "8 left-over" (int (empty 0).left_over.extent :: years (empty 0).left_over.each) (List.init 7 (fun _ -> 0));
  let last base = single ~base 3 [[6; 6; 3]; [6; 6; 3]] in
  check "9" (int (body (last 0)).areas.extent :: years (body (last 0)).shares) [2 * m; 0; 0; 0; 0; 0; 0; m; m; 0];
  check "9 8a" [List.nth (three (shed (last 0)).of_water) 1; List.nth (three (shed (last 1)).of_water) 1] [m; 333_333];
  let seven = List.map (fun c -> (m, 1, 1, c)) [[4; 2]; [3; 6]; [2; 6]; [4; 4]; [2; 2]]
    @ [(m, 1, 2, [2; 3]); (m, 1, 2, [6; 2])] in
  let two ?(list = [1; 2]) split = results (make ~split ~n:2 ~sheds:2 ~lists:[list] (pixels 2 seven)) in
  let row (a : areas) = years a.each @ [int a.extent] in
  let sheds r = List.map (fun (s : shed_result) -> row s.water) r.sheds in
  let half = [3_000_000; 1_500_000; 1_000_000; 2_500_000; 1_000_000; 500_000; 3_500_000] in
  let by_pixel = List.map (times m) [[5; 3; 2; 3; 1; 1; 5]; [1; 0; 0; 2; 1; 0; 2]] in
  check "10 body" (row (body (two 0)).areas @ [(body (two 0)).class_; (body (two 1)).class_]) (times m [6; 3; 2; 5; 2; 1; 7] @ [1; 1]);
  check "10 split 0" (List.concat (sheds (two 0))) (half @ half);
  check "10 split 1" (List.concat (sheds (two 1))) (List.concat by_pixel);
  let r = two ~list:[1; 2; 0] 0 in
  let parts j = List.map (fun l -> List.nth l j) (sheds r @ [row r.left_over]) in
  check "11 extent" (parts 6) [2_333_334; 2_333_333; 2_333_333];
  check "11 zaid" (parts 2) [666_667; 666_667; 666_666];
  let r = two ~list:[1; 2; 0] 1 in
  check "11 split 1" (List.concat (sheds r) @ row r.left_over) (List.concat by_pixel @ List.init 7 (fun _ -> 0));
  List.iter (fun (extent, c) ->
    let r = results (make ~n:1 ~sheds:1 ~lists:[[1]] (pixels 1 [(extent, 1, 1, [2])])) in
    check "12" [(body r).class_] [c])
    [4_999_999, 0; 5_000_000, 1; 9_999_999, 1; 10_000_000, 2; 49_999_999, 2; 50_000_000, 3; 4_995_000, 0];
  let r = results (make ~n:2 ~sheds:1 ~lists:[[1]; [1]] (pixels 2 [(5 * m, 1, 1, [2; 0]); (m, 2, 1, [2; 2])])) in
  check "13" [int (List.hd (shed r).water.each).kharif; int (List.nth (shed r).water.each 1).kharif; int (shed r).mean_kharif]
    [6 * m; -1; 6 * m];
  let layer ?(n = 1) ?(split = 0) ?(whole = -1) given area k kr krz =
    let t l = table (List.map (fun x -> [x]) l) in
    make ~split ~n ~sheds:1 ~lists:[[1]] (Layer { given = Iarray.of_list [given]; whole = Iarray.of_list [whole];
      area = t area; k = t k; kr = t kr; krz = t krz }) in
  let r = results (layer ~n:2 (-1) [30_000_000; 0] [750_000; 0] [333_333; 0] [0; 0]) in
  check "14" (int (body r).areas.extent :: three (List.hd (body r).areas.each)) [40_000_000; 30_000_000; 13_333_320; 0];
  let r = results (layer ~n:3 (-1) [90_000_000; 30_000_000; 5] [900_000; 750_000; -1] [0; 0; 0] [0; 0; 0]) in
  check "newest year with an area and a share" [int (body r).areas.extent] [40_000_000];
  let in_list holder list = make ~n:1 ~sheds:3 ~lists:[list] (pixels 1 [(m, 1, holder, [2])]) in
  refused "15 pixel outside the list" (in_list 3 [1; 2]);
  accepted "15 pixel in the list" (in_list 2 [1; 2]);
  accepted "pixel in 0, not in the list" (in_list 0 [1; 2]);
  refused "15 watershed twice" (in_list 2 [2; 2]);
  accepted "0 twice" (in_list 2 [0; 2; 0]);
  refused "15 rabi above kharif" (layer 40_000_000 [16_000_000] [400_000] [500_000] [0]);
  refused "15 difference 42" (layer 40_000_000 [30_000_042] [750_000] [0] [0]);
  accepted "15 difference 41" (layer 40_000_000 [30_000_041] [750_000] [0] [0]);
  refused "layer with split 1" (layer ~split:1 40_000_000 [30_000_000] [750_000] [0] [0]);
  let extent whole given = int (body (results (layer ~whole given [0] [0] [0] [0]))).areas.extent in
  check "total area" [extent 7 (-1); extent 7 0; extent 0 0; extent 7 9] [7; 7; -1; 9];
  refused "a body without a pixel" (make ~n:1 ~sheds:1 ~lists:[[1]; [1]] (pixels 1 [(m, 1, 1, [2])]));
  refused "an empty list" (make ~n:1 ~sheds:1 ~lists:[[]] (pixels 1 [(m, 1, 0, [2])]));
  refused "a small pixel" (make ~n:1 ~sheds:1 ~lists:[[1]] (pixels 1 [(9_999, 1, 1, [2])]));
  refused "gaps 2" (make ~gaps:2 ~n:1 ~sheds:1 ~lists:[[1]] (pixels 1 [(m, 1, 1, [2])]));
  let r = results (make ~split:1 ~n:1 ~sheds:1 ~lists:[[1]] (pixels 1 [(m, 1, 1, [2]); (m, 1, 0, [3])])) in
  check "left-over by pixels" (row r.left_over @ row (shed r).water) (times m [1; 1; 0; 1; 1; 0; 0; 1]);
  Printf.printf "%d of %d checks agree\n" (!run - !bad) !run;
  exit (if !bad > 0 then 1 else 0)
