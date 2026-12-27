(* The 18 worked examples of section 6 of the rule, run through the proved code. These are tests:
   they show that the definition means what the examples say. *)
open Tables
open Results

let a0 = { slack = 0; parts = 0; carry = 0; first_year = 2020; last_year = 2022; unknown = 0; shared = 1;
           have = 1; least = 100; unit = 1; noarea = 0; keep = 0 }
let ints (l : int list) : int iarray = Iarray.of_list l
let t0 = { a = a0; watersheds = ints [10]; villages = ints []; rows = Iarray.of_list []; overlaps = Iarray.of_list [];
           works = Iarray.of_list []; work_villages = Iarray.of_list []; bodies = ints []; body_watersheds = Iarray.of_list [];
           body_villages = Iarray.of_list []; points = Iarray.of_list []; near = Iarray.of_list [] }

let rows l = Iarray.of_list (List.map (fun (r_village, r_people, r_literate, r_sc, r_st) -> { r_village; r_people; r_literate; r_sc; r_st }) l)
let overlaps l = Iarray.of_list (List.map (fun (o_watershed, o_village, o_area) -> { o_watershed; o_village; o_area }) l)
let works l = Iarray.of_list (List.map (fun (w_watershed, w_year, w_category) -> { w_watershed; w_year; w_category }) l)
let pairs l = Iarray.of_list (List.map (fun (one, two) -> { one; two }) l)
let points l = Iarray.of_list (List.map (fun (spread, capacity, depth) -> { spread; capacity; depth }) l)

let bad = ref 0 and done_ = ref 0
let same name (got : int list) (want : int list) =
  incr done_;
  if got <> want then begin
    incr bad;
    let show l = String.concat " " (List.map string_of_int l) in
    Printf.printf "WRONG %s: %s, and not %s\n" name (show got) (show want)
  end

(* The tables as numbers, in the order of the README. *)
let words t : int iarray =
  let a = t.a in let table l each = Iarray.length l :: List.concat_map each (Iarray.to_list l) in
  let numbers l = table l (fun v -> [v]) and two l = table l (fun p -> [p.one; p.two]) in
  Iarray.of_list (
    [a.slack; a.parts; a.carry; a.first_year; a.last_year; a.unknown; a.shared; a.have; a.least; a.unit; a.noarea; a.keep]
    @ numbers t.watersheds @ numbers t.villages @ table t.rows (fun r -> [r.r_village; r.r_people; r.r_literate; r.r_sc; r.r_st])
    @ table t.overlaps (fun o -> [o.o_watershed; o.o_village; o.o_area]) @ table t.works (fun w -> [w.w_watershed; w.w_year; w.w_category])
    @ two t.work_villages @ numbers t.bodies @ two t.body_watersheds @ two t.body_villages
    @ table t.points (fun p -> [p.spread; p.capacity; p.depth]) @ two t.near)
let outcome t = match Answer.run (words t) with
  | Format.Answered a -> a.outcome
  | Format.Too_long | Format.Malformed -> print_endline "WRONG: these are no tables"; exit 1
let status t = match outcome t with Refused s -> s | Accepted _ -> 0
let results t = match outcome t with Refused s -> Printf.printf "WRONG: refused with %d\n" s; exit 1 | Accepted r -> r
let each (type a : immutable_data) (l : a iarray) (f : a -> int) = List.map f (Iarray.to_list l)
let counts f = [f.people; f.literate; f.sc; f.st]
let shares f = [f.literate_share; f.sc_share; f.st_share]
let shed (r : results) i = Iarray.get r.watersheds i and town (r : results) i = Iarray.get r.villages i
let numbers n = [n.undated; n.other_years; n.left_out; n.outside; n.counted]
let sum = List.fold_left (+) 0

let village l parts =
  let r = results { t0 with a = { a0 with parts }; villages = ints [10]; rows = rows (List.map (fun (p, l, c, d) -> 1, p, l, c, d) l) } in
  let v = town r 0 in counts v.living @ shares v.living @ [v.both_share]

let () =
  let both name l want0 want1 = same (name ^ ", parts 0") (village l 0) want0; same (name ^ ", parts 1") (village l 1) want1 in
  let u = 1000, 600, 200, 100 in
  both "1 twice the same" [u; u] [1000; 600; 200; 100; 6000; 2000; 1000; 3000] [2000; 1200; 400; 200; 6000; 2000; 1000; 3000];
  both "1 three rows" [900, 700, 90, 0; 500, 390, 60, 0; 400, 310, 30, 0]
    [900; 700; 90; 0; 7777; 1000; 0; 1000] [1800; 1400; 180; 0; 7777; 1000; 0; 1000];
  let nobody = [0; 0; 0; 0; -1; -1; -1; -1] and nothing = [-1; -1; -1; -1; -1; -1; -1; -1] in
  both "1 nobody" [0, 0, 0, 0] nobody nobody; both "1 no row" [] nothing nothing;
  both "1 nothing known" [-1, -1, -1, -1] nothing nothing;
  let gap = [400; 300; -1; 20; 7500; -1; 500; -1] in both "1 SC not known" [400, 300, -1, 20] gap gap;
  same "2 of three" (village [3, 0, 1, 1] 0) [3; 0; 1; 1; 0; 3333; 3333; 6666];
  same "2 of seven" (village [7, 0, 1, 1] 0) [7; 0; 1; 1; 0; 1428; 1428; 2857]

let doubled carry = { t0 with a = { a0 with carry }; watersheds = ints [1000; 500; 300]; villages = ints [800; 600; 600; 200];
  rows = rows [1, 1000, 600, 200, 100; 2, 300, 150, 100, 0; 3, 300, 90, 0, 0; 4, 50, 5, 5, 5];
  overlaps = overlaps [1, 1, 600; 1, 2, 250; 1, 3, 250; 2, 1, 200; 2, 2, 350; 2, 3, 350] }

let () =
  let r = results (doubled 0) in
  same "3 shares" (each r.overlap_shares Fun.id) [6000; 2500; 2500; 4000; 7000; 7000];
  same "3 main villages" (each r.watersheds (fun w -> w.main)) [1; 2; 0];
  same "3 homes" (each r.villages (fun v -> v.home)) [1; 2; 2; 0];
  same "3 open" (each r.watersheds (fun w -> w.opened)) [0; 0; 300];
  same "3 double" (each r.watersheds (fun w -> w.doubled)) [100; 400; 0];
  let people name r a b rests =
    same (name ^ ", first") (counts (shed r 0).folk @ shares (shed r 0).folk) a;
    same (name ^ ", second") (counts (shed r 1).folk @ shares (shed r 1).folk) b;
    same (name ^ ", third") (counts (shed r 2).folk @ shares (shed r 2).folk) [-1; -1; -1; -1; -1; -1; -1];
    same (name ^ ", rest") (each r.villages (fun v -> v.rest)) rests in
  people "4" r [100_000; 55_000; 19_166; 7_500; 5500; 1916; 750] [60_000; 29_000; 10_833; 2_500; 4833; 1805; 416] [0; 0; 0; 5000];
  let whole = [160_000; 84_000; 30_000; 10_000; 5250; 1875; 625] in
  people "5" (results (doubled 1)) whole whole [-1; -1; -1; -1];
  people "6" (results (doubled 2)) [100_000; 60_000; 20_000; 10_000; 6000; 2000; 1000] [60_000; 24_000; 10_000; 0; 4000; 1666; 0] [0; 0; 0; 5000]

let () =
  let r = results { t0 with watersheds = ints [10; 10; 10]; villages = ints [3]; rows = rows [1, 1, 0, 0, 0]; overlaps = overlaps [1, 1, 1; 2, 1, 1; 3, 1, 1] } in
  same "7 people" (each r.watersheds (fun w -> w.folk.people)) [33; 33; 33];
  same "7 rest" [(town r 0).rest] [1];
  let t = { t0 with watersheds = ints [10; 10]; villages = ints [9]; rows = rows [1, 10, 0, 0, 0]; overlaps = overlaps [1, 1, 5; 2, 1, 5] } in
  same "8 without slack" [status t] [5];
  let r = results { t with a = { a0 with slack = 1 } } in
  same "8 with slack" (each r.watersheds (fun w -> w.folk.people) @ [(town r 0).rest]) [500; 500; 0];
  let t = { t0 with villages = ints [5; 5]; rows = rows [1, 10, 5, 1, 0; 2, -1, -1, -1, -1]; overlaps = overlaps [1, 1, 5; 1, 2, 5] } in
  let w = shed (results t) 0 in same "9" (counts w.folk @ [w.gaps]) [1000; 500; 100; 0; 1];
  let w = shed (results { t with overlaps = overlaps [1, 2, 5] }) 0 in same "9 only the second" (counts w.folk @ [w.gaps]) [-1; -1; -1; -1; 1]

(* The works of example 10, as watersheds and as villages. The last work is in two villages. *)
let () =
  let kinds = [1, 2020, 2; 1, 2020, 0; 1, 2022, 1; 1, 2023, 1; 1, -1, 1; 0, 2021, 3; 2, 2021, 0; 0, 2021, 4] in
  let t unknown shared = { t0 with a = { a0 with unknown; shared }; watersheds = ints [10; 10]; villages = ints [10; 10]; works = works kinds;
    work_villages = pairs [1, 1; 2, 1; 3, 1; 4, 1; 5, 1; 7, 2; 8, 1; 8, 2] } in
  let table (r : results) = sum (List.concat_map (fun (x : region) -> Iarray.to_list x.cells) (Iarray.to_list r.village_works)) in
  List.iter (fun (unknown, shared, five, all) ->
    let r = results (t unknown shared) in
    let name = Printf.sprintf "10 unknown %d shared %d" unknown shared in
    same (name ^ ", numbers") (numbers r.village_numbers) five; same (name ^ ", table") [table r] [all])
    [0, 1, [1; 1; 0; 1; 5], 6; 1, 1, [1; 1; 0; 1; 5], 6; 2, 1, [1; 1; 2; 1; 3], 4;
     0, 0, [1; 1; 0; 1; 5], 5; 2, 0, [1; 1; 2; 1; 3], 3];
  let first = Iarray.get (results (t 0 1)).village_works 0 in
  same "10 region 1" (first.total :: Iarray.to_list first.shares) [4; 2500; 2500; 2500; 0; 2500; 0; 0; 0];
  same "10 region 1, 2022" [Iarray.get first.cells (8 * 2 + 1)] [1];
  same "10 as 7" (Iarray.to_list (Iarray.get (results (t 1 1)).village_works 0).shares) [0; 2500; 2500; 0; 2500; 0; 0; 2500]

let () =
  let low n least = 
    let r = results { t0 with a = { a0 with least }; works = works (List.init n (fun _ -> 1, 2021, 3)) } in Iarray.get r.low 0 in
  same "11" [low 99 100; low 100 100; low 0 100; low 0 0; low 99 0] [1; 0; 1; 0; 0];
  let t have = { t0 with a = { a0 with have }; villages = ints [10] } in
  let r = results (t 0) in
  let w = Iarray.get r.watershed_works 0 and v = Iarray.get r.village_works 0 in
  let all = List.init 24 (fun _ -> -1) and five = [-1; -1; -1; -1; -1] and eight = [-1; -1; -1; -1; -1; -1; -1; -1] in
  same "12 no layer" (Iarray.to_list w.cells @ Iarray.to_list v.cells) (all @ all);
  same "12 no layer, totals" [w.total; v.total; Iarray.get r.low 0] [-1; -1; -1];
  same "12 no layer, shares" (Iarray.to_list w.shares @ Iarray.to_list v.shares) (eight @ eight);
  same "12 no layer, numbers" (numbers r.watershed_numbers @ numbers r.village_numbers) (five @ five);
  let r = results (t 1) in let w = Iarray.get r.watershed_works 0 in
  same "12 no work" (w.total :: Iarray.get r.low 0 :: Iarray.to_list w.shares) (0 :: 1 :: eight);
  same "12 no work, cells" (Iarray.to_list w.cells) (List.init 24 (fun _ -> 0));
  same "12 no work, numbers" (numbers r.watershed_numbers) [0; 0; 0; 0; 0]

let () =
  let water noarea unit keep bodies p near =
    let r = results { t0 with a = { a0 with noarea; unit; keep }; bodies = ints bodies; points = points p; near = pairs near } in
    each r.points Fun.id, each r.bodies (fun b -> b.point) in
  let two = [2_000; 30_000] and near = [1, 1; 1, 2] in
  same "13 as 0" (fst (water 0 1 0 two [-1, -1, -1] near)) [1]; same "13 none" (fst (water 1 1 0 two [-1, -1, -1] near)) [0];
  same "14 unit 1" (fst (water 0 1 0 two [-1, 60, 2_000] near)) [1]; same "14 unit 1,000" (fst (water 0 1_000 0 two [-1, 60, 2_000] near)) [2];
  same "15" (fst (water 0 1 0 [10_000; 10_000] [20_000, -1, -1] near)) [1];
  let last keep = water 1 1 keep [10_000; 14_000] [8_000, -1, -1; 10_500, -1, -1; -1, -1, -1] [1, 1; 1, 2; 2, 1; 3, 1] in
  same "16 closest" (fst (last 0) @ snd (last 0)) [1; 1; 1; 2; 0]; same "16 first" (fst (last 1) @ snd (last 1)) [1; 1; 1; 1; 0]

let () =
  let t = { t0 with watersheds = ints [1000; 1000]; villages = ints [1000] } in
  same "17 twice" [status { t with overlaps = overlaps [1, 1, 600; 1, 1, 20] }] [5];
  same "17 order" [status { t with overlaps = overlaps [2, 1, 5; 1, 1, 5] }] [5];
  same "17 literate" [status { t with rows = rows [1, 100, 101, 0, 0] }] [4];
  same "17 SC and ST" [status { t with rows = rows [1, 100, 0, 60, 50] }] [4];
  let r = results t0 in let w = shed r 0 in
  same "18" ([w.main; w.opened; w.doubled] @ counts w.folk @ [w.gaps; (Iarray.get r.watershed_works 0).total]) [0; 10; 0; -1; -1; -1; -1; 0; 0]

(* Beyond the examples: each status, and the first of two failing checks. *)
let () =
  let t = { t0 with villages = ints [10]; bodies = ints [10]; points = points [-1, -1, -1] } in
  same "accepted" [status t] [0];
  let wrong = [
    1, (fun t -> { t with a = { t.a with last_year = 2019 } }); 2, (fun t -> { t with watersheds = ints [0] });
    3, (fun t -> { t with villages = ints [1_000_000_001] }); 4, (fun t -> { t with rows = rows [2, 1, 1, 1, 0] });
    5, (fun t -> { t with overlaps = overlaps [1, 1, 11] }); 6, (fun t -> { t with works = works [1, 2020, 8] });
    7, (fun t -> { t with body_villages = pairs [2, 1] }); 8, (fun t -> { t with near = pairs [1, 2] })] in
  List.iter (fun (s, f) ->
    same (Printf.sprintf "status %d" s) [status (f t)] [s];
    List.iter (fun (s', g) -> if s < s' then same (Printf.sprintf "status %d before %d" s s') [status (f (g t))] [s]) wrong) wrong;
  same "100 years" [status { t0 with a = { a0 with first_year = 1901; last_year = 2000 } }] [0];
  same "101 years" [status { t0 with a = { a0 with first_year = 1900; last_year = 2000 } }] [1];
  let crowd parts = status { t0 with a = { a0 with parts }; villages = ints [10]; rows = rows [1, 10_000_000, 0, 0, 0; 1, 1, 0, 0, 0] } in
  same "too many people" [crowd 0; crowd 1] [0; 4];
  let hidden = status { t0 with a = { a0 with parts = 1 }; villages = ints [10]; rows = rows [1, 10_000_000, 0, 0, 0; 1, 1, 0, 0, 0; 1, -1, 0, 0, 0] } in
  same "no sum to refuse" [hidden] [0];
  same "a work without a layer" [status { t0 with a = { a0 with have = 0 }; works = works [1, 2020, 1] }] [6];
  Printf.printf "%d of %d right\n" (!done_ - !bad) !done_;
  if !bad > 0 then exit 1
