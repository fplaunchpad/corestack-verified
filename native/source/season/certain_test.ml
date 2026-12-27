(* Compares [Certain.find] with every filling of the gaps, for made-up seasons of 25 weeks. Not proved. The rule of the classes is
   written here once more, in percent. A gap takes one value for each level, and for rain and normal rain none and very much. *)
type week = { rain : int; normal : int }                        (* -1 for a gap *)
type window = { spi : int option; vci : int; mai : int }
let windows = 22 and weeks = 25

let level_v v = if v < 0 then 0 else if v < 4000 then 2 else if v < 6000 then 1 else 0
let level_m v = if v < 0 then 0 else if v <= 5000 then 2 else if v <= 7500 then 1 else 0
let level_s (sown, usual) =
  if sown < 0 || usual <= 0 then 0 else let p = 100. *. float sown /. float usual in if p <= 75. then 2 else if p < 85. then 1 else 0
let class_ onset w (four : week list) d share =
  let there = List.for_all (fun q -> q.rain >= 0 && q.normal >= 0) four in
  let sum f = List.fold_left (fun a q -> a + f q) 0 four in
  let dry = there && List.for_all (fun q -> 2 * q.rain < q.normal) four in
  let scanty = there && sum (fun q -> q.normal) > 0 && 10 * sum (fun q -> q.rain) <= 4 * sum (fun q -> q.normal) in
  let low = match d.spi with Some s -> s < -1500 | None -> false in
  if onset < 0 || w < onset || not (dry || scanty || low) then 0
  else match List.sort compare [level_v d.vci; level_m d.mai; level_s share] with
    | [a; 2; 2] when a >= 1 -> 3 | [_; b; _] when b >= 1 -> 2 | _ -> 1

let extent (v : int) : Drought_spec.extent = if -1 <= v && v <= 100 then v else failwith "extent"
let gap v l = if v < 0 then l else [v]
let shares ((sown, usual) as s) = if sown < 0 || usual <= 0 then [s; 70, 100; 80, 100; 90, 100] else [s]
let fill_window d = List.concat_map (fun spi -> List.concat_map (fun vci -> List.map (fun mai -> { spi; vci; mai }) (gap d.mai [-1; 0; 6000; 9000]))
  (gap d.vci [-1; 0; 5000; 9000])) (match d.spi with None -> [None; Some (-2000); Some 0] | s -> [s])
let rec fill_weeks = function [] -> [[]] | q :: rest ->
  let more = fill_weeks rest in
  List.concat_map (fun rain -> List.concat_map (fun normal -> List.map (fun l -> { rain; normal } :: l) more) (gap q.normal [0; 1_000_000_000]))
    (gap q.rain [0; 1_000_000_000])
(* All classes that the windows from [a] to [b] can have at their worst, over all fillings that they share. *)
let reach onset rain data share a b =
  let a' = max a 0 and b' = min b (windows - 1) in
  let four = List.init (b' - a' + 4) (fun k -> rain.(a' + k)) in
  let all = fill_weeks (Array.to_list rain |> List.filteri (fun k _ -> k >= a' && k < a' + List.length four)) in
  List.sort_uniq compare (List.concat_map (fun s -> List.concat_map (fun l ->
    let l = Array.of_list l in
    let of_window w = List.sort_uniq compare (List.map (fun d -> class_ onset w (List.init 4 (fun k -> l.(w - a' + k))) d s) (fill_window data.(w))) in
    List.fold_left (fun found w -> List.sort_uniq compare (List.concat_map (fun c -> List.map (max c) (of_window w)) found)) [0]
      (List.init (b' - a' + 1) (fun k -> a' + k))) all) (shares share))

let () =
  Random.init 5; let n = if Array.length Sys.argv > 1 then int_of_string Sys.argv.(1) else 1500 in
  let count = Hashtbl.create 9 and wrong = ref 0 in
  let tell k = Hashtbl.replace count k (1 + Option.value ~default:0 (Hashtbl.find_opt count k)) in
  let pick l = List.nth l (Random.int (List.length l)) in
  for _ = 1 to n do
    let holes = pick [0.; 0.; 0.05; 0.3] and dry_gap = pick [0.; 0.; 0.; 0.06] in
    let or_gap p v = if Random.float 1. < p then -1 else v in
    let wet = pick [30; 45; 100] in
    let rain = Array.init weeks (fun _ -> { rain = or_gap dry_gap (Random.int (wet * 20)); normal = or_gap dry_gap (pick [0; 1000; 1000; 1000]) }) in
    let data = Array.init windows (fun _ -> { spi = (if Random.float 1. < holes then None else Some (pick [-1501; -1500; 0; 200]));
      vci = or_gap holes (pick [3999; 4000; 5999; 6000; 0; 10000]); mai = or_gap holes (pick [5000; 5001; 7500; 7501; 0; 100000]) }) in
    let share = pick [-1, 100; 70, -1; -1, -1; 5, 0; 75, 100; 76, 100; 84, 100; 85, 100; 100, 100; 0, 100] and onset = pick [-1; 0; 3; 10; 21; 24] in
    let ints f a = (Iarray.of_array : int array -> int iarray) (Array.map f a) in
    let x : Drought_spec.season = { onset; rain = ints (fun q -> q.rain) rain; normal = ints (fun q -> q.normal) rain;
      spi = ints (fun d -> Option.value ~default:(-1_000_000) d.spi) data; vci = ints (fun d -> d.vci) data; mai = ints (fun d -> d.mai) data;
      sown = extent (fst share); usual = extent (snd share) } in
    let m = Certain.find x in
    let compare_ kind w given sure all =
      if sure <> (all = [given]) then begin incr wrong; Printf.printf "wrong: %s %d\n" kind w end;
      tell (Printf.sprintf "%s, class %d, %s" kind given (if sure then "certain" else "not certain")) in
    if List.length m.windows <> windows || List.length m.weeks <> weeks then incr wrong;
    List.iteri (fun w sure -> compare_ "window" w (Drought_spec.window x w) sure (reach onset rain data share w w)) m.windows;
    List.iteri (fun w sure -> compare_ "week" w (Drought_spec.label x 25 w) sure (reach onset rain data share (w - 3) w)) m.weeks
  done;
  List.iter (fun (k, v) -> Printf.printf "%s: %d\n" k v) (List.sort compare (List.of_seq (Hashtbl.to_seq count)));
  Printf.printf "%d seasons, %d wrong\n" n !wrong; if !wrong > 0 || Hashtbl.length count < 14 then exit 1
