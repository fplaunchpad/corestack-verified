(* What the Vox definitions of terrain_spec.ml give, one line for each question of compare.py. *)
open Terrain_spec
let tie = [|Lowest; Latest; Nothing|] and side = [|Plains; Slopes|]
let numbers a = String.concat ";" (List.map string_of_int (Iarray.to_list a))
let table (t : int list list) : points = Iarray.of_list (List.map Iarray.of_list t)
let split c s = String.split_on_char c s
let ints s = List.map int_of_string (split ' ' s)
(* The first flag is the label's own lead, the second the flag of the program. *)
let whole (f : Terrain_labels.figures) slopes cs =
  let k = f.label in
  Printf.sprintf "%d,%d,%d,%b,%b,%d,%s,%s" k f.gap f.slack (0 <= k && safe slopes f.shares cs k (Iarray.length cs)) f.safe
    f.whole (numbers f.parts) (numbers f.shares)
let () =
  try while true do
    match split '|' (input_line stdin) with
    | ["code"; v] -> (match ints v with
      | [s; t; i; l; a; b; c] -> Printf.printf "%d\n" (code side.(s) tie.(t) (i = 1) l a b c)
      | _ -> failwith "code")
    | "labels" :: rule :: forms :: pixels :: tables ->
      let t, own, empty, least, size = match ints rule with
        | [t; o; e; l; s] -> tie.(t), o = 1, e = 1, l, s | _ -> failwith "rule" in
      let rec group n = function [] -> [] | l -> List.filteri (fun i _ -> i < n) l :: group n (List.filteri (fun i _ -> i >= n) l) in
      let forms = Array.of_list (List.map Array.of_list (group 3 (ints forms))) in
      let pixels = Array.of_list (List.map Array.of_list (group 6 (ints pixels))) in
      let t5, t7, t3, w7, w3 = match List.map (fun s -> List.map ints (split ';' s)) tables with
        | [a; b; c; [d]; [e]] -> table a, table b, table c, Iarray.of_list d, Iarray.of_list e | _ -> failwith "tables" in
      let c = { of_terrain = t5; of_plains = t7; of_slopes = t3; with_plains = w7; with_slopes = w3 } in
      let zone p inside k : Zone.rows = Input.rows (Array.length p) (fun r -> Input.row 1 (fun _ -> p.(r).(inside) = 1) (fun _ -> p.(r).(k))) in
      let map = zone pixels 5 in
      let o = Terrain_labels.terrain_labels { tie = t; own; empty; least } c {
        forms = zone forms 2 0; forms_ground = Input.areas (Array.length forms) (fun r -> forms.(r).(1));
        relief = map 0; a = map 1; b = map 2; c = map 3;
        ground = Input.areas (Array.length pixels) (fun r -> pixels.(r).(4)) } size in
      if o.status <> 0 then failwith "refused";
      print_endline (String.concat "|" [whole o.terrain false t5; whole o.plains false t7; whole o.slopes true t3])
    | _ -> failwith "question"
  done with End_of_file -> ()
