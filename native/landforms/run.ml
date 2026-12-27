(* Landforms of a map or of many zones of a map. Reading, cutting out and writing are outside the proof.

   run ROWS COLUMNS HEIGHTS ZONES WIDTHS SLOPES WINDOWS RINGS CLIP LIMIT OUT

   HEIGHTS: 32-bit numbers, whole centimetres, row by row from north-west; anything outside -100,000 to
   1,000,000 is missing. ZONES: 32-bit numbers, the zone of each pixel, 0 for none. WIDTHS: a line for each
   row with the width and the height of its pixels on the ground, in whole millimetres. SLOPES: - to
   take them from the heights, or a file with one byte for each pixel: a level from 0 to 4, or 255.
   WINDOWS: - to take all pixels with a zone as one zone, or a file with a line for each zone: number, first row,
   first column, rows, columns. RINGS: 5,10,62,67. CLIP: zone or all, what the rings see. LIMIT: relief,
   or thousandths of a deviation. Writes OUT.classes (bytes, 0 where no zone is), OUT.slopes (bytes),
   OUT.small and OUT.large (64-bit, micrometres), and prints a line for each zone. *)
open Printf
open Landforms_spec
open Landforms

let whole name s = match int_of_string_opt s with Some v when string_of_int v = s -> v | _ -> failwith (name ^ ": not a whole number: " ^ s)
let words l = List.filter (( <> ) "") (String.split_on_char ' ' (String.trim l))
let lines f = List.filter (( <> ) "") (In_channel.with_open_bin f In_channel.input_lines)
let bytes f n = let s = In_channel.with_open_bin f In_channel.input_all in if String.length s = n then s else failwith (f ^ ": wrong length")

let radius v : Ring.size = if 0 <= v && v <= 100 then v else failwith "a ring has a radius from 0 to 100"
let annulus a b : annulus =
  let k = { inner = radius a; outer = radius b } in if k.inner < k.outer then k else failwith "the inner radius has to be smaller"

let () =
  match Array.to_list Sys.argv |> List.tl with
  | [rows; columns; heights; zones; widths; slopes; windows; rings; clip; limit; out] ->
    let h = whole "rows" rows and w = whole "columns" columns in
    if h < 0 || w < 0 || h > 40_000 || w > 40_000 then failwith "a map has at most 40,000 rows and columns";
    let hs = bytes heights (4 * h * w) and zs = bytes zones (4 * h * w) in
    let i32 s i = Int32.to_int (String.get_int32_le s (4 * i)) in
    let survey = Array.of_list (List.map (fun l -> match words l with
      | [a; b] -> whole "width" a, whole "height" b | _ -> failwith (widths ^ ": two numbers expected")) (lines widths)) in
    if Array.length survey <> h then failwith (widths ^ ": a line for each row expected");
    let given = if slopes = "-" then None else Some (bytes slopes (h * w)) in
    let radii = Array.of_list (List.map (whole "ring") (String.split_on_char ',' rings)) in
    if Array.length radii <> 4 then failwith "four radii expected";
    let small : annulus = annulus radii.(0) radii.(1) in
    let large : annulus = annulus radii.(2) radii.(3) in
    let clip = match clip with "zone" -> true | "all" -> false | _ -> failwith "zone or all expected" in
    let limit = if limit = "relief" then Relief else
      let k = whole "limit" limit in if 300 <= k && k <= 3000 then Fixed k else failwith "a limit is from 300 to 3000" in
    let rule = { small; large; clip; limit } in
    let todo = if windows = "-" then [-1, 0, 0, h, w] else List.map (fun l -> match List.map (whole windows) (words l) with
      | [z; r; c; m; n] when z > 0 && 0 <= r && 0 <= c && 0 <= m && 0 <= n && r + m <= h && c + n <= w -> z, r, c, m, n
      | _ -> failwith (windows ^ ": " ^ l)) (lines windows) in
    if List.length (List.sort_uniq compare (List.map (fun (z, _, _, _, _) -> z) todo)) <> List.length todo then failwith "a zone is there twice";
    let classes = Bytes.make (h * w) '\000' and levels = Bytes.make (h * w) '\255' in
    let position () = let b = Bytes.create (8 * h * w) in
      for i = 0 to h * w - 1 do Bytes.set_int64_le b (8 * i) (Int64.of_int (none ())) done; b in
    let smalls = position () and larges = position () in
    let there = Hashtbl.create 200 in
    for i = 0 to h * w - 1 do let z = i32 zs i in
      if z <> 0 then begin let z = if windows = "-" then -1 else z in
        Hashtbl.replace there z (1 + Option.value ~default:0 (Hashtbl.find_opt there z)) end done;
    List.iter (fun (z, r0, c0, m, n) ->
      let of_map f : grid = grid m (fun _ -> n) (fun r c -> f ((r0 + r) * w + c0 + c)) in
      let raise_ v = if -20_000_000_000 <= v && v <= 20_000_000_000 then v else none () in
      let ground : grid = of_map (fun i -> raise_ (i32 hs i)) in
      let area : grid = of_map (fun i -> let v = i32 zs i in if (if z = -1 then v <> 0 else v = z) then 1 else 0) in
      let column f = Iarray.of_list (List.init m (fun r -> f survey.(r0 + r))) in
      let found, slope_map = match given with
        | None ->
          let a = from_elevation rule { ground; area; east = column fst; south = column snd } in
          a.found, a.slope_map
        | Some b ->
          let slope_map : grid = of_map (fun i -> let v = Char.code b.[i] in if v = 255 then none () else v) in
          landforms rule { heights = ground; zone = area; slopes = slope_map }, slope_map in
      if found.status <> 0 then failwith (sprintf "zone %d: no answer, status %d" z found.status);
      let handed = Handover.hand_over found.classes in
      if not handed.same then failwith (sprintf "zone %d: the codes differ" z);
      let forms = handed.forms in
      let inside = ref 0 in
      for r = 0 to m - 1 do for c = 0 to n - 1 do
        let v = Terrain_zone.value forms r c and i = (r0 + r) * w + c0 + c in
        if v <> 15 then begin incr inside; Bytes.set classes i (Char.chr v);
          let l = Ring.value slope_map r c in if l >= 0 then Bytes.set levels i (Char.chr l);
          Bytes.set_int64_le smalls (8 * i) (Int64.of_int (Ring.value found.small_position r c));
          Bytes.set_int64_le larges (8 * i) (Int64.of_int (Ring.value found.large_position r c)) end done done;
      if !inside <> Option.value ~default:0 (Hashtbl.find_opt there z) then failwith (sprintf "zone %d: its window does not hold all of it" z);
      let sums (s : sums) = String.concat " " (List.map Bigint.to_string [s.n; s.sum; s.squares]) in
      printf "%d %d %d %s %s %s\n" z !inside found.limit_used (sums found.relief) (sums found.small_sums) (sums found.large_sums)) todo;
    let write name b = Out_channel.with_open_bin (out ^ name) (fun oc -> Out_channel.output_bytes oc b) in
    write ".classes" classes; write ".slopes" levels; write ".small" smalls; write ".large" larges
  | _ -> failwith "run ROWS COLUMNS HEIGHTS ZONES WIDTHS SLOPES WINDOWS RINGS CLIP LIMIT OUT"
