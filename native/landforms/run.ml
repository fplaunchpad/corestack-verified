(* Landforms of a map or of many zones of a map. Reading, cutting out and writing are outside the proof.

   run ROWS COLUMNS HEIGHTS ZONES WIDTHS SLOPES WINDOWS RINGS CLIP LIMIT OUT

   HEIGHTS: 32-bit numbers, whole centimetres, row by row from north-west; anything outside -100,000 to
   1,000,000 is missing. ZONES: 32-bit numbers, the zone of each pixel, 0 for none. WIDTHS: a line for each
   row with the width and the height of its pixels on the ground, in whole millimetres. SLOPES: - to
   take them from the heights, or a file with one byte for each pixel: a level from 0 to 4, or 255.
   WINDOWS: - to take all pixels with a zone as one zone, or a file with a line for each zone: number, first row,
   first column, rows, columns. Each zone needs a line, and its window has to hold all of it. Heights and slopes around
   the window are used where the rule needs them. RINGS: 5,10,62,67. CLIP: zone or all, what the rings see. LIMIT: relief,
   or thousandths of a deviation. Writes OUT.classes (bytes, 0 where no zone is), OUT.slopes (bytes),
   OUT.small and OUT.large (64-bit, micrometres), and prints a line for each zone. *)

(* Writes what is left in the buffer before it closes the file, so that a full disk is an error and no cut file is taken for a whole one. *)
module Out_channel = struct
  include Out_channel
  let with_open_bin path f = with_open_bin path (fun ch -> let r = f ch in flush ch; r)
end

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

(* A map of [m] rows and [n] columns. *)
let grid (m : int) (n : int) (f : int -> int -> int) : grid =
  let cell v : cell = if v = -1_000_000_000_000 || (-20_000_000_000 <= v && v <= 20_000_000_000) then v else failwith "number out of range" in
  let line r : line =
    let l = (Iarray.init : int -> local_ (int -> cell) -> cell iarray) n (fun i -> cell (f r i)) in
    if Iarray.length l <= 40_000 then l else failwith "row too long" in
  let g = (Iarray.init : int -> local_ (int -> line) -> line iarray) m line in
  if Iarray.length g <= 40_000 then g else failwith "too many rows"

type one = { found : outcome; slope_map : grid; forms : Zone.rows }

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
    Array.iter (fun (a, b) -> if a <= 0 || b <= 0 then failwith (widths ^ ": a width and a height are above 0")) survey;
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
    (match given with None -> () | Some b -> String.iter (fun c -> if c > '\004' && c <> '\255' then failwith (slopes ^ ": a level is from 0 to 4, or 255")) b);
    let there = Hashtbl.create 200 in
    for i = 0 to h * w - 1 do let z = i32 zs i in
      if z <> 0 then begin let z = if windows = "-" then -1 else z in
        Hashtbl.replace there z (1 + Option.value ~default:0 (Hashtbl.find_opt there z)) end done;
    let is_in z v = if z = -1 then v <> 0 else v = z in
    List.iter (fun (z, r0, c0, m, n) ->
      let held = ref 0 in
      for r = r0 to r0 + m - 1 do for c = c0 to c0 + n - 1 do if is_in z (i32 zs (r * w + c)) then incr held done done;
      if !held <> Option.value ~default:0 (Hashtbl.find_opt there z) then failwith (sprintf "zone %d: its window does not hold all of it" z);
      Hashtbl.remove there z) todo;
    Hashtbl.iter (fun z _ -> failwith (sprintf "zone %d: it has no window" z)) there;
    (* how far a pixel looks: to its neighbours for the slope, and without clip along the rings *)
    let margin = max (if given = None then 1 else 0) (if clip then 0 else max radii.(1) radii.(3)) in
    List.iter (fun (z, r0, c0, m, n) ->
      let r1 = min h (r0 + m + margin) and c1 = min w (c0 + n + margin) in
      let r0 = max 0 (r0 - margin) and c0 = max 0 (c0 - margin) in
      let m = r1 - r0 and n = c1 - c0 in
      let of_map f : grid = grid m n (fun r c -> f ((r0 + r) * w + c0 + c)) in
      let raise_ v = if -20_000_000_000 <= v && v <= 20_000_000_000 then v else none () in
      let ground : grid = of_map (fun i -> raise_ (i32 hs i)) in
      let area : grid = of_map (fun i -> let v = i32 zs i in if is_in z v then 1 else 0) in
      let column f = Iarray.of_list (List.init m (fun r -> f survey.(r0 + r))) in
      let { found; slope_map; forms } = match given with
        | None ->
          let l = { ground; area; east = column fst; south = column snd } in
          let a = from_elevation rule l in
          if a.found.status = 0 then { found = a.found; slope_map = a.slope_map; forms = Handover.hand_over_from rule l a } else failwith (sprintf "zone %d: a pixel without a size" z)
        | Some b ->
          let slope_map : grid = of_map (fun i -> let v = Char.code b.[i] in if v = 255 then none () else v) in
          let m = { heights = ground; zone = area; slopes = slope_map } in
          let o = landforms rule m in
          if o.status = 0 then { found = o; slope_map; forms = Handover.hand_over rule m o } else failwith (sprintf "zone %d: maps of different shapes" z) in
      let inside = ref 0 in
      for r = 0 to m - 1 do for c = 0 to n - 1 do
        let v = Terrain_zone.value forms r c and i = (r0 + r) * w + c0 + c in
        if v <> 15 then begin incr inside; Bytes.set classes i (Char.chr v);
          let l = Ring.value slope_map r c in if l >= 0 then Bytes.set levels i (Char.chr l);
          Bytes.set_int64_le smalls (8 * i) (Int64.of_int (Ring.value found.small_position r c));
          Bytes.set_int64_le larges (8 * i) (Int64.of_int (Ring.value found.large_position r c)) end done done;
      let sums (s : sums) = String.concat " " (List.map Bigint.to_string [s.n; s.sum; s.squares]) in
      printf "%d %d %d %s %s %s\n" z !inside found.limit_used (sums found.relief) (sums found.small_sums) (sums found.large_sums)) todo;
    let write name b = Out_channel.with_open_bin (out ^ name) (fun oc -> Out_channel.output_bytes oc b) in
    write ".classes" classes; write ".slopes" levels; write ".small" smalls; write ".large" larges
  | _ -> failwith "run ROWS COLUMNS HEIGHTS ZONES WIDTHS SLOPES WINDOWS RINGS CLIP LIMIT OUT"
