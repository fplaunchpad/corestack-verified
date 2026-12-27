(* Runs the program on a file of numbers. Not proved.

   run IN OUT   All numbers are 32 bits, little-endian. A list is its length and then its
   items, so a map is a list of rows and a row a list of numbers. IN holds the fields of
   [Spec.input] in their order, as [read] says. OUT holds 1 or 0 for accepted, then nine
   numbers for each pixel, row by row, and four for each site, in the order of the fields of
   [Spec.figures] and [Spec.answer]. *)
open Spec

let () = Gc.set { (Gc.get ()) with space_overhead = 200 }

let data = ref "" and at = ref 0

let int () =
  let v = Int32.to_int (String.get_int32_le !data !at) in
  at := !at + 4; v

let bad what = failwith ("unknown " ^ what)

let list : ('a : value mod separable). (unit -> 'a) -> 'a iarray = fun item ->
  let n = int () in
  if n < 0 then bad "length";
  (Iarray.init : int -> local_ (int -> 'a) -> 'a iarray) n (fun _ -> item ())

let row () : int iarray = list int
let grid () : grid = list row
let grids () : grid iarray = list grid

let test () = let limit = int () in let included = int () = 1 in { limit; included; label = int () }
let table () = let tests : test iarray = list test in { tests; otherwise = int () }
let line () = let code = int () in { code; gives = int () }
let lines () : line iarray = list line
let range () =
  match int () with
  | 0 -> let a = int () in From_to (a, int ())
  | 1 -> Below (int ())
  | 2 -> Above (int ())
  | _ -> bad "range"
let ranges () : range iarray = list range

let profile () =
  match int () with
  | 0 -> let tables : table iarray = list table in
    let lines : line iarray iarray = list lines in Default { tables; lines }
  | 1 -> let ranges : range iarray iarray = list ranges in
    let wanted : int iarray iarray = list row in Own { ranges; wanted }
  | _ -> bad "profile"

let weights () =
  let climate = row () in let topsoil = row () in let subsoil = row () in let rooting = row () in
  let soil = row () in let topography = row () in let ecology = row () in let distances = row () in
  { climate; topsoil; subsoil; rooting; soil; topography; ecology; distances; final = row () }

let choices () =
  let stand_in () = match int () with 0 -> Best | 1 -> Worst | 2 -> No_label | _ -> bad "choice" in
  let missing = stand_in () in
  let unknown = stand_in () in
  let tie = match int () with 0 -> Lowest | 1 -> Latest | 2 -> No_class | _ -> bad "tie" in
  let total = match int () with 0 -> Accept | 1 -> Refuse | _ -> bad "total" in
  let scale = match int () with 0 -> Five | 1 -> Two | 2 -> Wanted | _ -> bad "scale" in
  let other = match int () with 0 -> Leave | 1 -> Count | _ -> bad "other" in
  { missing; unknown; tie; total; scale; other }

let site () =
  let pixels = grid () in
  let mean_aridity = int () in
  { pixels; mean_aridity; mean_aspect = int () }

let read () =
  let inside = grid () in let measured = grids () in let codes = grids () in
  let roads = grid () in let streams = grid () in let years = grids () in
  let areas = row () in let small_areas = row () in
  let profile = profile () in let weights = weights () in let choices = choices () in
  let sites : site iarray = list site in
  if !at <> String.length !data then failwith "the file goes on after the last site";
  { inside; measured; codes; roads; streams; years; areas; small_areas; profile; weights; choices; sites }

let write ch (r : result) =
  let b = Buffer.create (1 lsl 20) in
  let put v = Buffer.add_int32_le b (Int32.of_int v) in
  put (if r.accepted then 1 else 0);
  Iarray.iter (fun (row : figures iarray) ->
    Iarray.iter (fun f ->
      put f.state; put f.suits; put f.land_class; put f.climate_score; put f.soil_score;
      put f.topography_score; put f.ecology_score; put f.distances_score; put f.final_score) row;
    Buffer.output_buffer ch b; Buffer.clear b) r.pixels;
  Iarray.iter (fun a -> put a.suitable; put a.confidence; put a.aridity_name; put a.aspect_name) r.answers;
  Buffer.output_buffer ch b

let () =
  match Sys.argv with
  | [| _; source; target |] ->
    let clock = Unix.gettimeofday in
    let t0 = clock () in
    data := In_channel.with_open_bin source In_channel.input_all;
    let i = read () in
    data := "";
    let t1 = clock () in
    let r = Whole.run i in
    let t2 = clock () in
    Out_channel.with_open_bin target (fun ch -> write ch r);
    Printf.printf "%s: %d by %d pixels, reading %.2f s, calculating %.2f s, writing %.2f s\n"
      (if r.accepted then "accepted" else "refused") (width i) (height i) (t1 -. t0) (t2 -. t1) (clock () -. t2)
  | _ -> failwith "expected IN OUT"
