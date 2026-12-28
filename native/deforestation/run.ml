(* Runs the proved calculation on a file of pixels. Not proved: reading, printing and writing.
   The two formats are described in README.md. *)
open Printf
open Risk_spec

let stop message = prerr_endline message; exit 2

(* Any 64-bit number as an int, for a value whose range is checked later. *)
let clamp (x : int64) = if Int64.compare x (-1L) < 0 then -1 else if Int64.compare x 1000L > 0 then 1000 else Int64.to_int x

(* A year that does not fit in 63 bits: the years since the first, cut to -1 and 1000. Only the order
   and the difference are used, and at most 100 years are allowed. *)
let since (first : int64) (y : int64) =
  if Int64.compare y first < 0 then -1
  else let d = Int64.sub y first in if Int64.compare d 0L < 0 then 1000 else clamp d

let fits x = Int64.equal (Int64.of_int (Int64.to_int x)) x

let column ch n : int iarray =
  let size = 65_536 in
  let buffer = Bytes.create (4 * size) in
  (Iarray.init : int -> local_ (int -> int) -> int iarray) n (fun i ->
    let j = i mod size in
    if j = 0 then really_input ch buffer 0 (4 * min size (n - i));
    Int32.to_int (Bytes.get_int32_le buffer (4 * j)))

let read path : maps =
  In_channel.with_open_bin path (fun ch ->
    let length = Int64.to_int (In_channel.length ch) in
    if length < 48 then stop "the file is cut short: it has no 48 bytes for the first six numbers";
    let head = Bytes.create 48 in
    really_input ch head 0 48;
    let word i = Bytes.get_int64_le head (8 * i) in
    let n = word 0 in
    if Int64.compare n 1_000_000_000_000L > 0 then stop "the file is cut short: it does not have that many pixels";
    let n = if Int64.compare n 0L < 0 then 0 else Int64.to_int n in
    if length < 48 + 32 * n then stop (sprintf "the file is cut short: %d bytes and not %d" length (48 + 32 * n));
    if length > 48 + 32 * n then stop (sprintf "the file is too long: %d bytes and not %d" length (48 + 32 * n));
    let years = [word 1; word 2; word 3] in
    let year i = if List.for_all fits years then Int64.to_int (word i) else since (word 1) (word i) in
    let inside = column ch n in
    let division = column ch n in
    let s1 = column ch n in let s2 = column ch n in let s3 = column ch n in
    let d1 = column ch n in let d2 = column ch n in let d3 = column ch n in
    { inside; division; s1; s2; s3; d1; d2; d3; year1 = year 1; year2 = year 2; year3 = year 3; gap = clamp (word 4); ahead = clamp (word 5) })

let write ch (d : int iarray) =
  let size = 65_536 in
  let buffer = Bytes.create (8 * size) in
  let n = Iarray.length d in
  for block = 0 to (n - 1) / size do
    let from = block * size in
    let many = min size (n - from) in
    for j = 0 to many - 1 do Bytes.set_int64_le buffer (8 * j) (Int64.of_int (Values.get d (from + j))) done;
    output ch buffer 0 (8 * many)
  done

let show ch name (r : stage_result) =
  printf "%s.status %d\n" name (match r.answer with No_rate -> 3 | No_room -> 4 | Spread _ -> 0);
  printf "%s.T %d\n" name r.total;
  List.iter (fun (e : entry) -> printf "%s.table %d %d %d %d\n" name e.cls e.div e.losses e.counted) r.fitted;
  List.iter (fun p -> printf "%s.region %d %d %d\n" name p.in_class p.in_division p.pixels) r.asked;
  match r.answer with
  | No_rate | No_room -> ()
  | Spread { outcomes; densities; rest; _ } ->
    List.iter (fun o ->
      printf "%s.density %d %d %d %d %d %d\n" name o.o_class o.o_division o.o_origin o.o_lost o.o_counted o.o_density) outcomes;
    printf "%s.rest %d\n" name rest;
    write ch densities

let () =
  match Sys.argv with
  | [| _; input; output |] ->
    let m = try read input with Sys_error e -> stop e | End_of_file -> stop "the file is cut short" in
    let n = Iarray.length m.inside in
    if not (Iarray.length m.division = n && Iarray.length m.s1 = n && Iarray.length m.s2 = n && Iarray.length m.s3 = n
            && Iarray.length m.d1 = n && Iarray.length m.d2 = n && Iarray.length m.d3 = n) then stop "the columns differ in length"
    else begin
      let r = Risk.risk m in
      (try
        Out_channel.with_open_bin output (fun ch ->
          match r with
          | Bad_input -> printf "status 1\n"
          | No_loss -> printf "status 2\n"
          | Risk w ->
            printf "status 0\nN %d\n" w.threshold.far;
            show ch "test" w.test;
            show ch "application" w.application)
      with Sys_error e -> stop e)
    end
  | _ -> stop "expected: run INPUT OUTPUT"
