(* Reads IN, asks the proved programs for one piece of the answer after the other, and writes them all to OUT. Not proved.

     farm_water IN OUT          questions of sections 3 to 6, one on each line
     farm_water maps IN OUT     one question of section 2

   It ends with 0; with 2 when the maps are refused, and then the reason is printed and OUT is not touched; with 3 when a file cannot be read or
   written, also for want of room, or when the stack is full or anything else fails; with 1 for other words. A proved function can be as deep as a
   list is long. OUT is opened when the whole answer is there, so a full stack leaves it as it was. *)
let lines s =
  let b = Buffer.create 65536 in
  let rec go (p : {p : Program.place | Program.is_place (Vox_string_view.contents s) p.Program.from} @ unique) = match Program.next s p with
    | Program.Done -> ()
    | Program.Line (t, later) -> List.iter (fun v -> Buffer.add_char b (Char.chr v)) t; go later in
  go (Program.first s); b

(* Nine bytes for each value, of which there are [size_]. *)
let maps s (j : {j : Mosaic.job | Mosaic.is_job (Vox_string_view.contents s) j}) =
  let b = Bytes.create (9 * j.Mosaic.z.Mosaic.size_) in
  let rec put at = function [] -> at | v :: later -> Bytes.set b at (Char.chr v); put (at + 1) later in
  let rec go at (q : {q : Mosaic.spot | Mosaic.is_spot (Vox_string_view.contents s) q.Mosaic.p q.Mosaic.i} @ unique) = match Mosaic.next s j q with
    | Mosaic.Done -> if at <> Bytes.length b then failwith "the answer is not complete"
    | Mosaic.Nine (t, later) -> let at = put at t in go at later in
  go 0 (Mosaic.origin s j); b

let read file = In_channel.with_open_bin file In_channel.input_all
let write out how b = let ch = open_out_bin out in how ch b; close_out ch; print_endline "done"; close_out stdout

(* The message is lost when standard error cannot take it, and the exit code is kept. *)
let say message = try prerr_endline message with _ -> close_out_noerr stderr

(* A pipe that nobody reads is a failure like others, and no signal that ends the program.
   In this compiler a full stack goes past a plain [try] and ends the program with 2. [with_async_exns] makes it an exception like others. *)
let () =
  Sys.Safe.set_signal Sys.sigpipe Sys.Signal_ignore;
  try Sys.with_async_exns (fun () -> match Sys.argv with
    | [| _; file; out |] when file <> "maps" -> let s = read file in write out Buffer.output_buffer (lines s)
    | [| _; "maps"; file; out |] ->
      let s = read file in
      (match Mosaic.judge s with
       | Mosaic.Bad why -> print_endline (string_of_int why); close_out stdout; exit 2
       | Mosaic.Good z -> write out output_bytes (maps s (Mosaic.job_of s z)))
    | _ -> say "farm_water IN OUT, or farm_water maps IN OUT"; exit 1)
  with why -> say (match why with Sys_error said -> said | _ -> Printexc.to_string why); close_out_noerr stdout; exit 3
