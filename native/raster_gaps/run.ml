(* Reads IN, asks [Json_program.next] for one line after the other, and writes them all to OUT. Not proved.

     raster_gaps IN OUT

   It ends with 0; with 3 when a file cannot be read or written, also for want of room, or when the stack is full or
   anything else fails; with 1 for other words. When the system has no more memory the runtime of OCaml stops the
   program by a signal. IN and OUT are names of files, also `-`. A proved function can be as deep as a list is long.
   OUT is opened when all lines are there, so a full stack leaves it as it was. *)
let lines s =
  let b = Buffer.create 65536 in
  let rec go (p : {p : Json_program.place | Json_program.is_place (Vox_string_view.contents s) p.Json_program.from} @ unique) = match Json_program.next s p with
    | Json_program.Done -> ()
    | Json_program.Line (t, later) -> List.iter (fun v -> Buffer.add_char b (Char.chr v)) t; go later in
  go (Json_program.first s); b

(* The message is lost when standard error cannot take it, and the exit code is kept. *)
let say message = try prerr_endline message with _ -> close_out_noerr stderr

(* A pipe that nobody reads is a failure like others, and no signal that ends the program. Other signals end it as the system does, never with 0.
   In this compiler a full stack goes past a plain [try] and ends the program with 2. [with_async_exns] makes it an exception like others. *)
let () =
  Sys.Safe.set_signal Sys.sigpipe Sys.Signal_ignore;
  try Sys.with_async_exns (fun () -> match Sys.argv with
    | [| _; file; out |] ->
      let s = In_channel.with_open_bin file In_channel.input_all in
      let b = lines s in
      let ch = open_out_bin out in
      Buffer.output_buffer ch b; close_out ch;
      print_endline "done"; close_out stdout
    | _ -> say "raster_gaps IN OUT"; exit 1)
  with why -> say (match why with Sys_error said -> said | _ -> Printexc.to_string why); close_out_noerr stdout; exit 3
