(* Reads IN, asks [Program.next] for one piece after the other, and writes them all to OUT. Not proved.

     farm_crops IN OUT

   It ends with 0; with 3 when a file cannot be read or written, also for want of room, or when the stack is full or anything else fails;
   with 1 for other words. A proved function can be as deep as a list is long. OUT is opened when all pieces are there, so a full stack
   leaves it as it was. A reader of OUT or of the messages that goes away is a failure like others, and not a signal that ends the program. *)
let pieces s =
  let b = Buffer.create 65536 in
  let rec go (p : {p : Program.place | Program.is_place (Vox_string_view.contents s) p}) = match Program.next s p with
    | Program.Done -> ()
    | Program.Piece (t, later) -> List.iter (fun v -> Buffer.add_char b (Char.chr v)) t; go later in
  go (Program.first s); b

(* The message is lost when standard error cannot take it, and the exit code is kept. *)
let say message = try prerr_endline message with _ -> close_out_noerr stderr

(* In this compiler a full stack goes past a plain [try] and ends the program with 2. [with_async_exns] makes it an exception like others.
   Each small collection walks the whole stack, so with a deep stack there should be few of them. *)
let () =
  try Sys.Safe.set_signal Sys.sigpipe Sys.Signal_ignore; Sys.with_async_exns (fun () -> match Sys.argv with
    | [| _; file; out |] ->
      Gc.set { (Gc.get ()) with minor_heap_size = 32 * 1024 * 1024; space_overhead = 200 };
      let s = In_channel.with_open_bin file In_channel.input_all in
      let b = pieces s in
      let ch = open_out_bin out in
      Buffer.output_buffer ch b; close_out ch;
      print_endline "done"; close_out stdout
    | _ -> say "farm_crops IN OUT"; exit 1)
  with why -> say (match why with Sys_error said -> said | _ -> Printexc.to_string why); close_out_noerr stdout; exit 3
