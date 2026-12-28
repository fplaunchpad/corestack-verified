(* Reads IN, asks [Program.next] for one line after the other, and writes each to OUT. Not proved.

     near IN OUT

   It ends with 0; with 3 when a file cannot be read or written, also for want of room, or when the stack is full or anything else fails;
   with 1 for other words. A proved function can be as deep as a list is long. The stack may take 1 GB; OCAMLRUNPARAM=l=N gives it N words. *)
let write s ch =
  let rec go (p : {p : Program.place | Program.is_place (Vox_string_view.contents s) p.Program.from} @ unique) = match Program.next s p with
    | Program.Done -> ()
    | Program.Line (t, later) -> List.iter (fun v -> output_char ch (Char.chr v)) t; go later in
  go (Program.first s)

(* The message is lost when standard error cannot take it, and the exit code is kept. *)
let say message = try prerr_endline message with _ -> close_out_noerr stderr

(* In this compiler a full stack goes past a plain [try] and ends the program with 2. [with_async_exns] makes it an exception like others. *)
let () =
  try Sys.with_async_exns (fun () -> match Sys.argv with
    | [| _; file; out |] ->
      let s = In_channel.with_open_bin file In_channel.input_all in
      let ch = open_out_bin out in
      write s ch; close_out ch;
      print_endline "done"; close_out stdout
    | _ -> say "near IN OUT"; exit 1)
  with why -> say (match why with Sys_error said -> said | _ -> Printexc.to_string why); close_out_noerr stdout; exit 3
