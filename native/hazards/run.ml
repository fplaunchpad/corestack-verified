(* Reads a file, asks [Program.next] for one piece after the other, and writes each. Not proved.

     run answers IN OUT      an answer for each line of IN
     run areas IN OUT        the areas of a map

   It ends with 0; with 3 when a file cannot be read or written, also for want of room; with 1 for other words. *)

(* When nobody reads the error channel, or it is closed, the message is lost and the exit code stays. *)
let say message = try prerr_endline message with _ -> close_out_noerr stderr

let write command s ch =
  let rec go (p : {p : Program.place | Program.is_work (Vox_string_view.contents s) p.Program.work} @ unique) = match Program.next s p with
    | Program.Done -> ()
    | Program.Piece (t, later) -> List.iter (fun v -> output_char ch (Char.chr v)) t; go later in
  go (Program.first command s)

let () =
  try match Sys.argv with
    | [| _; ("answers" | "areas") as word; file; out |] ->
      let s = In_channel.with_open_bin file In_channel.input_all in
      let ch = open_out_bin out in
      write (if word = "areas" then Text_spec.Areas else Text_spec.Answers) s ch; close_out ch;
      print_endline "done"; close_out stdout
    | _ -> say "run answers IN OUT | run areas IN OUT"; exit 1
  with Sys_error why -> say why; exit 3
