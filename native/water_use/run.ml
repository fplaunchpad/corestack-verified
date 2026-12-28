(* Reads the numbers of pixels from standard input and writes the lines of the results. Not proved. The exit code is that of
   [Program.run], or 3 for an exception: then what was written is not all. A full stack goes past a plain
   [try] in this compiler and ends the program with 2; [with_async_exns] makes it an exception like others. *)

(* When nobody reads the error channel, or it is closed, the message is lost and the exit code stays. *)
let say message = try prerr_endline message with _ -> close_out_noerr stderr

let write out (l : Format.line) = output_string out l.name; List.iter (output_byte out) (Program.show l.numbers)
let () =
  exit (match Sys.with_async_exns (fun () ->
      set_binary_mode_in stdin true;
      let bytes = In_channel.input_all stdin in
      let r = Program.run (List.init (String.length bytes) (fun i -> Char.code bytes.[i])) in
      List.iter (List.iter (write stdout)) r.pages; List.iter (write stderr) r.message; flush stdout; r.code)
    with code -> code | exception e -> say ("no answer: " ^ Printexc.to_string e); 3)
