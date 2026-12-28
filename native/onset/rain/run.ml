(* Reads a file, asks the program for its answer, and writes the characters of each line. Not proved.

     onset IN OUT

   Ends with 0; with 2 when the input is refused, and then OUT has the reason; with 3 when a file cannot be read or written or there is no memory, or for
   any other exception; with 1 for other words. *)
(* With the error channel closed or full the words are lost, and the exit code stays. The channel is closed so that OCaml does not try them again at the end. *)
let say message = try prerr_endline message with _ -> close_out_noerr stderr
let () =
  (* An overflow of the stack goes past a plain [try] and ends the program with 2, the code of a refusal. [with_async_exns] makes it an exception like others. *)
  try Sys.with_async_exns (fun () -> match Sys.argv with
    | [| _; file; out |] ->
      let s = In_channel.with_open_bin file In_channel.input_all in
      let p = Program.plan s in
      let l = Program.lines s p (Program.space p) in
      let ch = open_out_bin out in
      List.iter (fun line -> List.iter (fun c -> output_char ch (Char.chr c)) (Program.text_of line)) l;
      close_out ch;
      (match l with [Common_spec.Refused _] -> exit 2 | _ -> ())
    | _ -> say "onset IN OUT"; exit 1)
  with Sys_error why -> say why; exit 3 | Out_of_memory -> say "no memory"; exit 3
    | why -> say (Printexc.to_string why); exit 3
