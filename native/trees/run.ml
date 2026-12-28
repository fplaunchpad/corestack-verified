(* Reads and writes. Not proved. What is read and written is described in the README.

     trees IN OUT

   Ends with 0; with 2 when the input is refused, and then OUT is not touched; with 3 when a file cannot be read or written or there is no
   memory, or for any other exception; with 1 for other words. *)

(* When nobody reads the error channel, or it is closed, the message is lost and the exit code stays. *)
let say message = try prerr_endline message with _ -> close_out_noerr stderr

let write (m : Answer_spec.made) ch =
  let rec go (p : {p : Program.place | Program.is_place m p} @ unique) = match Program.next m p with
    | Program.Done -> ()
    | Program.Bytes (l, later) -> List.iter (fun v -> output_char ch (Char.chr v)) l; go later in
  go (Program.first m)

(* In this compiler an overflow of the stack goes past a plain [try] and ends the program with 2, the code of a refusal. [with_async_exns] makes
   it an exception like others. *)
let () =
  try Sys.with_async_exns (fun () -> match Sys.argv with
    | [| _; file; out |] ->
      let s = In_channel.with_open_bin file In_channel.input_all in let p = Program.plan s in let a = Program.answer_of s p (Program.space p) in
      (match a with Answer_spec.Made m -> let ch = open_out_bin out in write m ch; close_out ch | Answer_spec.Refused _ -> ());
      List.iter (fun c -> print_char (Char.chr c)) (Program.page_of a); close_out stdout;
      (match a with Answer_spec.Made _ -> () | Answer_spec.Refused _ -> exit 2)
    | _ -> say "trees IN OUT"; exit 1)
  with Sys_error why -> say why; close_out_noerr stdout; exit 3 | Out_of_memory -> say "no memory"; exit 3
    | why -> say (Printexc.to_string why); exit 3
