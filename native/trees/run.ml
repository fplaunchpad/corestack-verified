(* Reads and writes. Not proved. What is read and written is described in the README.

     trees IN OUT

   Ends with 0; with 2 when the input is refused, and then OUT is not touched; with 3 when a file cannot be read or written or there is no
   memory; with 1 for other words. *)
let write (m : Answer_spec.made) ch =
  let rec go (p : {p : Program.place | Program.is_place m p} @ unique) = match Program.next m p with
    | Program.Done -> ()
    | Program.Bytes (l, later) -> List.iter (fun v -> output_char ch (Char.chr v)) l; go later in
  go (Program.first m)

let () =
  try match Sys.argv with
    | [| _; file; out |] ->
      let a = Program.run (In_channel.with_open_bin file In_channel.input_all) in
      (match a with Answer_spec.Made m -> let ch = open_out_bin out in write m ch; close_out ch | Answer_spec.Refused _ -> ());
      List.iter (fun c -> print_char (Char.chr c)) (Program.page_of a); close_out stdout;
      (match a with Answer_spec.Made _ -> () | Answer_spec.Refused _ -> exit 2)
    | _ -> prerr_endline "trees IN OUT"; exit 1
  with Sys_error why -> prerr_endline why; close_out_noerr stdout; exit 3 | Out_of_memory -> prerr_endline "no memory"; exit 3
