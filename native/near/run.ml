(* Reads IN, asks [Program.next] for one line after the other, and writes each to OUT. Not proved.

     near IN OUT

   It ends with 0; with 3 when a file cannot be read or written, also for want of room; with 1 for other words. The stack may grow as
   far as there is memory, since a proved function can be as deep as a list is long. *)
let write s ch =
  let rec go (p : {p : Program.place | Program.is_place (Vox_string_view.contents s) p.Program.from} @ unique) = match Program.next s p with
    | Program.Done -> ()
    | Program.Line (t, later) -> List.iter (fun v -> output_char ch (Char.chr v)) t; go later in
  go (Program.first s)

let () =
  Gc.set { (Gc.get ()) with stack_limit = max_int / 16 };
  try match Sys.argv with
    | [| _; file; out |] ->
      let s = In_channel.with_open_bin file In_channel.input_all in
      let ch = open_out_bin out in
      write s ch; close_out ch;
      print_endline "done"; close_out stdout
    | _ -> prerr_endline "near IN OUT"; exit 1
  with Sys_error why -> prerr_endline why; exit 3
