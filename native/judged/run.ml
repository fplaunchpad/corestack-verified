(* Reads and writes. Not proved. What is read and written is described in the README.

     judged IN OUT

   Ends with 0; with 2 when the input is refused, and then OUT is not touched; with 3 when a file cannot be read or written, or for any other
   exception; with 1 for other words. *)

(* When standard error is closed or full, nothing is said. [close_out_noerr] drops the words, as [exit] would try to write them again and end with 2. *)
let say message = try prerr_endline message with _ -> close_out_noerr stderr
let () =
  (* In this compiler an overflow of the stack goes past a plain [try] and ends the program with 2, the code of a refusal. [with_async_exns] makes
     it an exception like others. *)
  try Sys.with_async_exns (fun () -> match Sys.argv with
    | [| _; file; out |] ->
      let s = In_channel.with_open_bin file In_channel.input_all in
      let b = ghost_ (Input.View.contents s) in
      let p = Program.plan s in ghost_ (Program.plan_asks b p);
      let rows = Fill.blank (Program.rows_asked p) 0 in let cells = Fill.blank (Program.cells_asked p) 0 in
      let a = Program.answer_of s p (Program.rooms_of p rows cells) in ghost_ (Program.right_def b a);
      (match a with
       | Program.Refused why -> List.iter (fun c -> print_char (Char.chr c)) (Output_spec.refusal why); close_out stdout; exit 2
       | Program.Made m ->
         ghost_ (Program.is_made_def b m);
         let ch = open_out_bin out in
         let rec numbers (t : {t : Program.spot | Program.is_spot b t} @ unique) = match Program.next_number s (ghost_ b) m t with
           | Program.Done -> () | Program.Bytes (l, later) -> List.iter (fun v -> output_char ch (Char.chr v)) l; numbers later in
         numbers (Program.first_number (ghost_ b)); close_out ch;
         let rec lines (t : {t : Program.told | Program.is_place b t.q} @ unique) = match Program.next_line (ghost_ b) m t with
           | Program.Nothing -> () | Program.Says (l, later) -> List.iter (fun c -> print_char (Char.chr c)) l; lines later in
         lines (Program.first_line (ghost_ b)); close_out stdout)
    | _ -> say "judged IN OUT"; exit 1)
  with why ->
    (* [close_out_noerr], as [exit] would try to write the page again and end with 2 when it fails. *)
    say (match why with Sys_error said -> said | Out_of_memory -> "no memory" | _ -> Printexc.to_string why); close_out_noerr stdout; exit 3
