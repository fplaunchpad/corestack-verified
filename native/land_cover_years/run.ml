(* Reads and writes. Not verified. What is read and written is described in the README. Every byte that is written for a
   line or a map comes from [Lines.next] or [Map.next].

     run lines            standard input to standard output, one line of answer for each line
     run map IN OUT       a whole map

   Ends with 0; with 2 when the map is refused; with 3 when a file cannot be read or written or the stack is full; with 1 for other words. *)

(* When nobody reads the error channel, or it is closed, the message is lost and the exit code stays. *)
let say message = try prerr_endline message with _ -> close_out_noerr stderr

let put ch = List.iter (fun v -> output_char ch (Char.chr v))

let lines s =
  let rec go (p : {p : Lines.place | Lines.is_place (Vox_string_view.contents s) p} @ unique) = match Lines.next s p with
    | Lines.Done -> ()
    | Lines.Line (o, later) -> put stdout o; go later in
  go (Lines.first s)

let map s (job : {j : Map.job | Map.is_job (Vox_string_view.contents s) j}) ch =
  let rec go (p : {p : Map.place | Map.is_place (Vox_string_view.contents s) p} @ unique) = match Map.next s job p with
    | Map.Done -> ()
    | Map.Row (row, later) -> put ch row; go later in
  go (Map.first s job)

(* A full stack goes past a plain [try] in this compiler and ends the program with 2. [with_async_exns] makes it an exception like others. *)
let () =
  try Sys.with_async_exns (fun () -> match Sys.argv with
    | [| _; "lines" |] -> set_binary_mode_in stdin true; lines (In_channel.input_all stdin); close_out stdout
    | [| _; "map"; file; out |] ->
      let s = In_channel.with_open_bin file In_channel.input_all in
      (match Map.job s with
       | None -> print_endline "refused"; exit 2
       | Some job ->
         let ch = open_out_bin out in
         map s job ch; close_out ch;
         Printf.printf "%d pixels, %d years\n" job.pixels job.years; close_out stdout)
    | _ -> say "run lines | run map IN OUT"; exit 1)
  with Sys_error why -> say why; close_out_noerr stdout; exit 3
    | Stack_overflow -> say "no stack left"; exit 3
