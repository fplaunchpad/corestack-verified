(* Reads IN, asks the proved program for the answer, and writes it to OUT. Not proved.

     sites IN OUT

   Whether a question is answered or refused, OUT has the answer and the program ends with 0. It ends with 1 for other words, and with 3 when a file
   cannot be read or written, also for want of room, or when the stack is full or anything else fails. OUT is opened when the whole answer is
   there, so that a failure before leaves it as it was. *)
let text o = let b = Buffer.create 1024 in List.iter (fun c -> Buffer.add_char b (Char.chr c)) o; b

(* The first line, and six bytes for each pixel. *)
let map s (j : {j : Aspect_code.job | Aspect_code.is_job (Vox_string_view.contents s) j}) =
  let b = Buffer.create (2 + 6 * j.Aspect_code.n) in
  let add o = List.iter (fun c -> Buffer.add_char b (Char.chr c)) o in
  let tables = Aspect_code.tables_for j (Fill.blank 45_002 0) (Fill.blank 65_538 0) in
  let rec go (q : {q : Aspect_code.place | Aspect_code.is_place j q}) = match Aspect_code.next s j tables q with
    | Aspect_code.Done -> ()
    | Aspect_code.Bytes (f, later) -> add (Program.bytes_of f); go later in
  add (Program.front ()); go (Aspect_code.first s j); b

(* The message is lost when standard error cannot take it, and the exit code is kept. *)
let say message = try prerr_endline message with _ -> close_out_noerr stderr

(* A pipe that nobody reads is a failure like others, and no signal that ends the program.
   In this compiler a full stack goes past a plain [try] and ends the program with 2. [with_async_exns] makes it an exception like others. *)
let () =
  Sys.Safe.set_signal Sys.sigpipe Sys.Signal_ignore;
  try Sys.with_async_exns (fun () -> match Sys.argv with
    | [| _; file; out |] ->
      let s = In_channel.with_open_bin file In_channel.input_all in
      let b = match Program.plan s with Program.Text o -> text o | Program.Map j -> map s j in
      let to_ = open_out_bin out in Buffer.output_buffer to_ b; close_out to_; print_endline "done"; close_out stdout
    | _ -> say "sites IN OUT"; exit 1)
  with why -> say (match why with Sys_error said -> said | _ -> Printexc.to_string why); close_out_noerr stdout; exit 3
