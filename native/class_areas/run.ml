(* Files and characters. Not proved. The formats are in the README.

   run HEADER PIXELS       PIXELS is a text of whole numbers
   run -b HEADER PIXELS    PIXELS holds 32-bit numbers with a sign, the lowest byte first

   A file that cannot be read stops it: a message on the error channel, no output, and the exit code 2. *)
let text name : Digits.text =
  let s = In_channel.with_open_bin name In_channel.input_all in
  List.init (String.length s) (fun i -> Char.code s.[i])

let rows name j : Area_spec.grid =
  In_channel.with_open_bin name (fun ch ->
    match Program.plan j (Int64.to_int (In_channel.length ch)) with
    | No_rows -> Program.no_grid
    | Rows (n, d) ->
      let row = Bytes.create (4 * d) in
      Iarray.init n (fun _ ->
        if In_channel.really_input ch row 0 (4 * d) = None then failwith "the file is cut short";
        Iarray.init d (fun c -> Int32.to_int (Bytes.get_int32_le row (4 * c)))))

let rec write output =
  match Program.next output with End -> () | Piece (t, later) -> List.iter (fun c -> print_char (Char.chr c)) t; write later

let () =
  Gc.set { (Gc.get ()) with space_overhead = 20 };
  let answer header sheet = write (match (Program.header (text header)).job with Unread -> Refused | Read j -> Program.answer_of (sheet j)) in
  try match Sys.argv with
    | [| _; "-b"; header; pixels |] -> answer header (fun j -> (Program.run j (rows pixels j)).sheet)
    | [| _; header; pixels |] -> answer header (fun j -> (Program.run_text j (text pixels)).found.sheet)
    | _ -> prerr_endline "run [-b] HEADER PIXELS"; exit 2
  with Sys_error why | Failure why -> prerr_endline ("stopped: " ^ why); exit 2 | Out_of_memory -> prerr_endline "stopped: no memory"; exit 2
