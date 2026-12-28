(* Gives the characters of a file to the proved program and writes the characters that it returns. Not proved. *)
let () =
  match Sys.argv with
  | [| _; path |] ->
    let back = String.fold_left (fun l c -> Char.code c :: l) [] (In_channel.with_open_bin path In_channel.input_all) in
    List.iter (fun c -> print_char (Char.chr c)) (Program.run back).written_text;
    Out_channel.close stdout    (* an error here ends the program with 2 *)
  | _ -> failwith "expected: run INPUT"
