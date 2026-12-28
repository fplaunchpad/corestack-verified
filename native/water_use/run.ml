(* Reads the numbers of pixels from standard input and writes the lines of the results. Not proved. *)
let () =
  set_binary_mode_in stdin true;
  let bytes = In_channel.input_all stdin in
  let r = Program.run (List.init (String.length bytes) (fun i -> Char.code bytes.[i])) in
  List.iter (List.iter (fun (l : Format.line) -> print_string l.name; List.iter (output_byte stdout) (Program.show l.numbers))) r.pages;
  if not r.whole then Printf.eprintf "the input ends or is no pixel after number %d of %d\n" r.stop (Iarray.length r.words);
  exit r.code
