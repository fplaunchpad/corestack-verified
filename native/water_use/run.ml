(* Reads the numbers of pixels from standard input, and writes a line for each result. Not proved: the bytes, and the
   way from a line of [Format] to its characters. *)
let () =
  set_binary_mode_in stdin true;
  let bytes = In_channel.input_all stdin in
  let text = List.init (String.length bytes) (fun i -> Char.code bytes.[i]) in
  let r = Program.run text in
  let out = Buffer.create 65536 in
  let number v = Buffer.add_char out ' '; List.iter (fun c -> Buffer.add_char out (Char.chr c)) (Digits.write (Bigint.of_int v) []) in
  List.iter (List.iter (fun (l : Format.line) -> Buffer.add_string out l.name; List.iter number l.numbers; Buffer.add_char out '\n')) r.pages;
  print_string (Buffer.contents out);
  if not r.whole then begin
    Printf.eprintf "the input ends or is no pixel after number %d of %d\n" r.stop (Iarray.length r.words);
    exit 2
  end
