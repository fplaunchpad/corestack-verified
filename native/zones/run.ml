(* Reads the files and writes what the program gives. Not proved. README.md says what the files look like.

     zones INPUT [NUMBERS INSIDE MAP...] *)

let read name = In_channel.with_open_bin name In_channel.input_all
let put out code = Out_channel.output_char out (Char.chr code)

let () =
  let input, numbers, inside, maps =
    match Array.to_list Sys.argv with
    | [ _; input ] -> input, None, "", []
    | _ :: input :: numbers :: inside :: maps -> input, Some numbers, read inside, List.map read maps
    | _ -> prerr_endline "zones INPUT [NUMBERS INSIDE MAP...]"; exit 2 in
  let plan = Program.plan (read input) inside in
  let result = (Program.run inside plan maps (Fill.blank plan.places 0)).output in
  List.iter (fun line -> List.iter (put stdout) (Print.line_text line [])) result.lines;
  Out_channel.close stdout;    (* an error here, or in the flush below, ends the program with 2 *)
  match numbers, result.numbers with
  | Some name, Some a -> Out_channel.with_open_bin name (fun out -> for k = 0 to 4 * Iarray.length a - 1 do put out (Print.file_byte a k) done; Out_channel.flush out)
  | _ -> ()
