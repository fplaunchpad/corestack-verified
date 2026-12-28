(* Reads the files and writes the answer. Not proved. README.md says what the files look like.

     zones INPUT [NUMBERS INSIDE MAP...]

   INPUT is a text file. For the job "bodies", INSIDE has a byte for each pixel, 0 for a pixel outside the area of interest, and
   each MAP has the codes of a year, a byte for each pixel, the oldest year first. NUMBERS is written: the number of the body of
   each pixel, 4 bytes each with the lowest first, and -1 for no body. The lines go to the standard output. *)

let read name = In_channel.with_open_bin name In_channel.input_all

let write name numbers =
  Out_channel.with_open_bin name (fun out ->
    let size = 1 lsl 16 in
    let part = Bytes.create (4 * size) in
    let n = Iarray.length numbers in
    let rec go from =
      if from < n then begin
        let count = min size (n - from) in
        for i = 0 to count - 1 do Bytes.set_int32_le part (4 * i) (Int32.of_int (Iarray.get numbers (from + i))) done;
        Out_channel.output out part 0 (4 * count);
        go (from + count) end in
    go 0)

let () =
  let input, numbers, inside, maps =
    match Array.to_list Sys.argv with
    | [ _; input ] -> input, None, "", []
    | _ :: input :: numbers :: inside :: maps -> input, Some numbers, read inside, List.map read maps
    | _ -> prerr_endline "zones INPUT [NUMBERS INSIDE MAP...]"; exit 2 in
  let result = (Program.run (read input) inside maps).output in
  List.iter (fun (l : Program_spec.line) ->
    print_endline (String.concat " " (l.name :: List.map Bigint.to_string l.numbers))) result.lines;
  match numbers, result.numbers with Some name, Some a -> write name a | _ -> ()
