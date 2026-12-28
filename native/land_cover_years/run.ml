(* Reads and writes. Not verified. What is read and written is described in the README.

     run lines            one line of numbers on standard input for each case, one line of answer for each
     run map IN OUT       a whole map *)
let lines () =
  let room = Buffer.create 256 in
  try
    while true do
      let l = input_line stdin in
      let text = List.init (String.length l) (fun i -> Char.code l.[i]) in
      Buffer.clear room;
      List.iter (fun c -> Buffer.add_char room (Char.chr c)) (Program.line text);
      Buffer.add_char room '\n';
      print_string (Buffer.contents room)
    done
  with End_of_file -> ()

let map file out =
  let s = In_channel.with_open_bin file In_channel.input_all in
  let k = Map.pixels_of s in
  if k < 0 then begin print_endline "refused"; exit 2 end
  else begin
    let n = Map.years s k in
    Out_channel.with_open_bin out (fun ch ->
      let put v = output_char ch (Char.unsafe_chr v) in
      List.iter put (Map.status n);
      Map.each s k (fun p o -> List.iter put o.classes));
    Printf.printf "%d pixels, %d years\n" k n
  end

let () =
  match Sys.argv with
  | [| _; "lines" |] -> lines ()
  | [| _; "map"; file; out |] -> map file out
  | _ -> prerr_endline "run lines | run map IN OUT"; exit 1
