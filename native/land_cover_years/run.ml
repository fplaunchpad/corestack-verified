(* Reads and writes. Not verified. What is read and written is described in the README, and every byte that is
   written comes from [Lines.each] or [Map.write], in their order.

     run lines            standard input to standard output, one line of answer for each line
     run map IN OUT       a whole map

   Ends with 0; with 2 when the map is refused; with 3 when a file cannot be read or written; with 1 for other words. *)
let put ch v = output_char ch (Char.chr v)

let () =
  try match Sys.argv with
    | [| _; "lines" |] ->
      set_binary_mode_in stdin true;
      let _ : int = Lines.each (In_channel.input_all stdin) (ghost_ (fun (j : int) -> j)) (fun j o _ -> List.iter (put stdout) o; j + 1) 0 in flush stdout
    | [| _; "map"; file; out |] ->
      let s = In_channel.with_open_bin file In_channel.input_all in
      let k = Map.pixels_of s in
      if k < 0 then begin print_endline "refused"; exit 2 end
      else begin
        Out_channel.with_open_bin out (fun ch ->
          let _ : int = Map.write s k (ghost_ (fun (i : int) -> i)) (fun _p _t v i -> put ch v; i + 1) 0 in ());
        Printf.printf "%d pixels, %d years\n" k (Map.years s k)
      end
    | _ -> prerr_endline "run lines | run map IN OUT"; exit 1
  with Sys_error why -> prerr_endline why; exit 3
