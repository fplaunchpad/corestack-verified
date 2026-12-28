(* Gives the characters of a file to the proved program and writes what it returns. Not proved. *)
let characters path =
  In_channel.with_open_bin path (fun ch ->
    let size = 65_536 in
    let block = Bytes.create size in
    let rec read back =
      let n = input ch block 0 size in
      if n = 0 then back
      else begin
        let l = ref back in
        for i = 0 to n - 1 do l := Char.code (Bytes.get block i) :: !l done;
        read !l
      end in
    read [])

let () =
  match Sys.argv with
  | [| _; path |] ->
    let back = try characters path with Sys_error e -> prerr_endline e; exit 2 in
    let out = Buffer.create 100_000 in
    let word i (w : Program.item) =
      if i > 0 then Buffer.add_char out ' ';
      match w with Name s -> Buffer.add_string out s | Digits l -> List.iter (fun c -> Buffer.add_char out (Char.chr c)) l in
    List.iter (List.iter (fun line -> List.iteri word line; Buffer.add_char out '\n')) (Program.run back).pages;
    print_string (Buffer.contents out)
  | _ -> prerr_endline "expected: run INPUT"; exit 2
