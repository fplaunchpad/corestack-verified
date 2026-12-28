(* Files and characters. Not proved. The formats are in the README.

   run HEADER PIXELS       PIXELS is a text of whole numbers
   run -b HEADER PIXELS    PIXELS holds 32-bit numbers with a sign, the lowest byte first *)
let text name : Digits.text =
  let s = In_channel.with_open_bin name In_channel.input_all in
  List.init (String.length s) (fun i -> Char.code s.[i])

let none : Area_spec.grid = Iarray.init 0 (fun _ -> Iarray.init 0 (fun _ -> 0))

(* The rows in the order of the file, or none when its length is not that of the header. *)
let rows name (j : Format.job) : Area_spec.grid =
  In_channel.with_open_bin name (fun ch ->
    let within v most = 1 <= v && v <= most in
    if not (within j.k 20 && within j.h 1_000_000 && within j.d 1_000_000
            && In_channel.length ch = Int64.of_int (4 * (j.k + 1) * j.h * j.d)) then none
    else begin
      let line = Bytes.create (4 * j.d) in
      Iarray.init ((j.k + 1) * j.h) (fun _ ->
        if In_channel.really_input ch line 0 (4 * j.d) = None then failwith "the file is cut short";
        Iarray.init j.d (fun c -> Int32.to_int (Bytes.get_int32_le line (4 * c))))
    end)

let write (sheet : Area_spec.sheet option) (j : Format.job) =
  match sheet with
  | None -> print_string "refused\n"
  | Some s -> for k = 1 to j.w do List.iter (fun c -> print_char (Char.chr c)) (Program.print s k) done

let () =
  Gc.set { (Gc.get ()) with space_overhead = 20 };
  let answer header sheet =
    match (Program.header (text header)).job with
    | Unread -> print_string "refused\n"
    | Read j -> write (sheet j) j in
  match Sys.argv with
  | [| _; "-b"; header; pixels |] -> answer header (fun j -> (Program.run j (rows pixels j)).sheet)
  | [| _; header; pixels |] -> answer header (fun j -> (Program.run_text j (text pixels)).found.sheet)
  | _ -> prerr_endline "run [-b] HEADER PIXELS"; exit 2
