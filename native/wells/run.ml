(* Not proved: the bytes of the files, the arrays that are made of them, and what is printed.

   run.exe INPUT RUNOFF    or, for an archive,    run.exe INPUT *)

let stop message = prerr_endline message; exit 2

let whole_file name = In_channel.with_open_bin name In_channel.input_all

(* Whole numbers of 64 bits, the low byte first. One beyond [int] becomes the largest or the smallest [int]. *)
let words name : int iarray =
  let s = whole_file name in
  if String.length s mod 8 <> 0 then stop "The input is not made of numbers of 64 bits.";
  Iarray.init (String.length s / 8) (fun k ->
    let v = String.get_int64_le s (8 * k) in
    if Int64.compare v (Int64.of_int max_int) > 0 then max_int else if Int64.compare v (Int64.of_int min_int) < 0 then min_int else Int64.to_int v)

(* Reads [n] numbers of 32 bits: fewer at the end of the file, and [None] if there is not one byte more.
   Every call reads on, and [day] checks that the days are asked for in their order. *)
let reader channel =
  let day = ref 0 and bytes = ref Bytes.empty in
  fun n d ->
    if d <> !day then stop "The days were not read in their order.";
    incr day;
    if Bytes.length !bytes <> 4 * n then bytes := Bytes.create (4 * n);
    let b = !bytes in
    let rec fill at = if at = 4 * n then at else match In_channel.input channel b at (4 * n - at) with 0 -> at | k -> fill (at + k) in
    let got = fill 0 in
    if n > 0 && got = 0 then None
    else if got mod 4 <> 0 then stop "The runoff is not made of numbers of 32 bits."
    else Some (Iarray.init (got / 4) (fun k -> Int32.to_int (Bytes.get_int32_le b (4 * k))))

let no_runoff (_ : int) (_ : int) = None

let print (l : Output.line) =
  print_string l.name; print_char ' '; print_string (string_of_int l.number);
  Iarray.iter (fun v -> print_char ' '; print_string (if v = -1_000_000_000_000 then "M" else string_of_int v)) l.values;
  print_char '\n'

let () =
  match Sys.argv with
  | [| _; input |] -> List.iter print (Output.page (Output.run_on (words input) no_runoff))
  | [| _; input; runoff |] ->
    In_channel.with_open_bin runoff (fun channel -> List.iter print (Output.page (Output.run_on (words input) (reader channel))))
  | _ -> stop "run.exe INPUT [RUNOFF]"
