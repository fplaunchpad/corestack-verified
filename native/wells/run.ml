(* Not proved: the bytes of the two files as numbers, and what is promised of them here.

   run.exe INPUT RUNOFF    or, for an archive,    run.exe INPUT *)

let stop message = prerr_endline message; exit 2

(* Whole numbers of 64 bits, the low byte first. One beyond [int] becomes the largest or the smallest [int]. *)
let words name : int iarray =
  let s = In_channel.with_open_bin name In_channel.input_all in
  if String.length s mod 8 <> 0 then stop "The input is not made of numbers of 64 bits.";
  Iarray.init (String.length s / 8) (fun k ->
    Int64.to_int (Int64.max (Int64.of_int min_int) (Int64.min (Int64.of_int max_int) (String.get_int64_le s (8 * k)))))

(* The next [n] numbers of 32 bits, the low byte first, and fewer only at the end of the file. *)
let reader channel : (n : Stream.count) -> (p : Stream.Place.t) @ unique -> Stream.taken @ unique = fun n p ->
  let b = Bytes.create (4 * n) in
  let rec fill at = if at = 4 * n then at else match In_channel.input channel b at (4 * n - at) with 0 -> at | k -> fill (at + k) in
  let got = fill 0 in
  if got mod 4 <> 0 then stop "The runoff is not made of numbers of 32 bits.";
  { Stream.row = Iarray.init (got / 4) (fun k -> Int32.to_int (Bytes.get_int32_le b (4 * k))); after = p }

(* {1 Promises}  [numbers ()] are those of RUNOFF. They are only spoken of and never asked for. *)
external numbers : unit -> int iarray @@ total = "%identity"

(* The reader returns, and gives the numbers of the file from its place on. *)
external reads : ((n : Stream.count) -> (p : Stream.Place.t) @ unique -> Stream.taken @ unique)
  -> ((n : Stream.count) -> (p : Stream.Place.t) @ unique -> {t : Stream.taken | Stream.is_part (numbers ()) (Stream.Place.at p) n t.row && Stream.Place.at t.after = Stream.Place.at p + Iarray.length t.row} @ unique) @ total = "%identity"
external start : int -> {p : Stream.Place.t | Stream.Place.at p = 0} @ unique = "%identity"

(* There is memory for the arrays. *)
external returns : ('a : immutable_data). ((n : Program.size) -> (v : 'a) @ immutable total -> {r : 'a iarray | Iarray.length r = n})
  -> ((n : Program.size) -> (v : 'a) @ immutable total -> {r : 'a iarray | Iarray.length r = n}) @ total = "%identity"

let make = { Program.ints = returns (fun n v -> Fill.blank n v); rows = returns (fun n v -> Fill.blank n v); days = returns (fun n v -> Fill.blank n v); years = returns (fun n v -> Fill.blank n v) }

let answer input channel =
  let file = ghost_ (numbers ()) in let next = reads (reader channel) in
  let o = Output.run file (words input) make (fun n p -> next n p) (start 0) in
  List.iter (fun (l : Output.line) -> print_string l.name; List.iter (fun c -> print_char (Char.chr c)) (Output.text l)) (Output.page o)

(* Closing the output writes what is left of it, so that an error of writing gives status 2 as well. *)
let () =
  match
    (match Sys.argv with
     | [| _; input |] -> In_channel.with_open_bin "/dev/null" (answer input)
     | [| _; input; runoff |] -> In_channel.with_open_bin runoff (answer input)
     | _ -> stop "run.exe INPUT [RUNOFF]");
    Out_channel.close stdout
  with () -> () | exception Sys_error message -> stop message
