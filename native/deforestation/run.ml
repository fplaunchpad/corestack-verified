(* Gives the numbers of a file to the proved program and writes what it returns. Not proved: the
   bytes of the numbers, the characters, the messages and the exit code. README.md has the formats. *)

(* Writes what is left in the buffer before it closes the file, so that a full disk is an error and no cut file is taken for a whole one. *)
module Out_channel = struct
  include Out_channel
  let with_open_bin path f = with_open_bin path (fun ch -> let r = f ch in flush ch; r)
end

open Format

let stop message = prerr_endline message; exit 2

(* The next [n] numbers of 32 bits. *)
let column ch n : int iarray =
  let size = 65_536 in
  let buffer = Bytes.create (4 * size) in
  (Iarray.init : int -> local_ (int -> int) -> int iarray) n (fun i ->
    let j = i mod size in
    if j = 0 then really_input ch buffer 0 (4 * min size (n - i));
    Int32.to_int (Bytes.get_int32_le buffer (4 * j)))

let read path : file =
  In_channel.with_open_bin path (fun ch ->
    let bytes = Int64.to_int (In_channel.length ch) in
    let head = column ch (min 12 (bytes / 4)) in
    let rec parts k = if k = 0 then [] else let c = column ch (max 0 (bytes - 48) / 32) in c :: parts (k - 1) in
    { bytes; head; parts = parts 8 })

let write path columns =
  Out_channel.with_open_bin path (fun ch ->
    let size = 65_536 in
    let buffer = Bytes.create (8 * size) in
    List.iter (fun d ->
      let n = Iarray.length d in
      for i = 0 to n - 1 do
        let j = i mod size in
        Bytes.set_int64_le buffer (8 * j) (Int64.of_int (Values.get d i));
        if j = size - 1 || i = n - 1 then output ch buffer 0 (8 * (j + 1))
      done) columns)

let print l =
  let out = Buffer.create 100_000 in
  List.iter (fun (l : line) ->
    Buffer.add_string out l.name;
    List.iter (fun v -> Buffer.add_char out ' '; Buffer.add_string out (string_of_int v)) l.numbers;
    Buffer.add_char out '\n') l;
  print_string (Buffer.contents out)

let () =
  match Sys.argv with
  | [| _; input; output |] ->
    let file = try read input with Sys_error e -> stop e | End_of_file -> stop "the file is cut short" in
    (match Program.run (Program.space ()) file with
     | Too_short -> stop (Printf.sprintf "the file is cut short: it has %d bytes" file.bytes)
     | Too_long -> stop (Printf.sprintf "the file is too long: it has %d bytes" file.bytes)
     | Unread -> stop "the file changed while it was read"
     | Written w -> (try write output w.densities with Sys_error e -> stop e); print w.lines)
  | _ -> stop "expected: run INPUT OUTPUT"
