(* Runs the program on a file of numbers. Not proved: files, the bytes of the numbers in
   [Words], and what is printed.

   run IN OUT   All numbers are 32 bits, little-endian. [Format] says what the numbers of IN
   mean, and [Written] what those of OUT mean. *)

(* Writes what is left in the buffer before it closes the file, so that a full disk is an error and no cut file is taken for a whole one. *)
module Out_channel = struct
  include Out_channel
  let with_open_bin path f = with_open_bin path (fun ch -> let r = f ch in flush ch; r)
end

open Spec

let () = Gc.set { (Gc.get ()) with space_overhead = 200 }

let write target (lines : int iarray iarray) =
  Out_channel.with_open_bin target (fun ch ->
    let b = Buffer.create (1 lsl 20) in
    Iarray.iter (fun (line : int iarray) -> Words.add b line; Buffer.output_buffer ch b; Buffer.clear b) lines)

let () =
  match Sys.argv with
  | [| _; source; target |] ->
    let clock = Unix.gettimeofday in
    let t0 = clock () in
    let w = Words.of_bytes (In_channel.with_open_bin source In_channel.input_all) in
    let t1 = clock () in
    (match Program.run w (Program.store w) with
      | None -> failwith "the numbers are not those of an input"
      | Some o ->
        let t2 = clock () in
        write target o.lines;
        Printf.printf "%s: %d by %d pixels, reading %.2f s, calculating %.2f s, writing %.2f s\n"
          (if o.result.accepted then "accepted" else "refused") (width o.input) (height o.input) (t1 -. t0) (t2 -. t1) (clock () -. t2);
        let doubt found text = if found then print_endline ("doubt: " ^ text) in
        doubt o.doubts.areas_differ "a pixel of 30 m is not as large as its nine pixels of 10 m";
        doubt o.doubts.weights_differ "the own profile has other weights inside a theme than the default one";
        doubt o.doubts.map_ends "the area comes within 240 m of the end of the map")
  | _ -> failwith "expected IN OUT"
