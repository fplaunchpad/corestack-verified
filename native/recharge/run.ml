(* Reads IN, asks the proved programs for one piece of the answer after the other, and writes them all to OUT. Not proved.

     recharge IN OUT              questions of sections 2, 3, 4 and 7, one on each line
     recharge potential IN OUT    one question of section 5
     recharge clart IN OUT        one of section 6
     recharge heights IN OUT      one for T from heights, in section 6

   It ends with 0; with 2 when the pixels are refused, and then the reason is printed and OUT is not touched; with 3 when a file cannot be read or
   written, also for want of room, or when the stack is full or anything else fails; with 1 for other words. A proved function can be as deep as a
   list is long. OUT is opened when the whole answer is there, so a full stack leaves it as it was. *)
let lines s =
  let b = Buffer.create 65536 in
  let rec go (p : {p : Program.place | Program.is_place (Vox_string_view.contents s) p.Program.from} @ unique) = match Program.next s p with
    | Program.Done -> ()
    | Program.Line (t, later) -> List.iter (fun v -> Buffer.add_char b (Char.chr v)) t; go later in
  go (Program.first s); b

let full b at = if at <> Bytes.length b then failwith "the answer is not complete"

(* One byte for each pixel. *)
let potentials (s : Potential.accepted) (j : {j : Potential.job | Potential.is_job (Vox_string_view.contents s) j}) =
  let b = Bytes.create j.Potential.n in
  let rec go at (q : {q : Potential.spot | Potential.is_spot (Vox_string_view.contents s) q.Potential.i} @ unique) = match Potential.next s j q with
    | Potential.Done -> full b at
    | Potential.One (v, later) -> Bytes.set b at (Char.chr v); go (at + 1) later in
  go 0 (Potential.origin s j); b
let classes s (j : {j : Clart.job | Clart.is_job (Vox_string_view.contents s) j}) =
  let b = Bytes.create j.Clart.count_ in
  let rec go at (q : {q : Clart.spot | Clart.is_spot (Vox_string_view.contents s) q.Clart.i} @ unique) = match Clart.next s j q with
    | Clart.Done -> full b at
    | Clart.One (v, later) -> Bytes.set b at (Char.chr v); go (at + 1) later in
  go 0 (Clart.origin s j); b
(* 32 bytes for each. *)
let slopes s (z : {z : Heights.sizes | Heights.is_sized (Vox_string_view.contents s) z && Heights.is_full z}) =
  let b = Bytes.create (32 * z.Heights.n) in
  let rec put at = function [] -> at | v :: later -> Bytes.set b at (Char.chr v); put (at + 1) later in
  let rec go at (q : {q : Heights.spot | Heights.is_place z q.Heights.r q.Heights.c q.Heights.p} @ unique) = match Heights.next s z q with
    | Heights.Done -> full b at
    | Heights.Next (l, later) -> let at = put at l in go at later in
  go 0 (Heights.origin s z); b

let read file = In_channel.with_open_bin file In_channel.input_all
let write out how b = let ch = open_out_bin out in how ch b; close_out ch; print_endline "done"; close_out stdout
let refuse why = print_endline (string_of_int why); close_out stdout; exit 2

(* The message is lost when standard error cannot take it, and the exit code is kept. *)
let say message = try prerr_endline message with _ -> close_out_noerr stderr

(* A pipe that nobody reads is a failure like others, and no signal that ends the program.
   In this compiler a full stack goes past a plain [try] and ends the program with 2. [with_async_exns] makes it an exception like others. *)
let () =
  Sys.Safe.set_signal Sys.sigpipe Sys.Signal_ignore;
  try Sys.with_async_exns (fun () -> match Sys.argv with
    | [| _; ("potential" | "clart" | "heights"); _ |] | [| _ |] | [| _; _ |] -> say "recharge IN OUT, or recharge potential, clart or heights IN OUT"; exit 1
    | [| _; file; out |] -> let s = read file in write out Buffer.output_buffer (lines s)
    | [| _; "potential"; file; out |] ->
      let s = read file in
      (match Potential.judge s with Potential.Bad why -> refuse why | Potential.Good n -> write out output_bytes (potentials s (Potential.job_of s n)))
    | [| _; "clart"; file; out |] ->
      let s = read file in
      (match Clart.judge s with Clart.Bad why -> refuse why | Clart.Good n -> write out output_bytes (classes s (Clart.job_of s n)))
    | [| _; "heights"; file; out |] ->
      let s = read file in
      (match Heights.judge s with Heights.Bad why -> refuse why | Heights.Good z -> ghost_ (Heights.full (Vox_string_view.contents s) z); write out output_bytes (slopes s z))
    | _ -> say "recharge IN OUT, or recharge potential, clart or heights IN OUT"; exit 1)
  with why -> say (match why with Sys_error said -> said | _ -> Printexc.to_string why); close_out_noerr stdout; exit 3
