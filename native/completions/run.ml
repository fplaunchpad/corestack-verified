(* Reads a job from each line and writes its answer. See [Job]. *)
let () =
  try while true do
    let text = input_line stdin in
    print_endline (try Job.answer text with Job.Bad why -> prerr_endline ("bad line: " ^ why); exit 2)
  done with End_of_file -> ()
