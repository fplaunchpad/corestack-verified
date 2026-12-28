(* Reads and writes. Not proved. What is read and written is described in the README.

     forest_maps maps|classes|slope IN OUT

   Ends with 0; with 2 when the input is refused, and then OUT is not touched; with 3 when a file cannot be read or written or there is no
   memory, or for any other exception; with 1 for other words. *)
let put ch = List.iter (fun v -> output_char ch (Char.chr v))

let maps s =
  let open Maps_program in
  let p = plan s in let a = answer_of s p (space p) in
  let write = match output_of s p a with
    | Nothing -> None
    | Ready (j, m) -> Some (fun ch ->
      let rec go (q : {q : place | is_place m q} @ unique) = match next s j m q with Done -> () | Bytes (l, later) -> put ch l; go later in go (first s m)) in
  page_of a, write

let classes s =
  let open Classes_program in
  let a = answer_of s in
  let write = match output_of s a with
    | Nothing -> None
    | Ready m -> let n = classes_in s in Some (fun ch ->
      let rec go (q : {q : place | is_place m q} @ unique) = match next s n m q with Done -> () | Bytes (l, later) -> put ch l; go later in go (first s m)) in
  page_of a, write

let slope s =
  let open Slope_program in
  let p = plan s in let a = answer_of s p in
  let write = match output_of s p with
    | Nothing -> None
    | Ready j -> let t = Slope.levels (space p) in Some (fun ch ->
      let rec go (q : {q : place | is_place j q} @ unique) = match next s j t q with Done -> () | Bytes (l, _, later) -> put ch l; go later in go (first s j)) in
  page_of a, write

(* In this compiler an overflow of the stack goes past a plain [try] and ends the program with 2, the code of a refusal. [with_async_exns] makes
   it an exception like others. *)
let () =
  let usage () = prerr_endline "forest_maps maps|classes|slope IN OUT"; exit 1 in
  try Sys.with_async_exns (fun () -> match Sys.argv with
    | [| _; word; file; out |] ->
      let program = (match word with "maps" -> maps | "classes" -> classes | "slope" -> slope | _ -> usage ()) in
      let page, write = program (In_channel.with_open_bin file In_channel.input_all) in
      (match write with Some w -> let ch = open_out_bin out in w ch; close_out ch | None -> ());
      put stdout page; close_out stdout;
      if Option.is_none write then exit 2
    | _ -> usage ())
  with Sys_error why -> prerr_endline why; close_out_noerr stdout; exit 3 | Out_of_memory -> prerr_endline "no memory"; exit 3
    | why -> prerr_endline (Printexc.to_string why); exit 3
