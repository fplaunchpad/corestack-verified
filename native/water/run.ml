(* Reads one input from a text file and prints the answer. Not verified. The format is in
   README.md. *)
open Water_spec

let read path = In_channel.with_open_bin path In_channel.input_all

(* Words are separated by blanks and ends of line. *)
let words text =
  let at = ref 0 and size = String.length text in
  let blank c = c = ' ' || c = '\n' || c = '\t' || c = '\r' in
  let word () =
    while !at < size && blank text.[!at] do incr at done;
    let from = !at in
    while !at < size && not (blank text.[!at]) do incr at done;
    String.sub text from (!at - from) in
  word

let parse path : input =
  let word = words (read path) in
  let int () =
    let w = word () in
    let digits = if w <> "" && w.[0] = '-' then String.sub w 1 (String.length w - 1) else w in
    if digits = "" || String.exists (fun c -> c < '0' || c > '9') digits then failwith ("not a whole number: " ^ w);
    match int_of_string_opt w with Some x -> x | None -> failwith ("too large: " ^ w) in
  let expect w = let got = word () in if got <> w then failwith ("expected " ^ w ^ ", found " ^ got) in
  let named w = expect w; int () in
  let size w = let n = named w in if n < 0 then failwith ("a negative number of " ^ w) else n in
  let line n = if n < 0 then failwith "a list of negative length"; let a = Array.make n 0 in for j = 0 to n - 1 do a.(j) <- int () done; Iarray.of_array a in
  let table years n = let a = Array.make years [: :] in
    for y = 0 to years - 1 do a.(y) <- line n done; Iarray.of_array a in
  let years = size "years" in
  let watersheds = size "watersheds" in
  let gaps = named "gaps" in let split = named "split" in
  let base = named "base" in let bare = named "bare" in
  let bodies = size "bodies" in
  let lists = Array.make bodies [: :] in
  for b = 0 to bodies - 1 do lists.(b) <- line (int ()) done;
  let crop name = expect name; table years watersheds in
  let only_kharif = crop "only_kharif" in let only_other = crop "only_other" in
  let double = crop "double" in let triple = crop "triple" in
  let source = match word () with
    | "pixels" ->
      let n = int () in
      if n < 0 then failwith "a negative number of pixels";
      let ground = Array.make n 0 and body = Array.make n 0 and holder = Array.make n 0 in
      let classes = Array.init years (fun _ -> Array.make n 0) in
      for p = 0 to n - 1 do
        ground.(p) <- int (); body.(p) <- int (); holder.(p) <- int ();
        for y = 0 to years - 1 do classes.(y).(p) <- int () done
      done;
      Pixels { ground = Iarray.of_array ground; body = Iarray.of_array body; holder = Iarray.of_array holder;
               classes = Iarray.of_array (Array.map Iarray.of_array classes) }
    | "layer" ->
      let part name = expect name; table years bodies in
      expect "extent"; let given = line bodies in
      expect "total"; let whole = line bodies in
      let area = part "area" in let k = part "k" in let kr = part "kr" in let krz = part "krz" in
      Layer { given; whole; area; k; kr; krz }
    | w -> failwith ("expected pixels or layer, found " ^ w) in
  if word () <> "" then failwith "text after the end";
  { years; watersheds; lists = Iarray.of_array lists; source;
    cropped = { only_kharif; only_other; double; triple }; gaps; split; base; bare }

let print (r : results) =
  let out = Buffer.create 1_000_000 in
  let number v = Buffer.add_char out ' '; Buffer.add_string out (Bigint.to_string v) in
  let three (s : seasons) = number s.kharif; number s.rabi; number s.zaid in
  let areas (a : areas) = number a.extent; List.iter three a.each in
  let start name = Buffer.add_string out name and stop () = Buffer.add_char out '\n' in
  List.iteri (fun j (b : body_result) ->
    start (Printf.sprintf "body %d %d" (j + 1) b.class_); areas b.areas; List.iter three b.shares; stop ()) r.bodies;
  List.iteri (fun j (w : shed_result) ->
    start (Printf.sprintf "watershed %d" (j + 1)); areas w.water; three w.of_water; three w.of_crops;
    number w.mean_kharif; number w.mean_rabi; number w.rabi_ratio; stop ()) r.sheds;
  start "left"; areas r.left_over; stop ();
  print_string (Buffer.contents out)

let () =
  match Sys.argv with
  | [| _; path |] ->
    (match parse path with
     | exception (Failure why | Invalid_argument why) -> prerr_endline ("cannot read the input: " ^ why); exit 2
     | i ->
       if Iarray.length i.lists >= 1_000_000_000_000_000_000 then failwith "too many bodies"
       else match Water_kernel.answer_of i with
         | Water_valid.Refused -> print_endline "refused"
         | Water_valid.Accepted r -> print r)
  | _ -> prerr_endline "expected: water INPUT"; exit 2
