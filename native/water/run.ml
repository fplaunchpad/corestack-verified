(* Reads one input from a text file and prints the answer. The format is in README.md. This file
   is not proved: it makes words of characters and an input of words, and text of the lines that
   [Water_text.rows] gives. [Water_text.reads] checks the input against the words before anything
   is calculated. *)
open Water_spec
open Water_text

let names = [
  "years", Years_; "watersheds", Watersheds_; "gaps", Gaps_; "split", Split_; "base", Base_; "bare", Bare_;
  "bodies", Bodies_; "only_kharif", Only_kharif; "only_other", Only_other; "double", Double; "triple", Triple;
  "pixels", Pixels_; "layer", Layer_; "extent", Extent_; "total", Total_; "area", Area_; "k", K_; "kr", Kr_; "krz", Krz_ ]

let word_of w =
  match if w.[0] < 'a' then None else List.assoc_opt w names with
  | Some n -> Name n
  | None ->
    let digits = if w.[0] = '-' then String.sub w 1 (String.length w - 1) else w in
    if digits = "" || String.exists (fun c -> c < '0' || c > '9') digits then failwith ("not a whole number or a known word: " ^ w);
    match int_of_string_opt w with Some x -> Number x | None -> failwith ("too large: " ^ w)

(* Words are separated by blanks and ends of line. *)
let words text =
  let blank c = c = ' ' || c = '\n' || c = '\t' || c = '\r' in
  let rec before stop later =
    if stop > 0 && blank text.[stop - 1] then before (stop - 1) later
    else if stop = 0 then later
    else begin
      let from = ref (stop - 1) in
      while !from > 0 && not (blank text.[!from - 1]) do decr from done;
      before !from (word_of (String.sub text !from (stop - !from)) :: later)
    end in
  before (String.length text) []

let parse words : input =
  let left = ref words in
  let word () = match !left with [] -> failwith "the text ends too early" | w :: later -> left := later; w in
  let int () = match word () with Number x -> x | Name _ -> failwith "a word where a number has to be" in
  let expect w = if word () <> Name (List.assoc w names) then failwith ("expected " ^ w) in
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
    | Name Pixels_ ->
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
    | Name Layer_ ->
      let part name = expect name; table years bodies in
      expect "extent"; let given = line bodies in
      expect "total"; let whole = line bodies in
      let area = part "area" in let k = part "k" in let kr = part "kr" in let krz = part "krz" in
      Layer { given; whole; area; k; kr; krz }
    | _ -> failwith "expected pixels or layer" in
  { years; watersheds; lists = Iarray.of_array lists; source;
    cropped = { only_kharif; only_other; double; triple }; gaps; split; base; bare }

let label = function Body -> "body" | Watershed -> "watershed" | Left -> "left" | No_answer -> "refused"

let print rows =
  let out = Buffer.create 1_000_000 in
  List.iter (fun r ->
    Buffer.add_string out (label r.label);
    List.iter (fun v -> Buffer.add_char out ' '; Buffer.add_string out (Bigint.to_string v)) r.numbers;
    Buffer.add_char out '\n') rows;
  print_string (Buffer.contents out)

let () =
  match Sys.argv with
  | [| _; path |] ->
    (match
       let words = words (In_channel.with_open_bin path In_channel.input_all) in
       let i = parse words in
       if not (reads words i) then failwith "the input is not that of the text";
       i
     with
     | exception (Failure why | Invalid_argument why) -> prerr_endline ("cannot read the input: " ^ why); exit 2
     | i ->
       if Iarray.length i.lists >= 1_000_000_000_000_000_000 then failwith "too many bodies"
       else print (rows i (Water_kernel.answer_of i)))
  | _ -> prerr_endline "expected: water INPUT"; exit 2
