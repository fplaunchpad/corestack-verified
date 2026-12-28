(* Not proved. Gives the characters of standard input to [Program.run] and writes what it returns: a name,
   and a blank and the digits when there is a number. *)

let source = In_channel.input_all (set_binary_mode_in stdin true; stdin)
let size = String.length source
let code i = Char.code (String.get source i)

(* The characters before place [i], and then [later]. *)
let rec codes i later = if i = 0 then later else codes (i - 1) (code (i - 1) :: later)

(* What is wrong with the watershed that begins at word [k], for the message. *)
let why (r : Program.result) =
  let n = Iarray.length r.words in let word i = Iarray.get r.words i in
  let rec lists k count = if count = 0 || k >= n then Ok k else if word k < 0 || word k > size then Error (word k) else lists (k + 1 + word k) (count - 1) in
  let ( let* ) = Result.bind in
  let length =
    let* k = lists (r.stop + 12) 8 in
    let* k = if k >= n then Ok k else if word k < 0 || word k > size then Error (word k) else lists (k + 1) (word k) in
    lists k 4 in
  let rec from i = if i < size && Digits.blank (code i) then from (i + 1) else i in
  let rec past i = if i < size && not (Digits.blank (code i)) then past (i + 1) else i in
  let rec skip i count = if count = 0 then from i else skip (past (from i)) (count - 1) in
  let rec digits i = if i < size && Digits.is_digit (code i) then digits (i + 1) else i in
  match length with
  | Error n -> Printf.sprintf "a list has the length %d" n
  | Ok _ when r.wrong -> let i = skip 0 n in Printf.sprintf "no whole number at byte %d" (digits (if code i = 45 then i + 1 else i))
  | Ok _ -> "the input ends in the middle of a watershed"

let () =
  let r = Program.run (codes size []) in
  let out = Buffer.create 1_000_000 in
  List.iter (List.iter (fun (l : Format.line) ->
    Buffer.add_string out l.name;
    (match l.value with
     | None -> ()
     | Some v -> Buffer.add_char out ' '; List.iter (fun c -> Buffer.add_char out (Char.chr c)) (Digits.write v []));
    Buffer.add_char out '\n')) r.pages;
  print_string (Buffer.contents out);
  if not r.whole then begin flush stdout; Printf.eprintf "watershed %d: %s\n" (List.length r.pages + 1) (why r); exit 2 end
