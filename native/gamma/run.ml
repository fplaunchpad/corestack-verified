(* bounds: reads "x n p1 .. pn" on each line and prints the bounds. proofs: prints the certificate too, as one line
   that check takes: it says for each line whether [bounded] holds. Not proved. *)
open Gamma_spec

let array l = (Iarray.of_list : int list -> int iarray) l
let words l = List.filter (( <> ) "") (String.split_on_char ' ' l)
let big (s : string) =
  let n = String.length s in let minus = s.[0] = '-' in
  let rec go i v = if i = n then v else go (i + 1) (Bigint.add (Bigint.mul v 10Z) (Bigint.of_int (Char.code s.[i] - 48))) in
  let v = go (if minus then 1 else 0) 0Z in if minus then Bigint.neg v else v

let show_span (s : span) = [ s.low; s.high ]
let rec pairs c = match c with Stop (a, b) -> [ a; b ] | Step (a, b, next) -> a :: b :: pairs next
let show (p : int iarray) x (r : answer) =
  let c = r.proof in
  let chain c = let l = pairs c in string_of_int (List.length l / 2) :: List.map Bigint.to_string l in
  let spans l = List.map Bigint.to_string (List.concat_map show_span l) in
  let past = List.init (Iarray.length p) (fun i -> string_of_int (Iarray.get p i)) in
  String.concat " " ((string_of_int x :: string_of_int (List.length past) :: past) @ [ string_of_int r.g_low; string_of_int r.g_high; Bigint.to_string c.window; string_of_int c.halvings ]
    @ spans [ c.ratio; c.square; c.log; c.shape; c.rate ] @ chain c.odd @ chain c.below @ chain c.above)

let () =
  let left = ref [] in
  let next () = match !left with a :: l -> left := l; a | [] -> failwith "short line" in
  let int () = int_of_string (next ()) in
  let many n f = let rec go n = if n = 0 then [] else let a = f () in a :: go (n - 1) in go n in
  let number () = big (next ()) in
  let span () = let low = number () in let high = number () in { low; high } in
  let chain () =
    let l = many (int ()) span in
    let rec go = function [] -> failwith "empty" | [ (s : span) ] -> Stop (s.low, s.high) | s :: l -> Step (s.low, s.high, go l) in go l in
  try
    while true do
      left := words (input_line stdin);
      let x = int () in let p = array (many (int ()) int) in
      match Sys.argv.(1) with
      | "check" ->
        let g_low = int () in let g_high = int () in let window = number () in let halvings = int () in
        let ratio = span () in let square = span () in let log = span () in let shape = span () in let rate = span () in
        let odd = chain () in let below = chain () in let above = chain () in
        print_endline (string_of_bool (bounded p x { g_low; g_high; proof = { window; halvings; ratio; square; odd; log; shape; rate; below; above } }))
      | mode ->
        let r = Gamma.bounds p x in
        print_endline (if mode = "proofs" then show p x r else Printf.sprintf "%d %d" r.g_low r.g_high)
    done
  with End_of_file -> ()
