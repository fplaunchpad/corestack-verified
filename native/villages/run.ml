(* Reads whole numbers from standard input and writes the lines of the answer with their names. Not
   proved: the characters of the numbers and the names. [Format] says what the numbers mean. *)
open Format

let names = [|
  "main_village"; "open"; "double"; "watershed_people"; "watershed_literate"; "watershed_sc"; "watershed_st";
  "watershed_literate_share"; "watershed_sc_share"; "watershed_st_share"; "gaps";
  "watershed_works"; "watershed_total"; "watershed_category_shares"; "low"; "overlap_share";
  "home"; "village_people"; "village_literate"; "village_sc"; "village_st";
  "village_literate_share"; "village_sc_share"; "village_st_share"; "village_both_share"; "rest";
  "village_works"; "village_total"; "village_category_shares"; "watershed_numbers"; "village_numbers";
  "body_watersheds"; "body_villages"; "body_point"; "point_body" |]

let fail why = prerr_endline ("villages: " ^ why); exit 2

let text = In_channel.input_all stdin
let blank c = c = ' ' || c = '\n' || c = '\t' || c = '\r'

(* The place after the word that begins at or after [i], and where it begins. *)
let rec skip i = if i < String.length text && blank text.[i] then skip (i + 1) else i
let rec past i = if i < String.length text && not (blank text.[i]) then past (i + 1) else i

(* A minus or nothing, and then digits. *)
let number s =
  let digits = if s.[0] = '-' then 1 else 0 in
  let good = ref (String.length s > digits) in
  String.iteri (fun i c -> if i >= digits && (c < '0' || '9' < c) then good := false) s;
  match if !good then int_of_string_opt s else None with
  | Some v -> v
  | None -> fail "this is no whole number of at most 63 bits"

let words () : words =
  let rec count i n = let i = skip i in if i = String.length text then n else count (past i) (n + 1) in
  let at = ref 0 in
  Iarray.init (count 0 0) (fun _ ->
    let from = skip !at in at := past from; number (String.sub text from (!at - from)))

let () =
  let w = words () in
  let from = Sys.time () in
  match Answer.run w with
  | Too_long -> fail "the input is too long"
  | Malformed -> fail "the numbers are not 12 arguments and 11 tables"
  | Answered a ->
    if Array.length Sys.argv > 1 then Printf.eprintf "calculation %.3f s\n" (Sys.time () -. from);
    let out = Buffer.create 1_000_000 in
    Iarray.iteri (fun line l ->
      if line > 0 then Buffer.add_string out names.(line - 1);
      Iarray.iteri (fun i v -> if line > 0 || i > 0 then Buffer.add_char out ' '; Buffer.add_string out (string_of_int v)) l;
      Buffer.add_char out '\n') a.lines;
    print_string (Buffer.contents out)
