(* Reads the 12 arguments and the 11 tables from standard input and writes the results. Not
   verified. The README lists the order of the numbers and the names of the results. *)
open Tables
open Results

let text = In_channel.input_all stdin
let at = ref 0

let fail why = prerr_endline ("villages: " ^ why); exit 2

let blank c = c = ' ' || c = '\n' || c = '\t' || c = '\r'

let int () =
  let n = String.length text in
  while !at < n && blank text.[!at] do incr at done;
  let from = !at in
  while !at < n && not (blank text.[!at]) do incr at done;
  if from = !at then fail "the input ends too early";
  match int_of_string_opt (String.sub text from (!at - from)) with
  | Some v -> v
  | None -> fail "this is no whole number"

let table (type a : immutable_data) (line : unit -> a) : a iarray =
  let n = int () in
  if n < 0 || n > String.length text then fail "a table has a wrong length";
  Iarray.of_list (List.init n (fun _ -> line ()))

let pair () = let one = int () in let two = int () in { one; two }

let read () =
  let slack = int () in let parts = int () in let carry = int () in
  let first_year = int () in let last_year = int () in
  let unknown = int () in let shared = int () in let have = int () in let least = int () in
  let unit = int () in let noarea = int () in let keep = int () in
  let a = { slack; parts; carry; first_year; last_year; unknown; shared; have; least; unit; noarea; keep } in
  let watersheds = table int in
  let villages = table int in
  let rows = table (fun () ->
    let r_village = int () in let r_people = int () in let r_literate = int () in let r_sc = int () in let r_st = int () in
    { r_village; r_people; r_literate; r_sc; r_st }) in
  let overlaps = table (fun () ->
    let o_watershed = int () in let o_village = int () in let o_area = int () in { o_watershed; o_village; o_area }) in
  let works = table (fun () ->
    let w_watershed = int () in let w_year = int () in let w_category = int () in { w_watershed; w_year; w_category }) in
  let work_villages = table pair in
  let bodies = table int in
  let body_watersheds = table pair in
  let body_villages = table pair in
  let points = table (fun () ->
    let spread = int () in let capacity = int () in let depth = int () in { spread; capacity; depth }) in
  let near = table pair in
  while !at < String.length text do if blank text.[!at] then incr at else fail "there are numbers after the last table" done;
  { a; watersheds; villages; rows; overlaps; works; work_villages; bodies; body_watersheds; body_villages; points; near }

let out = Buffer.create 1_000_000
let start name = Buffer.add_string out name
let number v = Buffer.add_char out ' '; Buffer.add_string out (string_of_int v)
let stop () = Buffer.add_char out '\n'

(* One number for each thing of a table. *)
let line name a f = start name; Iarray.iter (fun x -> number (f x)) a; stop ()
let lists name a f = start name; Iarray.iter (fun x -> Iarray.iter number (f x)) a; stop ()

let folk side a f =
  line (side ^ "_people") a (fun x -> (f x).people); line (side ^ "_literate") a (fun x -> (f x).literate);
  line (side ^ "_sc") a (fun x -> (f x).sc); line (side ^ "_st") a (fun x -> (f x).st);
  line (side ^ "_literate_share") a (fun x -> (f x).literate_share);
  line (side ^ "_sc_share") a (fun x -> (f x).sc_share); line (side ^ "_st_share") a (fun x -> (f x).st_share)

let works side (a : region iarray) =
  lists (side ^ "_works") a (fun r -> r.cells); line (side ^ "_total") a (fun r -> r.total);
  lists (side ^ "_category_shares") a (fun r -> r.shares)

let numbers side n =
  start (side ^ "_numbers"); List.iter number [n.undated; n.other_years; n.left_out; n.outside; n.counted]; stop ()

let write (r : results) =
  line "main_village" r.watersheds (fun w -> w.main);
  line "open" r.watersheds (fun w -> w.opened); line "double" r.watersheds (fun w -> w.doubled);
  folk "watershed" r.watersheds (fun w -> w.folk);
  line "gaps" r.watersheds (fun w -> w.gaps);
  works "watershed" r.watershed_works;
  line "low" r.low Fun.id;
  line "overlap_share" r.overlap_shares Fun.id;
  line "home" r.villages (fun v -> v.home);
  folk "village" r.villages (fun v -> v.living);
  line "village_both_share" r.villages (fun v -> v.both_share);
  line "rest" r.villages (fun v -> v.rest);
  works "village" r.village_works;
  numbers "watershed" r.watershed_numbers; numbers "village" r.village_numbers;
  line "body_watersheds" r.bodies (fun b -> b.in_watersheds); line "body_villages" r.bodies (fun b -> b.in_villages);
  line "body_point" r.bodies (fun b -> b.point);
  line "point_body" r.points Fun.id

let () =
  let t = read () in
  let from = Sys.time () in
  let o = Whole.run t in
  if Array.length Sys.argv > 1 then Printf.eprintf "calculation %.3f s\n" (Sys.time () -. from);
  (match o with
   | Refused s -> Buffer.add_string out (string_of_int s); stop ()
   | Accepted r -> Buffer.add_string out "0\n"; write r);
  print_string (Buffer.contents out)
