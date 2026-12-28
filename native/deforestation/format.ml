(* The numbers of the input file, and the lines and numbers that are written. Definition only. *)
open Values
open Risk_spec

(* {1 What is read} *)

(* A file as 32-bit numbers with their signs, in the order in which they stand. [head] has the first 12
   and [parts] the rest in 8 equal parts. [bytes] is the length of the file. *)
type file = { bytes : int; head : column; parts : column list }

(* A 64-bit number is two of 32 bits, the lower half first. The lower half has no sign. *)
let[@def] wide (low : int) (high : int) : Bigint.t =
  Bigint.add (Bigint.mul 4_294_967_296Z (Bigint.of_int high)) (Bigint.of_int (if low < 0 then low + 4_294_967_296 else low))

(* The numbers 0 to 5 of the head: n, the three years, [gap] and [ahead]. *)
let[@def] word (f : file) (k : int) = wide (item f.head (2 * k)) (item f.head (2 * k + 1))

(* A number that is no [int] is far outside the limits of [gap] and [ahead], and so is -1. *)
let[@def] small (v : Bigint.t) = match Bigint.to_int_opt v with Some v -> v | None -> -1

let[@def] maps_of (f : file) : maps option =
  match f.parts with
  | [inside; division; s1; s2; s3; d1; d2; d3] ->
    Some { inside; division; s1; s2; s3; d1; d2; d3; year1 = word f 1; year2 = word f 2; year3 = word f 3; gap = small (word f 4); ahead = small (word f 5) }
  | _ -> None

(* The length for n pixels. A number below 0 counts as no pixel. *)
let[@def] full_length (n : Bigint.t) : Bigint.t = if n < 0Z then 48Z else Bigint.add 48Z (Bigint.mul 32Z n)

(* {1 What is written} *)

(* A line is a name and its numbers. *)
type line = { name : string; numbers : int list }

(* The names of the lines of a stage. *)
type names = { status : string; t : string; table : string; region : string; density : string; rest : string }

let[@def] rec table_lines (name : string) (l : entry list) (later : line list) : line list =
  match l with [] -> later | e :: t -> { name; numbers = [e.cls; e.div; e.losses; e.counted] } :: table_lines name t later

let[@def] rec region_lines (name : string) (l : spot list) (later : line list) : line list =
  match l with [] -> later | p :: t -> { name; numbers = [p.in_class; p.in_division; p.pixels] } :: region_lines name t later

let[@def] rec density_lines (name : string) (l : outcome list) (later : line list) : line list =
  match l with
  | [] -> later
  | o :: t -> { name; numbers = [o.o_class; o.o_division; o.o_origin; o.o_lost; o.o_counted; o.o_density] } :: density_lines name t later

let[@def] stage_lines (names : names) (r : stage_result) (later : line list) : line list =
  { name = names.status; numbers = [match r.answer with No_rate -> 3 | No_room -> 4 | Spread _ -> 0] }
  :: { name = names.t; numbers = [r.total] }
  :: table_lines names.table r.fitted (region_lines names.region r.asked (
    match r.answer with
    | No_rate | No_room -> later
    | Spread p -> density_lines names.density p.outcomes ({ name = names.rest; numbers = [p.rest] } :: later)))

let[@def] lines (r : result) : line list =
  match r with
  | Bad_input -> [{ name = "status"; numbers = [1] }]
  | No_loss -> [{ name = "status"; numbers = [2] }]
  | Risk w ->
    let test = { status = "test.status"; t = "test.T"; table = "test.table"; region = "test.region"; density = "test.density"; rest = "test.rest" } in
    let application = { status = "application.status"; t = "application.T"; table = "application.table"; region = "application.region";
      density = "application.density"; rest = "application.rest" } in
    { name = "status"; numbers = [0] } :: { name = "N"; numbers = [w.threshold.far] }
    :: stage_lines test w.test (stage_lines application w.application [])

(* The densities of a stage with status 0. A stage without it has no numbers in the file. *)
let[@def] with_stage (r : stage_result) (later : column list) : column list =
  match r.answer with No_rate | No_room -> later | Spread p -> p.densities :: later

(* The numbers of the densities file, one array after another. *)
let[@def] densities (r : result) : column list =
  match r with Bad_input | No_loss -> [] | Risk w -> with_stage w.test (with_stage w.application [])

(* {1 The whole program} *)

type written = { lines : line list; densities : column list; result : result @@ ghost }

(* [Unread] is for a file whose numbers are not as many as its length says. *)
type output = Too_short | Too_long | Unread | Written of written

let[@def] one_size (m : maps) =
  let n = size m in
  Iarray.length m.division = n && Iarray.length m.s1 = n && Iarray.length m.s2 = n && Iarray.length m.s3 = n
  && Iarray.length m.d1 = n && Iarray.length m.d2 = n && Iarray.length m.d3 = n

let[@def] all_read (f : file) =
  match maps_of f with
  | Some m -> one_size m && full_length (Bigint.of_int (size m)) = full_length (word f 0)
  | None -> false

let[@def] is_output (f : file) (o : output) : bool @ ghost = ghost_ (
  if f.bytes < 48 then o === Too_short
  else if Iarray.length f.head <> 12 then o === Unread
  else if Bigint.of_int f.bytes < full_length (word f 0) then o === Too_short
  else if full_length (word f 0) < Bigint.of_int f.bytes then o === Too_long
  else if not (all_read f) then o === Unread
  else
    match o, maps_of f with
    | Written w, Some m -> is_result m w.result && w.lines === lines w.result && w.densities === densities w.result
    | _ -> false)
