(* Moves maps to other grids. Reading and writing are outside the proof.

   run lists EDGE SOURCE TARGET
   run move EDGE FROM.bin SOURCE OUTLINE.bin TARGET OUT.bin
   run most EDGE CODES FROM.bin SOURCE OUTLINE.bin TARGET OUT.bin
   run windows EDGE FROM.bin SOURCE INDEX.json OUTLINE.bin OUT.bin
   run sheet EDGE FROM.bin SOURCE INDEX.json OUT.bin

   EDGE is first or last: the pixel that has a centre on its line. A grid is six numbers with commas: west,
   north, width and height of a pixel in degrees, columns, rows. A number is whole, a fraction such as
   -1296001/7200, or a decimal one, which stands for the binary number that a file holds for it.

   A map has one byte for each pixel, row by row from the north: 1 to 13, 254 outside and 255 for no
   data. The target is outside where OUTLINE has 254, and nowhere with - for OUTLINE. CODES are the
   codes that count, with commas, and the first wins a tie; 14 stands for no data.

   INDEX.json has the windows of the target grid as `class-areas clip` writes them. OUTLINE.bin has one
   byte for each pixel for each year in the index, of which the first year is read. `sheet` is for soil and
   slope: the source has four bytes for each value, the lowest first, below 0 for a missing one. It writes
   the same for every pixel of the windows, -1 for none.

   `lists` prints the source rows, the cuts of the rows, the source columns and the cuts of the columns. *)
open Printf
open Grid_spec

(* {1 Numbers}  A fraction, as the number above the line and the one below. *)

let big = Bigint.of_int
let rec power n =
  if n = 0 then Bigint.one
  else let h = power (n / 2) in let s = Bigint.mul h h in if n mod 2 = 1 then Bigint.mul s (big 2) else s

let whole s =
  let t = if s <> "" && s.[0] = '-' then String.sub s 1 (String.length s - 1) else s in
  if t = "" || String.length t > 18 || not (String.for_all (fun c -> '0' <= c && c <= '9') t) then failwith (s ^ ": no number");
  int_of_string s

(* A whole number of any length. *)
let long s =
  let negative = s <> "" && s.[0] = '-' in
  let t = if negative then String.sub s 1 (String.length s - 1) else s in
  if t = "" || not (String.for_all (fun c -> '0' <= c && c <= '9') t) then failwith (s ^ ": no number");
  let v = String.fold_left (fun v c -> Bigint.add (Bigint.mul v (big 10)) (big (Char.code c - 48))) Bigint.zero t in
  if negative then Bigint.neg v else v

(* A float is [m * 2^e] for a whole [m] of 53 bits: nothing is rounded. *)
let binary (f : float) =
  if not (Float.is_finite f) then failwith "a number that is not finite";
  let m, e = Float.frexp f in
  let m = int_of_float (Float.ldexp m 53) and e = e - 53 in
  if Float.ldexp (float_of_int m) e <> f then failwith (sprintf "%h: not exact" f);
  if e >= 0 then Bigint.mul (big m) (power e), Bigint.one else big m, power (- e)

let number s =
  match String.split_on_char '/' s with
  | [a; b] -> let b = long b in if Bigint.compare b Bigint.zero <= 0 then failwith (s ^ ": no number") else long a, b
  | [_] when String.exists (fun c -> c = '.' || c = 'e' || c = 'x') s ->
    (match float_of_string_opt s with Some f -> binary f | None -> failwith (s ^ ": no number"))
  | [_] -> long s, Bigint.one
  | _ -> failwith (s ^ ": no number")

let rec common a b = if Bigint.equal b Bigint.zero then a else common b (Bigint.modulo a b)
let multiple a b = Bigint.mul a (Bigint.div b (common a b))

type lattice = { numbers : (Bigint.t * Bigint.t) array; w : int; h : int }
let lattice s =
  match String.split_on_char ',' s with
  | [x; y; dx; dy; w; h] -> { numbers = Array.map number [|x; y; dx; dy|]; w = whole w; h = whole h }
  | _ -> failwith (s ^ ": six numbers expected")

(* The two grids in one unit. From north to south a place is minus the latitude. *)
let two (a : lattice) (b : lattice) : Regrid.grid * Regrid.grid =
  let unit = List.fold_left (fun u l -> Array.fold_left (fun u (_, d) -> multiple u d) u l.numbers) Bigint.one [a; b] in
  let grid l : Regrid.grid =
    let v = Array.map (fun (n, d) -> Bigint.mul n (Bigint.div unit d)) l.numbers in
    { rows = { origin = Bigint.neg v.(1); step = v.(3); size = l.h }; cols = { origin = v.(0); step = v.(2); size = l.w } } in
  grid a, grid b

let edge = function "first" -> First | "last" -> Last | s -> failwith (s ^ ": first or last expected")

(* {1 Maps} *)

let read name bytes =
  let s = In_channel.with_open_bin name In_channel.input_all in
  if String.length s <> bytes then failwith (sprintf "%s has %d bytes and not %d" name (String.length s) bytes);
  s

let codes name (l : lattice) : Zone.rows =
  let s = read name (l.w * l.h) in
  String.iter (fun c -> let v = Char.code c in
    if not (1 <= v && v <= 13 || v >= 254) then failwith (sprintf "%s: %d is no code" name v)) s;
  Input.rows l.h (fun r -> Input.row l.w (fun i -> s.[r * l.w + i] <> '\254') (fun i -> Char.code s.[r * l.w + i]))

let outline name (t : lattice) : Zone.rows =
  if name = "-" then Input.rows t.h (fun _ -> Input.row t.w (fun _ -> true) (fun _ -> 1)) else codes name t

let sheet name (l : lattice) : Regrid.sheet =
  let s = read name (4 * l.w * l.h) in
  let row r : int iarray = Regrid.list l.w (fun i -> Int32.to_int (String.get_int32_le s (4 * (r * l.w + i)))) in
  Iarray.of_list (List.init l.h row)

let save ch (z : Zone.rows) =
  for r = 0 to Iarray.length z - 1 do
    for i = 0 to Regrid.width_of z r - 1 do
      output_char ch (match Regrid.value z r i with 14 -> '\255' | 15 -> '\254' | g -> Char.chr g)
    done
  done

let writing out f = let part = out ^ ".part" in Out_channel.with_open_bin part f; Sys.rename part out
let check what status = if status <> 0 then failwith (sprintf "%s: refused, status %d" what status)

(* {1 Windows} *)

type window = { uid : string; row : int; col : int; width : int; height : int; at : int }

let windows file =
  let get k = function `Assoc l -> List.assoc k l | _ -> failwith file in
  let int k j = match get k j with `Int i -> i | _ -> failwith file and list = function `List l -> l | _ -> failwith file in
  let real j k = match get k j with `Float f -> binary f | `Int i -> big i, Bigint.one | _ -> failwith file in
  let j = (Yojson.Safe.from_file file : Yojson.Safe.t) in
  { numbers = Array.map (real j) [|"x"; "y"; "dx"; "dy"|]; w = int "w" j; h = int "h" j },
  List.length (list (get "years" j)),
  List.map (fun w -> { uid = (match get "uid" w with `String s -> s | _ -> failwith file); row = int "row" w; col = int "col" w;
    width = int "width" w; height = List.length (list (get "ground" w)); at = int "at" w }) (list (get "windows" j))

let part (g : Regrid.grid) (w : window) : Regrid.grid =
  if w.row < 0 || w.col < 0 || w.row + w.height > g.rows.size || w.col + w.width > g.cols.size then
    failwith (w.uid ^ ": the window is not in the grid");
  { rows = Grid_laws.Window.window g.rows w.row w.height; cols = Grid_laws.Window.window g.cols w.col w.width }

(* {1 Commands} *)

let numbers a = String.concat " " (List.map string_of_int (Iarray.to_list a))

let lists e (s : Regrid.grid) (t : Regrid.grid) =
  List.iter (fun ((s : axis), (t : axis)) ->
    if Place.is_good s && Place.is_good t then begin
      print_endline (numbers (Regrid.sources e s t)); print_endline (numbers (Most.cuts e s t))
    end else print_endline "refused\nrefused") [s.rows, t.rows; s.cols, t.cols]

let windowed e from ls index shown out =
  let lt, years, all = windows index in
  let s, t = two ls lt in
  let map : Zone.rows = codes from ls in
  let bytes = read shown (years * List.fold_left (fun n w -> n + w.width * w.height) 0 all) in
  writing out (fun ch ->
    let at = ref 0 in
    List.iter (fun w ->
      if w.at <> !at then failwith (w.uid ^ ": the windows are not in one line");
      at := !at + years * w.width * w.height;
      let seen : Zone.rows = Input.rows w.height (fun r ->
        Input.row w.width (fun i -> bytes.[w.at + r * w.width + i] <> '\254') (fun _ -> 1)) in
      let o = Regrid.regrid e { from = map; source = s; target = part t w; outline = seen } in
      check w.uid o.status; save ch o.map) all)

let sheets e from ls index out =
  let lt, _, all = windows index in
  let s, t = two ls lt in
  let map = sheet from ls in
  writing out (fun ch -> List.iter (fun w ->
    let t : Regrid.grid = part t w in
    let rows : {l : int iarray | placed e s.rows t.rows l} = Regrid.sure_sources e s.rows t.rows in
    let cols : {l : int iarray | placed e s.cols t.cols l} = Regrid.sure_sources e s.cols t.cols in
    let value r i =
      if 0 <= r && r < t.rows.size && 0 <= i && i < t.cols.size then (Regrid.take e s t (-1) map rows cols r i).value
      else failwith w.uid in
    let b = Bytes.create (4 * w.width) in
    for r = 0 to w.height - 1 do
      for i = 0 to w.width - 1 do
        Bytes.set_int32_le b (4 * i) (Int32.of_int (value r i))
      done;
      output_bytes ch b
    done) all)

let () =
  match Sys.argv with
  | [|_; "lists"; e; s; t|] -> let s, t = two (lattice s) (lattice t) in lists (edge e) s t
  | [|_; "move"; e; from; s; shown; t; out|] ->
    let ls = lattice s and lt = lattice t in
    let s, t = two ls lt in
    let map : Zone.rows = codes from ls in let shown : Zone.rows = outline shown lt in
    let o = Regrid.regrid (edge e) { from = map; source = s; target = t; outline = shown } in
    check from o.status; writing out (fun ch -> save ch o.map)
  | [|_; "most"; e; order; from; s; shown; t; out|] ->
    let ls = lattice s and lt = lattice t in
    let s, t = two ls lt in
    let order = Iarray.of_list (List.map whole (String.split_on_char ',' order)) in
    let map : Zone.rows = codes from ls in let shown : Zone.rows = outline shown lt in
    let o = Most.most (edge e) { from = map; source = s; target = t; outline = shown } order in
    check from o.status; writing out (fun ch -> save ch o.map)
  | [|_; "windows"; e; from; s; index; shown; out|] -> windowed (edge e) from (lattice s) index shown out
  | [|_; "sheet"; e; from; s; index; out|] -> sheets (edge e) from (lattice s) index out
  | _ -> prerr_endline "expected lists, move, most, windows or sheet: see the head of run.ml"; exit 2
