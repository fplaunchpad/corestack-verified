(* The input file and the lines that are written. Definition and code are one: the functions are total and run as they stand.
   README.md describes the format for a reader who writes such files. *)
open Decimal

type lines = text list

(* {1 Lines}  A line ends at a line feed, and the last one also at the end of the file. A return at its end is dropped. *)

let[@def] rec backwards (l : text) (onto : text) : text = match l with [] -> onto | c :: rest -> backwards rest (c :: onto)
let[@def] line_of (back : text) : text = match back with 13 :: rest -> backwards rest [] | _ -> backwards back []
(* [back] is what the line has so far, the last character first. *)
let[@def] rec split (l : text) (back : text) : lines =
  match l with [] -> (match back with [] -> [] | _ -> [ line_of back ]) | c :: rest -> if c = 10 then line_of back :: split rest [] else split rest (c :: back)

let[@def] rec same (a : text) (b : text) = match a, b with [], [] -> true | c :: a, d :: b -> c = d && same a b | _ -> false

(* The words of the format. *)
let[@def] w_bodies (u : unit) = [ 98; 111; 100; 105; 101; 115 ] (* bodies *)
let[@def] w_outlines (u : unit) = [ 111; 117; 116; 108; 105; 110; 101; 115 ] (* outlines *)
let[@def] w_window (u : unit) = [ 119; 105; 110; 100; 111; 119 ] (* window *)
let[@def] w_circle (u : unit) = [ 99; 105; 114; 99; 108; 101 ] (* circle *)
let[@def] w_all (u : unit) = [ 97; 108; 108 ] (* all *)
let[@def] w_but_last (u : unit) = [ 98; 117; 116; 95; 108; 97; 115; 116 ] (* but_last *)
let[@def] w_ignore (u : unit) = [ 105; 103; 110; 111; 114; 101 ] (* ignore *)
let[@def] w_strict (u : unit) = [ 115; 116; 114; 105; 99; 116 ] (* strict *)
let[@def] w_none (u : unit) = [ 110; 111; 110; 101 ] (* none *)
let[@def] w_second (u : unit) = [ 115; 101; 99; 111; 110; 100 ] (* second *)
let[@def] w_whole (u : unit) = [ 119; 104; 111; 108; 101 ] (* whole *)
let[@def] w_accept (u : unit) = [ 97; 99; 99; 101; 112; 116 ] (* accept *)
let[@def] w_refuse (u : unit) = [ 114; 101; 102; 117; 115; 101 ] (* refuse *)
let[@def] w_stored (u : unit) = [ 115; 116; 111; 114; 101; 100 ] (* stored *)
let[@def] w_shape (u : unit) = [ 115; 104; 97; 112; 101 ] (* shape *)
let[@def] w_watershed (u : unit) = [ 119; 97; 116; 101; 114; 115; 104; 101; 100 ] (* watershed *)
let[@def] w_body (u : unit) = [ 98; 111; 100; 121 ] (* body *)

(* {1 Reading a part}  What was read and the lines after it, or nothing when the lines are not as they should be. *)

let[@def] years_of (l : text) : Maps_spec.years option = if same l (w_all ()) then Some Maps_spec.All else if same l (w_but_last ()) then Some Maps_spec.But_last else None
let[@def] gap_of (l : text) : Maps_spec.gap option = if same l (w_ignore ()) then Some Maps_spec.Ignore else if same l (w_strict ()) then Some Maps_spec.Strict else None
let[@def] join_of (l : text) : Walk_spec.join option = match whole l with Some n -> if Bigint.equal n 8Z then Some Walk_spec.Corner else if Bigint.equal n 4Z then Some Walk_spec.Side else None | None -> None
let[@def] round_of (l : text) : Zone_spec.round option =
  if same l (w_none ()) then Some Zone_spec.No_round else if same l (w_second ()) then Some Zone_spec.Second else if same l (w_whole ()) then Some Zone_spec.Whole else None
let[@def] partly_of (l : text) : Window_spec.partly option =
  if same l (w_accept ()) then Some Window_spec.Accept else if same l (w_whole ()) then Some Window_spec.Whole else if same l (w_refuse ()) then Some Window_spec.Refuse else None
let[@def] prefer_of (l : text) : Outline_spec.prefer option =
  if same l (w_stored ()) then Some Outline_spec.Stored else if same l (w_shape ()) then Some Outline_spec.Shape else None

(* {2 The maps}  The head, and then the area of a pixel for each row. A number beyond [int] is far outside every range. *)

let[@def] small (v : Bigint.t) : int = match Bigint.to_int_opt v with Some v -> v | None -> -1
let[@def] rec areas_of (l : lines) : int list option =
  match l with [] -> Some [] | a :: rest -> (match whole a, areas_of rest with Some a, Some l -> Some (small a :: l) | _ -> None)
let[@def] rec size (l : int list) : Bigint.t = match l with [] -> 0Z | _ :: rest -> Bigint.add 1Z (size rest)
let[@def] most (a : Bigint.t) (b : Bigint.t) = if Bigint.( < ) a b then b else a

type head = {
  unit_of : Bigint.t; x0 : Bigint.t; y0 : Bigint.t; dx : Bigint.t; dy : Bigint.t; rows : int; cols : int;
  years : Maps_spec.years; gap : Maps_spec.gap; join : Walk_spec.join; least : Bigint.t; round : Zone_spec.round; areas : int list }

let[@def] head_of (l : lines) : head option =
  match l with
  | rows :: cols :: x0 :: y0 :: dx :: dy :: years :: gap :: join :: least :: round :: rest ->
    (match whole rows, whole cols, position x0, position y0, position dx, position dy with
     | Some rows, Some cols, Some x0, Some y0, Some dx, Some dy ->
       (match years_of years, gap_of gap, join_of join, whole least, round_of round, areas_of rest with
        | Some years, Some gap, Some join, Some least, Some round, Some areas ->
          let k = most (most (places x0) (places y0)) (most (places dx) (places dy)) in
          (* No file is as long. *)
          if Bigint.( < ) 4_000_000_000_000_000_000Z (size areas) then None else Some { unit_of = ten k; x0 = over k x0; y0 = over k y0; dx = over k dx; dy = over k dy; rows = small rows; cols = small cols; years; gap; join; least; round; areas }
        | _ -> None)
     | _ -> None)
  | _ -> None

(* {2 The outlines} *)

type point = { px : decimal; py : decimal }
let[@def] rec most_places (l : point list) : Bigint.t = match l with [] -> 0Z | p :: rest -> most (most (places p.px) (places p.py)) (most_places rest)
let[@def] corner_of (k : Bigint.t) (p : point) : Outline_spec.corner = { x = over k p.px; y = over k p.py }
let[@def] rec corners_of (k : Bigint.t) (l : point list) : Outline_spec.ring = match l with [] -> [] | p :: rest -> corner_of k p :: corners_of k rest

type points = { got : point list; left : lines }
let[@def] rec points_of (n : Bigint.t) (l : lines) : points option =
  if Bigint.( <= ) n 0Z then Some { got = []; left = l }
  else match l with
    | x :: y :: rest ->
      (match position x, position y, points_of (Bigint.sub n 1Z) rest with Some px, Some py, Some p -> Some { got = { px; py } :: p.got; left = p.left } | _ -> None)
    | _ -> None

(* An outline is a list of parts, a part a list of rings. [rings] and [parts] still have to come. *)
type raw = point list list list
type outline_read = { raw : raw; next : lines }
(* The rings of one part. *)
type rings_read = { rings : point list list; after_rings : lines }
let[@def] rec rings_of (n : Bigint.t) (l : lines) : rings_read option =
  if Bigint.( <= ) n 0Z then Some { rings = []; after_rings = l }
  else match l with
    | count :: rest ->
      (match whole count with
       | Some c -> (match points_of c rest with
           | Some p -> (match rings_of (Bigint.sub n 1Z) p.left with Some r -> Some { rings = p.got :: r.rings; after_rings = r.after_rings } | None -> None)
           | None -> None)
       | None -> None)
    | [] -> None
[@@decreases if Bigint.( < ) n 0Z then 0Z else n]
let[@def] rec parts_of (n : Bigint.t) (l : lines) : outline_read option =
  if Bigint.( <= ) n 0Z then Some { raw = []; next = l }
  else match l with
    | count :: rest ->
      (match whole count with
       | Some c -> (match rings_of c rest with
           | Some p -> (match parts_of (Bigint.sub n 1Z) p.after_rings with Some r -> Some { raw = p.rings :: r.raw; next = r.next } | None -> None)
           | None -> None)
       | None -> None)
    | [] -> None
[@@decreases if Bigint.( < ) n 0Z then 0Z else n]

let[@def] rec places_rings (l : point list list) : Bigint.t = match l with [] -> 0Z | r :: rest -> most (most_places r) (places_rings rest)
let[@def] rec places_parts (l : raw) : Bigint.t = match l with [] -> 0Z | p :: rest -> most (places_rings p) (places_parts rest)
let[@def] rec rings_over (k : Bigint.t) (l : point list list) : Outline_spec.part = match l with [] -> [] | r :: rest -> corners_of k r :: rings_over k rest
let[@def] rec parts_over (k : Bigint.t) (l : raw) : Outline_spec.part list = match l with [] -> [] | p :: rest -> rings_over k p :: parts_over k rest

type outline = { wanted : Outline_spec.wanted; over_ : Bigint.t; parts : Outline_spec.part list }

(* A stored area is a line that begins with "=" and has its text behind it. Any other line stands for none. *)
let[@def] stored_of (l : text) : Outline_spec.stored =
  match l with 61 :: rest -> (match stored_area rest with Some v -> Outline_spec.Area v | None -> Outline_spec.No_number) | _ -> Outline_spec.No_number

let[@def] rec outlines_of (n : Bigint.t) (l : lines) : outline list option =
  if Bigint.( <= ) n 0Z then (match l with [] -> Some [] | _ -> None)
  else match l with
    | kind :: prefer :: round :: stored :: count :: rest ->
      let wanted = if same kind (w_watershed ()) then Some Outline_spec.Watershed
        else if same kind (w_body ()) then (match prefer_of prefer, round_of round with Some p, Some r -> Some (Outline_spec.Body (p, stored_of stored, r)) | _ -> None) else None in
      (match wanted, whole count with
       | Some wanted, Some c ->
         (match parts_of c rest with
          | Some p ->
            let k = places_parts p.raw in
            (match outlines_of (Bigint.sub n 1Z) p.next with Some later -> Some ({ wanted; over_ = ten k; parts = parts_over k p.raw } :: later) | None -> None)
          | None -> None)
       | _ -> None)
    | _ -> None
[@@decreases if Bigint.( < ) n 0Z then 0Z else n]

(* {2 A window and a circle} *)

(* An end is four lines: the year, the month and the day of the date, and the year in place of it. "none" stands for one that is
   not given, and a date without a year is not given. *)
type given = Absent | Given of Bigint.t | Unreadable
let[@def] given (l : text) : given = if same l (w_none ()) then Absent else match whole l with Some v -> Given v | None -> Unreadable
let[@def] end_of (y : text) (m : text) (d : text) (alone : text) : Window_spec.end_ option =
  match given y, given m, given d, given alone with
  | Given year, Given month, Given day, y -> Some { date = Window_spec.Date { year; month; day }; in_year = (match y with Given y -> Window_spec.Year y | _ -> Window_spec.No_year) }
  | Absent, Absent, Absent, Absent -> Some { date = Window_spec.No_date; in_year = Window_spec.No_year }
  | Absent, Absent, Absent, Given y -> Some { date = Window_spec.No_date; in_year = Window_spec.Year y }
  | _ -> None

type window = { first : Window_spec.end_; last : Window_spec.end_; partly : Window_spec.partly }
(* The centre is in billionths of a degree, and the points are over [over_points]. *)
type circle = { cx : Bigint.t; cy : Bigint.t; area : Bigint.t; round_ : Zone_spec.round; over_points : Bigint.t; asked : Outline_spec.corner list }

type job = Bodies of head | Outlines of outline list | Window of window | Circle of circle

let[@def] job_of (l : lines) : job option =
  match l with
  | [] -> None
  | kind :: rest ->
    if same kind (w_bodies ()) then (match head_of rest with Some h -> Some (Bodies h) | None -> None)
    else if same kind (w_outlines ()) then
      (match rest with n :: rest -> (match whole n with Some n -> (match outlines_of n rest with Some l -> Some (Outlines l) | None -> None) | None -> None) | [] -> None)
    else if same kind (w_window ()) then
      (match rest with
       | [ y; m; d; alone; y'; m'; d'; alone'; partly ] ->
         (match end_of y m d alone, end_of y' m' d' alone', partly_of partly with Some first, Some last, Some partly -> Some (Window { first; last; partly }) | _ -> None)
       | _ -> None)
    else if same kind (w_circle ()) then
      (match rest with
       | x :: y :: a :: round :: n :: rest ->
         (match whole x, whole y, whole a, round_of round, whole n with
          | Some cx, Some cy, Some area, Some round_, Some n ->
            (match points_of n rest with
             | Some { got; left = [] } -> let k = most_places got in Some (Circle { cx; cy; area; round_; over_points = ten k; asked = corners_of k got })
             | _ -> None)
          | _ -> None)
       | _ -> None)
    else None
