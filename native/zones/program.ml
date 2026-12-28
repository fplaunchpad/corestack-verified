(* The program, without the reading of files and the printing of lines. *)
open Format_
open Program_spec
open Borrow_iarray

let (zoned @ total) (round : Zone_spec.round) (b : Maps_spec.body) : {z : zoned | zoned_right round b z} =
  let z = (match b with
    | Maps_spec.Body (_, f) -> { body = b; zone = Some (Zone.scales f.y, Zone.zone round f.area) }
    | Maps_spec.Too_wide _ | Maps_spec.Too_large _ -> { body = b; zone = None }) in
  ghost_ (zoned_right_def round b z); z
(* From the last body to the first, so that no long list of waiting calls is there while the zones are worked out. *)
let[@def] rec turned (back : Maps_spec.body list) (l : Maps_spec.body list) : Maps_spec.body list = match back with [] -> l | b :: rest -> turned rest (b :: l)
let rec (turned_twice @ total) (l : Maps_spec.body list) (onto : Maps_spec.body list) : {u : unit | turned (turned l onto) [] === turned onto l} =
  ghost_ (turned_def l onto; turned_def onto l; match l with [] -> () | b :: rest -> turned_twice rest (b :: onto); turned_def (b :: onto) rest)
let rec (zones_onto @ total) (round : Zone_spec.round) (back : Maps_spec.body list) (l : Maps_spec.body list @ ghost) (z : {z : zoned list | all_zoned round l z}) :
    {z : zoned list | all_zoned round (turned back l) z} =
  ghost_ (turned_def back l);
  match back with
  | [] -> z
  | b :: rest -> let y = zoned round b in ghost_ (all_zoned_def round (b :: l) (y :: z)); zones_onto round rest (ghost_ (b :: l)) (y :: z)
let (zones @ total) (round : Zone_spec.round) (l : Maps_spec.body list) : {z : zoned list | all_zoned round l z} =
  ghost_ (turned_twice l []; turned_def [] l; all_zoned_def round [] []);
  zones_onto round (turned l []) (ghost_ []) []

let rec (outlines @ total) (l : outline list) : {r : Outline_spec.answer list | all_answered l r} =
  match l with
  | [] -> ghost_ (all_answered_def [] []); []
  | o :: rest -> let a = Outline.outline o.over_ o.parts o.wanted in let later = outlines rest in ghost_ (all_answered_def l (a :: later)); a :: later

let rec (which @ total) (s : Zone_spec.scales) (c : circle) (r : Bigint.t) (l : Outline_spec.corner list) : {b : bool list | inside_are s c r l b} =
  match l with
  | [] -> ghost_ (inside_are_def s c r [] []); []
  | p :: rest -> let b = Zone_spec.in_zone s c.cx c.cy r c.over_points p.x p.y in let later = which s c r rest in ghost_ (inside_are_def s c r l (b :: later)); b :: later
let (circle @ total) (c : circle) : {r : circled | circle_right c r} =
  let r =
    if not (Outline_spec.centre_in { cx = c.cx; cy = c.cy }) then Centre_out_of_range
    else if not (Outline_spec.area_in c.area) then Area_out_of_range
    else begin let s = Zone.scales c.cy in let z = Zone.zone c.round_ c.area in Circled (s, z, which s c z.radius c.asked) end in
  ghost_ (circle_right_def c r); r

(* {1 The areas of the rows as an array} *)

let rec (listed_put @ total) (l : int list) (a : int iarray) (i : {i : int | listed l a i}) (k : {k : int | k < i}) (v : int) : {u : unit | listed l (Vox_iarray.updated a k v) i} =
  ghost_ (listed_def l a i; listed_def l (Vox_iarray.updated a k v) i; Forest.at_put a k v i; match l with [] -> () | _ :: rest -> listed_put rest a (i + 1) k v)

let[@def] rec backwards_onto (back : int list) (l : int list) : int list = match back with [] -> l | v :: rest -> backwards_onto rest (v :: l)
let rec (size_above @ total) (l : int list) : {u : unit | Bigint.( <= ) 0Z (size l)} = ghost_ (size_def l; match l with [] -> () | _ :: rest -> size_above rest)

let rec (place @ total) (n : int) (back : int list) (l : int list @ ghost) (i : {i : int | Bigint.equal (Bigint.of_int i) (size back)})
    (a : {a : int Owned_array.t | Iarray.length (Owned_array.contents a) = n && i <= n && listed l (Owned_array.contents a) i} @ unique) :
    {r : int Owned_array.t | listed (backwards_onto back l) (Owned_array.contents r) 0} @ unique =
  ghost_ (size_def back; size_above back; backwards_onto_def back l);
  match back with
  | [] -> a
  | v :: rest ->
    ghost_ (size_above rest; let c = Owned_array.contents (borrow_ a) in listed_put l c i (i - 1) v; Forest.at_put c (i - 1) v (i - 1); listed_def (v :: l) (Vox_iarray.updated c (i - 1) v) (i - 1));
    place n rest (ghost_ (v :: l)) (i - 1) (Owned_array.set_int a (i - 1) v)
let rec (twice_back @ total) (l : int list) (onto : int list) : {u : unit | backwards_onto (backwards_onto l onto) [] === backwards_onto onto l && Bigint.equal (size (backwards_onto l onto)) (Bigint.add (size l) (size onto))} =
  ghost_ (backwards_onto_def l onto; backwards_onto_def onto l; size_def l; match l with [] -> () | v :: rest -> twice_back rest (v :: onto); backwards_onto_def (v :: onto) rest; size_def (v :: onto))
(* How many there are. *)
let (count @ total) (l : {l : int list | Bigint.( <= ) (size l) 4_000_000_000_000_000_000Z}) : {n : int | 0 <= n && Bigint.equal (Bigint.of_int n) (size l)} =
  let back = backwards_onto l [] in
  ghost_ (twice_back l []; size_def []; backwards_onto_def [] l; size_above back);
  match Bigint.to_int_opt (size back) with Some n -> n | None -> 0
let (array_of @ total) (l : int list) (n : {n : int | 0 <= n && Bigint.equal (Bigint.of_int n) (size l)}) (room : {room : int iarray | n <= Iarray.length room}) : {a : int iarray | listed l a 0} =
  let back = backwards_onto l [] in
  ghost_ (twice_back l []; size_def []; backwards_onto_def [] l);
  let a = Bodies.blank room n 0 in ghost_ (listed_def [] a n); Owned_array.into_iarray (place n back (ghost_ []) n (Owned_array.of_iarray a))

let[@def] short (h : head) = Bigint.( <= ) (size h.areas) 4_000_000_000_000_000_000Z
let[@def] fits (j : job option) = match j with Some (Bodies h) -> short h | _ -> true
let (head_fits @ total) (l : lines) : {u : unit | match head_of l with Some h -> short h | None -> true} =
  ghost_ (head_of_def l; match head_of l with Some h -> short_def h | None -> ())
let (job_fits @ total) (l : lines) : {u : unit | fits (job_of l)} =
  ghost_ (job_of_def l; fits_def (job_of l); match l with [] -> () | _ :: rest -> head_fits rest)

(* {1 The characters of the file} *)

let[@def] rec from (s : string) (i : int) : Decimal.text @ ghost =
  ghost_ (if 0 <= i && i < Maps_spec.size s then Maps_spec.byte s i :: from s (i + 1) else [])
[@@decreases let i : int = i in if 0 <= i && i < 4_611_686_018_427_387_903 then 4_611_686_018_427_387_903 - i else 0]
let rec (characters @ total) (s : string) (i : {i : int | 0 <= i && i <= Maps_spec.size s}) (l : {l : Decimal.text | l === from s i}) : {l : Decimal.text | l === from s 0} =
  if i = 0 then l else begin ghost_ (from_def s (i - 1)); characters s (i - 1) (Bodies.get s (i - 1) :: l) end
[@@decreases let i : int = i in i]

(* {1 The whole} *)

type output = { answer : answer; lines : Print.line list; numbers : int iarray option }

(* [file] is the input file, and the others are the maps that come with it: which pixels are inside, and one for each year. *)
let[@def] is_output (file : string) (inside : string) (codes : string list) (areas : int iarray) (o : output) : bool @ ghost =
  ghost_ (right (job_of (split (from file 0) [])) areas inside codes o.answer && o.lines === lines_of o.answer
    && o.numbers === (match o.answer with Maps (Bodies_spec.Found b, _) -> Some b.numbers | _ -> None))
type result = { output : output; areas : int iarray @@ ghost }

(* What was read from the file, how many areas of rows stand in it, and how many places [run] needs in [room]: one for each pixel
   and one for each area. *)
type plan = { file : string @@ ghost; job : job option; rows_given : int; places : int }
let[@def] planned (inside : string) (p : plan) : bool @ ghost =
  ghost_ (p.job === job_of (split (from p.file 0) []) && 0 <= p.rows_given && p.rows_given <= p.places && Maps_spec.size inside <= p.places
    && (match p.job with Some (Bodies h) -> Bigint.equal (Bigint.of_int p.rows_given) (size h.areas) | _ -> true))
let (plan @ total) (file : string) (inside : string) : {p : plan | planned inside p && p.file === file && 0 <= p.places} =
  let n = Bodies.length file in
  ghost_ (from_def file n);
  let l = split (characters file n []) [] in
  let job = job_of l in
  ghost_ (job_fits l; fits_def job);
  let rows_given = (match job with Some (Bodies h) -> ghost_ (short_def h); count h.areas | _ -> 0) in
  let pixels = Bodies.length inside in
  let p = { file = ghost_ file; job; rows_given; places = (if rows_given < pixels then pixels else rows_given) } in
  ghost_ (planned_def inside p); p

(* [room] is an array that the caller has made; what stands in it does not matter. *)
let (run @ total) (inside : string) (p : {p : plan | planned inside p}) (codes : string list) (room : {room : int iarray | p.places <= Iarray.length room}) :
    {r : result | is_output p.file inside codes r.areas r.output} =
  ghost_ (planned_def inside p);
  let areas = (match p.job with Some (Bodies h) -> array_of h.areas p.rows_given room | _ -> Bodies.blank room 0 0) in
  let answer = (match p.job with
    | None -> Unreadable
    | Some (Bodies h) ->
      ghost_ (maps_of_def h areas inside codes);
      let r = Bodies.find_bodies (maps_of h areas inside codes) room in
      (match r with Bodies_spec.Found b -> Maps (r, zones h.round b.bodies) | Bodies_spec.Refused _ -> Maps (r, []))
    | Some (Outlines l) -> Shapes (outlines l)
    | Some (Window w) -> Years (Window_spec.window w.first w.last w.partly)
    | Some (Circle c) -> Circle_is (circle c)) in
  let output = { answer; lines = lines_of answer; numbers = (match answer with Maps (Bodies_spec.Found b, _) -> Some b.numbers | _ -> None) } in
  ghost_ (right_def p.job areas inside codes answer; is_output_def p.file inside codes areas output);
  { output; areas = ghost_ areas }
