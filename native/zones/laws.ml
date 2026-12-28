(* From what the program returns to the laws of the other files, and to the theorems of lean/Results.lean, which hold for areas of 1
   to 10^15 square centimetres and latitudes of up to 60 degrees. *)
open Bigint
open Program_spec

let[@def] lean_holds (y : t) (a : t) = -60_000_000_000Z <= y && y <= 60_000_000_000Z && 1Z <= a && a <= 1_000_000_000_000_000Z

let[@def] rec nth_zoned (l : zoned list) (k : int) : zoned option =
  match l with [] -> None | z :: rest -> if Stdlib.( = ) k 0 then Some z else if Stdlib.( < ) 0 k then nth_zoned rest (Stdlib.( - ) k 1) else None

(* The lines of the bodies are the bodies of the map in their order, each with the zone of its own centre and area. *)
let rec (zone_of_body @ total) (round : Zone_spec.round) (l : Maps_spec.body list) (z : {z : zoned list | all_zoned round l z}) (k : {k : int | Stdlib.( <= ) 0 k && Stdlib.( < ) k (Body_laws.long l)}) :
    {u : unit | match Figure_laws.nth l k, nth_zoned z k with Some b, Some z -> zoned_right round b z | _ -> false} =
  ghost_ (all_zoned_def round l z; Figure_laws.nth_def l k; nth_zoned_def z k; Body_laws.long_def l;
    match l, z with _ :: l, _ :: z -> if Stdlib.( = ) k 0 then () else zone_of_body round l z (Stdlib.( - ) k 1) | _ -> ())

(* What the program gives for maps: the bodies are right by the laws of body_laws.ml, map_laws.ml and figure_laws.ml, which ask for
   [accepted], and the theorems hold for every zone. *)
let (bodies_given @ total) (h : Format_.head) (areas : int iarray) (inside : string) (codes : string list) (b : Bodies_spec.bodies)
    (z : {z : zoned list | right (Some (Format_.Bodies h)) areas inside codes (Maps (Bodies_spec.Found b, z))}) (k : {k : int | Stdlib.( <= ) 0 k && Stdlib.( < ) k (Body_laws.long b.bodies)}) :
    {u : unit | Body_laws.accepted (maps_of h areas inside codes) b
      && (match nth_zoned z k with
          | Some { body = Maps_spec.Body (_, f); zone = Some (s, z) } -> lean_holds f.y f.area && Zone_spec.scales_right f.y s && Zone_spec.zone_right h.round f.area z
          | Some { body = Maps_spec.Body _; zone = None } -> false
          | Some _ -> true | None -> false)} =
  ghost_ (let g = maps_of h areas inside codes in right_def (Some (Format_.Bodies h)) areas inside codes (Maps (Bodies_spec.Found b, z)); Body_laws.accepted_def g b;
    zone_of_body h.round b.bodies z k; Figure_laws.centre_within g b k; Figure_laws.figures_right g b k; Figure_laws.Range.within_def (Figure_laws.nth b.bodies k);
    match Figure_laws.nth b.bodies k, nth_zoned z k with
    | Some c, Some z -> zoned_right_def h.round c z;
      Figure_laws.Fact.body_right_def g (Figure_laws.all_added g b Figure_laws.One k) (Figure_laws.all_added g b Figure_laws.Ground k) (Figure_laws.all_added g b Figure_laws.Sides_x k) (Figure_laws.all_added g b Figure_laws.Sides_y k) c;
      (match c with Maps_spec.Body (_, f) -> lean_holds_def f.y f.area | _ -> ())
    | _ -> ())

(* The same for an outline and for a circle. *)
let (outline_given @ total) (u : t) (l : Outline_spec.part list) (w : Outline_spec.wanted) (s : Outline_spec.shape) (a : t) (z : {z : Zone_spec.zone | Refusal_laws.answered u l w (Outline_spec.Zone (s, a, z))}) :
    {q : unit | lean_holds s.centre.cy a && Zone_spec.scales_right s.centre.cy s.scales} =
  ghost_ (let r = Outline_spec.Zone (s, a, z) in Refusal_laws.figures_right u l w r; Refusal_laws.shape_of_def r; Refusal_laws.figures_def u l s; Refusal_laws.answered_def u l w r; Outline_spec.right_def u l w r;
    Outline_spec.area_in_def a; Outline_spec.shape_right_def u l s; lean_holds_def s.centre.cy a)
let (circle_given @ total) (c : Format_.circle) (s : Zone_spec.scales) (z : Zone_spec.zone) (l : {l : bool list | circle_right c (Circled (s, z, l))}) :
    {q : unit | lean_holds c.cy c.area && Zone_spec.scales_right c.cy s && Zone_spec.zone_right c.round_ c.area z} =
  ghost_ (circle_right_def c (Circled (s, z, l)); Outline_spec.centre_in_def { cx = c.cx; cy = c.cy }; Outline_spec.area_in_def c.area; lean_holds_def c.cy c.area)
(* Flag [k] of a circle says whether point [k] is in the zone of the radius that is given out. *)
let[@def] rec nth_point (l : Outline_spec.corner list) (k : t) : Outline_spec.corner option = match l with [] -> None | p :: rest -> if k = 0Z then Some p else nth_point rest (k - 1Z)
let rec (point_there @ total) (s : Zone_spec.scales) (c : Format_.circle) (r : t) (l : Outline_spec.corner list) (b : {b : bool list | inside_are s c r l b}) (k : t) :
    {u : unit | match nth_point l k, Print_laws.nth_flag b k with Some p, Some b -> Stdlib.( = ) b (Zone_spec.in_zone s c.cx c.cy r c.over_points p.x p.y) | None, None -> true | _ -> false} =
  ghost_ (inside_are_def s c r l b; nth_point_def l k; Print_laws.nth_flag_def b k; match l, b with _ :: l, _ :: b -> if k = 0Z then () else point_there s c r l b (k - 1Z) | _ -> ())
let (point_told @ total) (c : Format_.circle) (s : Zone_spec.scales) (z : Zone_spec.zone) (l : {l : bool list | circle_right c (Circled (s, z, l))}) (k : t) :
    {u : unit | match nth_point c.asked k, Print_laws.nth_flag l k with Some p, Some b -> Stdlib.( = ) b (Zone_spec.in_zone s c.cx c.cy z.radius c.over_points p.x p.y) | None, None -> true | _ -> false} =
  ghost_ (circle_right_def c (Circled (s, z, l)); point_there s c z.radius c.asked l k)
(* A circle is refused for its centre or for its area, for the centre first, and exactly when one of them is out of range. *)
let (circle_refused @ total) (c : Format_.circle) (r : {r : circled | circle_right c r}) :
    {u : unit | let far = 180_000_000_000Z < c.cx || c.cx < -180_000_000_000Z || 60_000_000_000Z < c.cy || c.cy < -60_000_000_000Z in let size = c.area < 1Z || 1_000_000_000_000_000Z < c.area in
      match r with Centre_out_of_range -> far | Area_out_of_range -> not far && size | Circled _ -> not far && not size} =
  ghost_ (circle_right_def c r; Outline_spec.centre_in_def { cx = c.cx; cy = c.cy }; Outline_spec.area_in_def c.area)

(* Outline [k] of the file has answer [k]. *)
let[@def] rec nth_outline (l : Format_.outline list) (k : t) : Format_.outline option = match l with [] -> None | o :: rest -> if k = 0Z then Some o else nth_outline rest (k - 1Z)
let rec (answer_of_outline @ total) (l : Format_.outline list) (r : {r : Outline_spec.answer list | all_answered l r}) (k : t) :
    {u : unit | match nth_outline l k, Print_laws.nth_answer r k with Some o, Some a -> Outline_spec.right o.over_ o.parts o.wanted a | None, None -> true | _ -> false} =
  ghost_ (all_answered_def l r; nth_outline_def l k; Print_laws.nth_answer_def r k; match l, r with _ :: l, _ :: r -> if k = 0Z then () else answer_of_outline l r (k - 1Z) | _ -> ())

(* The answer belongs to what was read: each value of the file goes where it is meant. *)
let[@def] rec nth_area (l : int list) (k : int) : int option = match l with [] -> None | a :: rest -> if Stdlib.( = ) k 0 then Some a else nth_area rest (Stdlib.( - ) k 1)
let rec (area_there @ total) (l : int list) (a : int iarray) (i : {i : int | listed l a i}) (k : {k : int | Stdlib.( <= ) 0 k && Stdlib.( < ) k 1_000_000_000_000}) :
    {u : unit | match nth_area l k with Some v -> of_int i + of_int k < of_int (Iarray.length a) && Stdlib.( = ) (Walk_spec.at a (Stdlib.( + ) i k)) v | None -> of_int (Iarray.length a) <= of_int i + of_int k} =
  ghost_ (listed_def l a i; nth_area_def l k; match l with [] -> () | _ :: rest -> if Stdlib.( = ) k 0 then () else area_there rest a (Stdlib.( + ) i 1) (Stdlib.( - ) k 1))
let (maps_given @ total) (h : Format_.head) (areas : int iarray) (inside : string) (codes : string list) (r : Bodies_spec.answer)
    (z : {z : zoned list | right (Some (Format_.Bodies h)) areas inside codes (Maps (r, z))}) (k : {k : int | Stdlib.( <= ) 0 k && Stdlib.( < ) k 1_000_000_000_000}) :
    {u : unit | let g = maps_of h areas inside codes in Bodies_spec.right g r
      && g.unit_of = h.unit_of && g.x0 = h.x0 && g.y0 = h.y0 && g.dx = h.dx && g.dy = h.dy && Stdlib.( = ) g.rows h.rows && Stdlib.( = ) g.cols h.cols && g.least = h.least
      && g.years === h.years && g.gap === h.gap && g.join === h.join && g.inside === inside && g.codes === codes
      && (match nth_area h.areas k with Some v -> Stdlib.( < ) k (Iarray.length g.areas) && Stdlib.( = ) (Walk_spec.at g.areas k) v | None -> Stdlib.( <= ) (Iarray.length g.areas) k)} =
  ghost_ (right_def (Some (Format_.Bodies h)) areas inside codes (Maps (r, z)); maps_of_def h areas inside codes; area_there h.areas areas 0 k)
let (job_given @ total) (areas : int iarray) (inside : string) (codes : string list) (j : Format_.job option) (a : {a : answer | right j areas inside codes a}) :
    {u : unit | match j, a with
      | None, a -> a === Unreadable
      | Some (Format_.Window w), Years r -> r === Window_spec.window w.first w.last w.partly
      | Some (Format_.Circle c), Circle_is r -> circle_right c r
      | Some (Format_.Outlines l), Shapes r -> all_answered l r
      | Some (Format_.Bodies _), Maps _ -> true
      | _ -> false} =
  ghost_ (right_def j areas inside codes a)

(* The numbers of the pixels are given out for every accepted map, also when it has no body, and for nothing else. *)
let (numbers_given @ total) (file : string) (inside : string) (codes : string list) (areas : int iarray) (o : {o : Program.output | Program.is_output file inside codes areas o}) :
    {u : unit | match o.answer with Maps (Bodies_spec.Found b, _) -> o.numbers === Some b.numbers | _ -> o.numbers === None} =
  ghost_ (Program.is_output_def file inside codes areas o)

(* From the characters of the input file to those of the page. If the file is written as README.md says and means [m], the answer is
   right for a job that has the values of [m]; and what a reader finds in the page are the lines of this answer. *)
let (from_file_to_page @ total) (m : {m : Reading_laws.told | Reading_laws.told_right m}) (f : {f : Reading_laws.file | Reading_laws.file_right f && Reading_laws.file_lines f === Reading_laws.told_lines m})
    (inside : string) (codes : string list) (areas : int iarray) (file : {file : string | Program.from file 0 === Reading_laws.file_text f}) (o : {o : Program.output | Program.is_output file inside codes areas o}) :
    {u : unit | (match Format_.job_of (Format_.split (Program.from file 0) []) with Some j -> Reading_laws.job_is m j && right (Some j) areas inside codes o.answer | None -> false)
      && (let r = Print_laws.reads (Print.page_text o.lines) in Print_laws.are_lines ((r.word :: r.words) :: r.lines) (lines_of o.answer))} =
  ghost_ (Program.is_output_def file inside codes areas o; Reading_laws.read_as_meant m f; Print_laws.page_told o.answer)
(* A file is answered with [unreadable] only when it is written so for no [m]. *)
let (unreadable_file @ total) (inside : string) (codes : string list) (areas : int iarray) (file : string) (o : {o : Program.output | Program.is_output file inside codes areas o && o.answer === Unreadable})
    (m : Reading_laws.told) (f : {f : Reading_laws.file | Reading_laws.file_right f && Reading_laws.file_text f === Program.from file 0}) : {u : unit | not (Reading_laws.told_right m && Reading_laws.file_lines f === Reading_laws.told_lines m)} =
  ghost_ (let j = Format_.job_of (Format_.split (Program.from file 0) []) in Program.is_output_def file inside codes areas o; right_def j areas inside codes Unreadable; Reading_laws.unreadable_told f m)
(* And with something else only when there is an [m] for which it is. *)
let (readable_file @ total) (inside : string) (codes : string list) (areas : int iarray) (file : string) (o : {o : Program.output | Program.is_output file inside codes areas o && not (o.answer === Unreadable)}) :
    {r : Reading_laws.meant | Reading_laws.told_right r.input && Reading_laws.file_right r.written_as && Reading_laws.file_text r.written_as === Program.from file 0 && Reading_laws.file_lines r.written_as === Reading_laws.told_lines r.input} @ ghost =
  ghost_ (let j = Format_.job_of (Format_.split (Program.from file 0) []) in Program.is_output_def file inside codes areas o; right_def j areas inside codes o.answer; Reading_laws.only_meant (Program.from file 0))

(* A byte of a file is the code of its character: for each code [n] from 0 to 255 it is [n] exactly when the character has that
   code. For the input file, for INSIDE and for the maps. Outside the file it is 0. *)
let (byte_told @ total) (s : string) (i : int) (n : {n : int | Stdlib.( <= ) 0 n && Stdlib.( <= ) n 255}) :
    {u : unit | match Vox_iarray.at (Vox_string_view.contents s) i with Some c -> Stdlib.( = ) (Stdlib.( = ) (Maps_spec.byte s i) n) (Stdlib.( = ) (Maps_spec.code_of c) n) | None -> Stdlib.( = ) (Maps_spec.byte s i) 0} =
  ghost_ (Maps_spec.byte_def s i)
(* A pixel is outside exactly when its byte in INSIDE has the code 0, and all other codes are inside; [c] is that character, and [k]
   that of the one map. *)
let (pixel_told @ total) (g : {g : Maps_spec.maps | g.gap === Maps_spec.Ignore}) (map : {map : string | g.codes === [ map ]}) (i : int)
    (c : {c : char | Vox_iarray.at (Vox_string_view.contents g.inside) i === Some c}) (k : {k : char | Vox_iarray.at (Vox_string_view.contents map) i === Some k}) :
    {u : unit | Stdlib.( = ) (Maps_spec.is_wet g i) (not (Stdlib.( = ) (Maps_spec.code_of c) 0) && Stdlib.( < ) 1 (Maps_spec.code_of k) && Stdlib.( < ) (Maps_spec.code_of k) 5)} =
  ghost_ (Maps_spec.byte_def g.inside i; Maps_spec.byte_def map i; Maps_spec.is_wet_def g i; Maps_spec.used_def g; Maps_spec.water_once_def g.codes i; Maps_spec.water_once_def [] i; Maps_spec.is_water_def (Maps_spec.byte map i))

(* The characters of the file are its bytes, each at its place. *)
let[@def] rec character (l : Decimal.text) (k : t) : int option = match l with [] -> None | c :: rest -> if k = 0Z then Some c else character rest (k - 1Z)
let rec (characters_told @ total) (s : string) (i : {i : int | Stdlib.( <= ) 0 i && Stdlib.( <= ) i (Maps_spec.size s)}) (k : {k : t | 0Z <= k}) :
    {u : unit | match character (Program.from s i) k with Some c -> of_int i + k < of_int (Maps_spec.size s) && (match to_int_opt k with Some j -> Stdlib.( = ) c (Maps_spec.byte s (Stdlib.( + ) i j)) | None -> false) | None -> of_int (Maps_spec.size s) <= of_int i + k} =
  ghost_ (Program.from_def s i; character_def (Program.from s i) k; Maps_spec.size_def s; if Stdlib.( < ) i (Maps_spec.size s) then (if k = 0Z then () else characters_told s (Stdlib.( + ) i 1) (k - 1Z)) else ())
[@@decreases let i : int = i in let n : int = Maps_spec.size s in if Stdlib.( < ) i n then Stdlib.( - ) n i else 0]
