(* The zone a second time.

   In an accepted file number 1 is 0 for the first box and 1 for the largest share, 2 the unit u of the corners, 3 the unit v of the boxes, 4 how many boxes
   there are and 5 how many parts the outline has. Box k, from 1 on, has the numbers 5 k + 1 to 5 k + 5: west, south, east, north and percent. Then comes the
   outline. It is not read here, but given, and it is said which numbers the file has when it is written down in it.

   The area of the points that are in both is [Zone_area.amount]. That it is this area is proved in lean/Zone.lean. *)
open Numbers
open Common_spec
open Outline_spec

module Says = struct
  let[@def] head (b : bytes) = 6 <= count b && 8 * count b = Iarray.length b && (num b 1 = 0 || num b 1 = 1) && 1 <= num b 2 && num b 2 <= 10_000_000_000_000_000
    && 1 <= num b 3 && num b 3 <= 10_000_000_000_000_000 && 0 <= num b 4 && num b 4 <= count b
  (* Behind the boxes the file has this outline, and nothing else. *)
  let[@def] written (b : bytes) (o : region) = Region_told.Says.lens_region o (num b 5) && 5 * num b 4 + 6 <= count b && Region_told.Says.after_parts b (5 * num b 4 + 6) o = count b

  (* The corners of [s] are those of [o]. *)
  let[@def] rec same_ring (o : ring) (s : Area_spec.corner list) = match o, s with [], [] -> true | p :: o, c :: s -> c.x = p.x && c.y = p.y && same_ring o s | _ -> false
  let[@def] rec same_part (o : part) (s : Area_spec.corner list list) = match o, s with [], [] -> true | r :: o, t :: s -> same_ring r t && same_part o s | _ -> false
  let[@def] rec same (o : region) (s : Area_spec.corner list list list) = match o, s with [], [] -> true | p :: o, t :: s -> same_part p t && same o s | _ -> false

  let[@def] big (b : bytes) (i : int) = Bigint.of_int (num b i)
  (* What box [k] shares with the outline. *)
  let[@def] share (b : bytes) (s : Area_spec.corner list list list) (k : int) : Area_spec.fraction =
    Zone_area.amount (big b 2) (big b 3) s (big b (5 * k + 1)) (big b (5 * k + 2)) (big b (5 * k + 3)) (big b (5 * k + 4))
  let[@def] something (f : Area_spec.fraction) = Bigint.( < ) 0Z f.n && Bigint.( < ) 0Z f.d
  let[@def] nothing (f : Area_spec.fraction) = Bigint.( <= ) f.n 0Z && Bigint.( < ) 0Z f.d
  let[@def] below (f : Area_spec.fraction) (g : Area_spec.fraction) = Bigint.( < ) 0Z (Bigint.sub (Bigint.mul g.n f.d) (Bigint.mul f.n g.d))
  (* Box [z] is the zone, as box [k] sees it. *)
  let[@def] wins (b : bytes) (s : Area_spec.corner list list list) (z : int) (k : int) =
    something (share b s z)
    && (if num b 1 = 0 then z <= k || nothing (share b s k) else if k < z then below (share b s k) (share b s z) else not (below (share b s z) (share b s k)))
end
open Says

(* {1 The numbers of the file and the outline} *)

let (read_told @ total) (b : bytes) : {u : unit | match Zone_spec.input b with Unread -> true | Zone (j, o) -> head b && written b o && j === Zone_spec.job_of b} =
  Zone_spec.input_def b; let j = Zone_spec.job_of b in Zone_spec.job_of_def b; count_def b; head_def b; flag_def (num b 1); Zone_spec.is_unit_def (num b 2); Zone_spec.is_unit_def (num b 3);
  let i = 6 + 5 * j.lines in
  if 0 <= j.lines && j.lines <= count b && count b < i then begin Region_spec.parts_def b i j.parts; num_def b i; far_def (); Region_spec.rings_def b (i + 1) (num b i) end
  else match Zone_spec.input b with Unread -> () | Zone (_, o) -> written_def b o; Region_told.parts_told b i j.parts
let (written_told @ total) (b : {b : bytes | head b}) (o : {o : region | written b o}) : {u : unit | Zone_spec.input b === Zone (Zone_spec.job_of b, o)} =
  Zone_spec.input_def b; let j = Zone_spec.job_of b in Zone_spec.job_of_def b; count_def b; head_def b; written_def b o; flag_def (num b 1); Zone_spec.is_unit_def (num b 2); Zone_spec.is_unit_def (num b 3);
  Region_told.parts_back b (6 + 5 * j.lines) o j.parts

type readable = {b : bytes | match Zone_spec.input b with Unread -> false | Zone _ -> true}
let (outline_of @ total) (b : readable) : {o : region | Zone_spec.input b === Zone (Zone_spec.job_of b, o)} = read_told b; match Zone_spec.input b with Zone (_, o) -> o | Unread -> []

let rec (ring_told @ total) (o : ring) (s : {s : Area_spec.corner list | same_ring o s}) : {u : unit | Zone_spec.ring_of o === s} =
  same_ring_def o s; Zone_spec.ring_of_def o; match o, s with _ :: o, _ :: s -> ring_told o s | _ -> ()
let rec (part_told @ total) (o : part) (s : {s : Area_spec.corner list list | same_part o s}) : {u : unit | Zone_spec.part_of o === s} =
  same_part_def o s; Zone_spec.part_of_def o; match o, s with r :: o, t :: s -> ring_told r t; part_told o s | _ -> ()
let rec (shape_told @ total) (o : region) (s : {s : Area_spec.corner list list list | same o s}) : {u : unit | Zone_spec.shape_of o === s} =
  same_def o s; Zone_spec.shape_of_def o; match o, s with p :: o, t :: s -> part_told p t; shape_told o s | _ -> ()

(* {1 The areas} *)

type shape = Area_spec.corner list list list
type measured = {j : Zone_spec.job | 1 <= j.unit_ && 1 <= j.table_unit}
let (area_good @ total) (j : measured) (s : shape) (l : Zone_spec.side) : {u : unit | Fraction_told.good (Zone_spec.area j s l)} =
  Zone_spec.area_def j s l;
  Fraction_told.amount_good (Bigint.of_int j.unit_) (Bigint.of_int j.table_unit) s (Bigint.of_int l.west) (Bigint.of_int l.south) (Bigint.of_int l.east) (Bigint.of_int l.north)
let[@def] at (b : bytes) (j : Zone_spec.job) (s : shape) (i : int) = Zone_spec.area j s (Zone_spec.side b i)

(* The first box from line [i] on: line [k] is before it only when it shares nothing. *)
let rec (first_told @ total) (b : bytes) (j : Zone_spec.job) (s : shape) (i : {i : int | 0 <= i && i <= j.lines}) (k : {k : int | i <= k && k < j.lines}) :
    {u : unit | let z = Zone_spec.first_box b j s i in (z = 0 || (i < z && z <= j.lines && Zone_area.more (at b j s (z - 1)) (Area_spec.zero ()))) && ((z <> 0 && z - 1 <= k) || not (Zone_area.more (at b j s k) (Area_spec.zero ())))} =
  Zone_spec.first_box_def b j s i; at_def b j s i; at_def b j s k;
  if Zone_area.more (Zone_spec.area j s (Zone_spec.side b i)) (Area_spec.zero ()) then () else if k = i then begin
    if i + 1 < j.lines then first_told b j s (i + 1) (i + 1) else Zone_spec.first_box_def b j s (i + 1) end else first_told b j s (i + 1) k
[@@decreases let i : int = i in let n : int = j.lines in if i < n then n - i else 0]

(* What the largest box from line [i] on shares, when [best] with the share [most] is the one before. *)
let[@def] top (b : bytes) (j : Zone_spec.job) (s : shape) (i : int) (z : int) (most : Area_spec.fraction) : Area_spec.fraction = if z <= i then most else at b j s (z - 1)
let (at_good @ total) (b : bytes) (j : measured) (s : shape) (i : int) : {u : unit | Fraction_told.good (at b j s i)} = at_def b j s i; area_good j s (Zone_spec.side b i)
let (not_back @ total) (f : Area_spec.fraction) (g : {g : Area_spec.fraction | Zone_area.more f g}) : {u : unit | not (Zone_area.more g f)} = Zone_area.more_def f g; Zone_area.more_def g f
let (not_itself @ total) (f : Area_spec.fraction) : {u : unit | not (Zone_area.more f f)} = Zone_area.more_def f f

let rec (chosen_told @ total) (b : bytes) (j : measured) (s : shape) (i : {i : int | 0 <= i && i <= j.lines}) (best : {z : int | 0 <= z && z <= i}) (most : {f : Area_spec.fraction | Fraction_told.good f}) :
    {u : unit | let z = Zone_spec.largest_box b j s i best most in z = best || (i < z && z <= j.lines && Zone_area.more (at b j s (z - 1)) most)} =
  Zone_spec.largest_box_def b j s i best most;
  if i < j.lines then begin
    let a = at b j s i in at_def b j s i; at_good b j s i;
    if Zone_area.more a most then begin
      chosen_told b j s (i + 1) (i + 1) a; let z = Zone_spec.largest_box b j s (i + 1) (i + 1) a in
      if z = i + 1 then () else begin let f = at b j s (z - 1) in at_good b j s (z - 1); not_back f a; Fraction_told.passes_down f a most end end
    else chosen_told b j s (i + 1) best most end
  else ()
[@@decreases let i : int = i in let n : int = j.lines in if i < n then n - i else 0]
(* No line from [i] on shares more than the chosen one, and those before it share less. *)
let rec (largest_told @ total) (b : bytes) (j : measured) (s : shape) (i : {i : int | 0 <= i && i <= j.lines}) (best : {z : int | 0 <= z && z <= i}) (most : {f : Area_spec.fraction | Fraction_told.good f})
    (k : {k : int | i <= k && k < j.lines}) :
    {u : unit | let z = Zone_spec.largest_box b j s i best most in let t = top b j s i z most in not (Zone_area.more (at b j s k) t) && (z - 1 <= k || Zone_area.more t (at b j s k))} =
  Zone_spec.largest_box_def b j s i best most; let z = Zone_spec.largest_box b j s i best most in top_def b j s i z most;
  let a = at b j s i in at_def b j s i; at_good b j s i; not_itself a;
  if Zone_area.more a most then begin
    top_def b j s (i + 1) z a; chosen_told b j s (i + 1) (i + 1) a;
    if k = i then (if z = i + 1 then () else not_back (at b j s (z - 1)) a) else largest_told b j s (i + 1) (i + 1) a k end
  else begin
    top_def b j s (i + 1) z most; chosen_told b j s (i + 1) best most;
    if k = i then (if z = best then () else begin at_good b j s (z - 1); Fraction_told.passes_up (at b j s (z - 1)) most a; not_back (at b j s (z - 1)) a end) else largest_told b j s (i + 1) best most k end
[@@decreases let i : int = i in let n : int = j.lines in if i < n then n - i else 0]

(* {1 The answer} *)

type accepted = {b : readable | match Zone_spec.answer b with [Numbers _] -> true | _ -> false}

let (line_told @ total) (b : accepted) : {z : int | Zone_spec.answer b === [Numbers [Bigint.of_int z; Bigint.of_int (num b (5 * z + 5))]] && 1 <= z && z <= num b 4 && num b 4 <= 20 && head b && written b (outline_of b)
      && z = Zone_spec.zone b (Zone_spec.job_of b) (outline_of b)} =
  Zone_spec.answer_def b; read_told b; Zone_spec.job_of_def b; head_def b; let j = Zone_spec.job_of b in let o = outline_of b in let z = Zone_spec.zone b j o in
  Zone_spec.zone_def b j o; Zone_spec.side_def b (z - 1); let s = Zone_spec.shape_of o in Fraction_told.zero_good ();
  if j.largest = 1 then chosen_told b j s 0 0 (Area_spec.zero ()) else first_told b j s 0 0; z

let (share_is @ total) (b : bytes) (s : shape) (k : {k : int | 1 <= k && k <= num b 4 && num b 4 <= 20}) : {u : unit | share b s k === at b (Zone_spec.job_of b) s (k - 1)} =
  let j = Zone_spec.job_of b in Zone_spec.job_of_def b; share_def b s k; at_def b j s (k - 1); let l = Zone_spec.side b (k - 1) in Zone_spec.side_def b (k - 1); Zone_spec.area_def j s l;
  big_def b 2; big_def b 3; big_def b (5 * k + 1); big_def b (5 * k + 2); big_def b (5 * k + 3); big_def b (5 * k + 4)
let (more_told @ total) (f : {f : Area_spec.fraction | Fraction_told.good f}) (g : {g : Area_spec.fraction | Fraction_told.good g}) :
    {u : unit | below g f = Zone_area.more f g && something f = Zone_area.more f (Area_spec.zero ()) && nothing f = not (Zone_area.more f (Area_spec.zero ()))} =
  Fraction_told.good_def f; Fraction_told.good_def g; Area_spec.zero_def (); Zone_area.more_def f g; Zone_area.more_def f (Area_spec.zero ()); below_def g f; something_def f; nothing_def f

(* The line of an accepted file has the number of the zone and its percent. [s] is the outline with the corners of the file, and [k] is any box. *)
let (zone_told @ total) (b : accepted) (s : {s : shape | same (outline_of b) s}) (k : {k : int | 1 <= k && k <= num b 4}) :
    {z : int | Zone_spec.answer b === [Numbers [Bigint.of_int z; Bigint.of_int (num b (5 * z + 5))]] && 1 <= z && z <= num b 4 && wins b s z k} =
  let z = line_told b in let j = Zone_spec.job_of b in Zone_spec.job_of_def b; head_def b; let o = outline_of b in shape_told o s; Zone_spec.zone_def b j o; wins_def b s z k;
  share_is b s z; share_is b s k; at_good b j s (z - 1); at_good b j s (k - 1); more_told (share b s z) (share b s k); more_told (share b s k) (share b s z); Fraction_told.zero_good (); let nil = Area_spec.zero () in
  if j.largest = 1 then begin chosen_told b j s 0 0 nil; largest_told b j s 0 0 nil (k - 1); top_def b j s 0 z nil end else first_told b j s 0 (k - 1);
  z

(* A file is refused with 3 only when no box shares anything. *)
let (no_zone_told @ total) (b : {b : readable | Zone_spec.answer b === [Refused 3]}) (s : {s : shape | same (outline_of b) s}) (k : {k : int | 1 <= k && k <= num b 4}) : {u : unit | nothing (share b s k)} =
  Zone_spec.answer_def b; read_told b; let j = Zone_spec.job_of b in Zone_spec.job_of_def b; head_def b; let o = outline_of b in shape_told o s; Zone_spec.zone_def b j o;
  share_is b s k; at_good b j s (k - 1); more_told (share b s k) (share b s k); Fraction_told.zero_good (); let nil = Area_spec.zero () in
  if j.largest = 1 then begin chosen_told b j s 0 0 nil; largest_told b j s 0 0 nil (k - 1); top_def b j s 0 0 nil end else first_told b j s 0 (k - 1)
