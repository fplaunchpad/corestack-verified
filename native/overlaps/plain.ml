(* The figures once more, by counting and by simple cases: ties, limits, `enough`, one value everywhere, places in the list.
   Nothing here calls what [figures_spec.ml] or the other laws use to decide them. *)
open Bigint
open Area_spec
open Figures_spec
open Laws
open Order
open Weigh
open Maps
open Crops
open Answers

(* {1 Numbers}  Rounding, shares and sums, said here once more. *)

(* [q] is [n] / [d] to the nearest whole number: twice the error is at most [d], and a half goes up. *)
let[@def] rounded (q : t) (n : t) (d : t) : bool = 2Z * (q * d - n) <= d && 2Z * (n - q * d) < d
(* [q] is [unit] times [a] over [w]. *)
let[@def] part_is (q : t) (unit : t) (a : fraction) (w : fraction) : bool = rounded q (unit * (a.n * w.d)) (a.d * w.n)
let[@def] cm2_is (s : surface) (v : t option) (a : fraction) : bool =
  match s with Steps -> (match v with None -> false | Some q -> rounded q a.n a.d) | Degrees -> (match v with None -> true | Some _ -> false)

let[@def] add (a : fraction) (b : fraction) : fraction = { n = a.n * b.d + b.n * a.d; d = a.d * b.d }
let[@def] nil (_ : unit) : fraction = { n = 0Z; d = 1Z }
let[@def] rec add_up (l : met list) : fraction = match l with [] -> nil () | m :: later -> add m.amount (add_up later)
(* The area of the key [k], and 0 when it is not met. *)
let[@def] rec area_at (k : t) (l : met list) : fraction = match l with [] -> nil () | m :: later -> if m.of_key = k then m.amount else area_at k later

(* One value, written with other numbers. *)
let[@def] alike (a : fraction) (b : fraction) : bool = a.n * b.d = b.n * a.d && 0Z <= a.n && 0Z < a.d && 0Z <= b.n && 0Z < b.d

let (rounded_is @ total) (q : t) (n : t) (d : {d : t | rounds_to q n d}) : {u : unit | rounded q n d} = rounds_to_def q n d; rounded_def q n d
let (rounded_other @ total) (q : t) (n : t) (d : {d : t | 0Z < d && rounded q n d}) (n' : t) (d' : {d' : t | 0Z < d' && n * d' = n' * d}) : {u : unit | rounded q n' d'} =
  rounded_def q n d; rounded_def q n' d'; let a = 2Z * (q * d - n) in let b = 2Z * (n - q * d) in let a' = 2Z * (q * d' - n') in let b' = 2Z * (n' - q * d') in
  let _ : {u : unit | a * d' = a' * d && b * d' = b' * d} = () in
  grow a d d'; cut a' d' d; grow (b + 1Z) d d'; if d' <= b' then grow d' b' d else ()
let (part_other @ total) (q : t) (unit : t) (a : fraction) (w : {w : fraction | 0Z < w.n && part_is q unit a w}) (a' : {b : fraction | alike a b}) (w' : {v : fraction | alike w v && 0Z < v.n}) : {u : unit | part_is q unit a' w'} =
  alike_def a a'; alike_def w w'; part_is_def q unit a w; part_is_def q unit a' w'; above_0 a.d w.n; above_0 a'.d w'.n;
  let _ : {u : unit | (a.n * w.d) * (a'.d * w'.n) = (a.n * a'.d) * (w'.n * w.d) && (a'.n * w'.d) * (a.d * w.n) = (a'.n * a.d) * (w.n * w'.d)} = () in
  let _ : {u : unit | unit * (a.n * w.d) * (a'.d * w'.n) = unit * ((a.n * w.d) * (a'.d * w'.n)) && unit * (a'.n * w'.d) * (a.d * w.n) = unit * ((a'.n * w'.d) * (a.d * w.n))} = () in
  rounded_other q (unit * (a.n * w.d)) (a.d * w.n) (unit * (a'.n * w'.d)) (a'.d * w'.n)
let (alike_self @ total) (a : area) : {u : unit | alike a a} = alike_def a a
let (alike_nil @ total) (_ : unit) : {u : unit | alike (zero ()) (nil ()) && alike { n = 0Z; d = 1Z } (nil ())} = zero_def (); nil_def (); alike_def (zero ()) (nil ())
let (alike_add @ total) (x : area) (y : fraction) (z : {z : fraction | alike y z}) : {u : unit | alike (plus x y) (add x z)} =
  alike_def y z; plus_def x y; add_def x z; alike_def (plus x y) (add x z); plus_area x y; sign x.n z.d; sign z.n x.d; above_0 x.d z.d;
  let _ : {u : unit | (x.n * y.d + y.n * x.d) * (x.d * z.d) = x.n * y.d * (x.d * z.d) + y.n * z.d * (x.d * x.d)} = () in
  let _ : {u : unit | (x.n * z.d + z.n * x.d) * (x.d * y.d) = x.n * y.d * (x.d * z.d) + z.n * y.d * (x.d * x.d)} = () in
  let _ : {u : unit | y.n * (x.d * z.d) = y.n * z.d * x.d && (z.n * x.d) * y.d = z.n * y.d * x.d} = () in ()
let rec (alike_total @ total) (w : fraction) (l : {l : met list | all_within w l}) : {u : unit | alike (total l) (add_up l)} =
  all_within_def w l; total_def l; add_up_def l; alike_nil (); match l with [] -> () | m :: later -> alike_total w later; alike_add m.amount (total later) (add_up later)
let rec (area_at_is @ total) (k : t) (l : met list) : {u : unit | area_at k l === find k l} = area_at_def k l; find_def k l; nil_def (); match l with [] -> () | _ :: later -> area_at_is k later

let (part_from_share @ total) (q : t) (a : fraction) (w : {w : fraction | is_share q a w}) : {u : unit | part_is q 1_000_000Z a w} =
  is_share_def q a w; part_is_def q 1_000_000Z a w; let _ : {u : unit | 1000Z * (1000Z * (a.n * w.d)) = 1_000_000Z * (a.n * w.d) && w.n * a.d = a.d * w.n} = () in rounded_is q (1_000_000Z * (a.n * w.d)) (a.d * w.n)
let (part_from_mean @ total) (q : t) (unit : t) (a : fraction) (w : {w : fraction | is_mean q unit a w}) : {u : unit | part_is q unit a w} =
  is_mean_def q unit a w; part_is_def q unit a w; rounded_is q (unit * (a.n * w.d)) (a.d * w.n)
let (cm2_from @ total) (s : surface) (v : t option) (a : {a : fraction | is_area s v a}) : {u : unit | cm2_is s v a} =
  is_area_def s v a; cm2_is_def s v a; match v with None -> () | Some q -> (match s with Steps -> rounded_is q a.n a.d | Degrees -> ())

(* {1 Lines} *)

(* The line of the key [k] with the area [a] in a shape of the area [w]. *)
let[@def] line_plain (s : surface) (w : fraction) (k : t) (a : fraction) (x : line) : bool = x.key_is = k && cm2_is s x.area_is a && part_is x.share_is 1_000_000Z a w
let (line_from @ total) (s : surface) (w : fraction) (k : t) (a : fraction) (x : {x : line | line_is s w k a x}) : {u : unit | line_plain s w k a x} =
  line_is_def s w k a x; line_plain_def s w k a x; cm2_from s x.area_is a; part_from_share x.share_is a w
let[@def] rec all_lines_plain (s : surface) (w : fraction) (l : met list) (lines : line list) : bool =
  match l, lines with [], [] -> true | m :: l, x :: lines -> line_plain s w m.of_key m.amount x && all_lines_plain s w l lines | _ -> false
let rec (all_lines_from @ total) (s : surface) (w : fraction) (l : met list) (lines : {x : line list | lines_say s w l x}) : {u : unit | all_lines_plain s w l lines} =
  lines_say_def s w l lines; all_lines_plain_def s w l lines;
  match l, lines with
  | m :: later, x :: rest -> line_plain_def s w m.of_key m.amount x; cm2_from s x.area_is m.amount; part_from_share x.share_is m.amount w; all_lines_from s w later rest
  | _ -> ()

(* {1 Open and double} *)

(* What is not open is covered: [o] and the share of [c] in [w] are a million, to within the half of [o]. *)
let[@def] open_plain (o : t) (c : fraction) (w : fraction) : bool =
  let rest = 1_000_000Z - o in let whole = w.n * c.d in let covered = 1_000_000Z * (c.n * w.d) in 2Z * (covered - rest * whole) <= whole && 2Z * (rest * whole - covered) < whole
let (open_from @ total) (o : t) (c : area) (w : {w : whole | is_rest o w c w}) : {u : unit | open_plain o c w} =
  is_rest_def o w c w; open_plain_def o c w; let a = 1_000_000Z * (w.n * c.d - c.n * w.d) in let b = w.n * c.d in
  let _ : {u : unit | 1_000_000Z * (w.d * (w.n * c.d - c.n * w.d)) = a * w.d && w.n * (w.d * c.d) = b * w.d} = () in
  shorter o a b w.d; rounds_to_def o a b;
  let _ : {u : unit | (1_000_000Z - o) * b = 1_000_000Z * b - o * b && a = 1_000_000Z * b - 1_000_000Z * (c.n * w.d)} = () in ()

(* The sum of the areas of all keys, less what is covered. *)
let[@def] double_plain (q : t) (m : measure) : bool =
  let s = add_up m.each in let c = m.cover in let w = m.whole in rounded q (1_000_000Z * ((s.n * c.d - c.n * s.d) * w.d)) ((s.d * c.d) * w.n)
let (double_from @ total) (q : t) (m : {m : measure | sound m && 0Z < m.whole.n && is_rest q (total m.each) m.cover m.whole}) : {u : unit | double_plain q m} =
  sound_parts m; let t = total m.each in let s = add_up m.each in let c = m.cover in let w = m.whole in
  alike_total w m.each; alike_def t s; is_rest_def q t c w; double_plain_def q m; above_0 t.d c.d; above_0 (t.d * c.d) w.n; above_0 s.d c.d; above_0 (s.d * c.d) w.n;
  let x = t.n * c.d - c.n * t.d in let y = s.n * c.d - c.n * s.d in
  let _ : {u : unit | x * s.d = t.n * s.d * c.d - c.n * (t.d * s.d) && y * t.d = s.n * t.d * c.d - c.n * (t.d * s.d)} = () in
  let _ : {u : unit | x * s.d = y * t.d} = () in
  let _ : {u : unit | 1_000_000Z * (w.d * x) * ((s.d * c.d) * w.n) = (x * s.d) * (1_000_000Z * w.d * c.d * w.n) && 1_000_000Z * (y * w.d) * (w.n * (t.d * c.d)) = (y * t.d) * (1_000_000Z * w.d * c.d * w.n)} = () in
  rounded_is q (1_000_000Z * (w.d * x)) (w.n * (t.d * c.d)); rounded_other q (1_000_000Z * (w.d * x)) (w.n * (t.d * c.d)) (1_000_000Z * (y * w.d)) ((s.d * c.d) * w.n)

let[@def] shares_plain (s : surface) (m : measure) (f : figures) : bool =
  match f with
  | Shares_are r -> cm2_is s r.area m.whole && all_lines_plain s m.whole m.each r.lines && open_plain r.open_is m.cover m.whole && double_plain r.double_is m
  | _ -> false
let (shares_plain_right @ total) (s : surface) (m : {m : measure | sound m && 0Z < m.whole.n}) (f : {f : figures | shares_say s m f}) : {u : unit | shares_plain s m f} =
  shares_say_def s m f; shares_plain_def s m f; sound_parts m;
  match f with Shares_are r -> cm2_from s r.area m.whole; all_lines_from s m.whole m.each r.lines; open_from r.open_is m.cover m.whole; double_from r.double_is m | _ -> ()

(* {1 Counting keys} *)

let[@def] same_size (a : fraction) (b : fraction) : bool = not (a.n * b.d < b.n * a.d) && not (b.n * a.d < a.n * b.d)
let[@def] rec with_size (a : fraction) (l : met list) : t = match l with [] -> 0Z | m :: later -> (if same_size m.amount a then 1Z else 0Z) + with_size a later
(* A tie is there when two keys or more have the area [a], and not when one has it. *)
let[@def] tie_counts (l : met list) (a : fraction) (tie : bool) : bool = if tie then 2Z <= with_size a l else with_size a l = 1Z

let rec (with_size_not @ total) (a : fraction) (l : met list) : {u : unit | 0Z <= with_size a l} = with_size_def a l; match l with [] -> () | _ :: later -> with_size_not a later
let rec (others_counted @ total) (k : t) (a : fraction) (l : {l : met list | lacks k l}) : {u : unit | if another k a l then 1Z <= with_size a l else with_size a l = 0Z} =
  lacks_def k l; another_def k a l; with_size_def a l; with_size_not a l;
  match l with [] -> () | m :: later -> others_counted k a later; with_size_not a later; equal_area_def m.amount a; same_size_def m.amount a
let rec (counted_with @ total) (k : t) (a : fraction) (l : {l : met list | differ l && has k a l}) : {u : unit | if another k a l then 2Z <= with_size a l else with_size a l = 1Z} =
  differ_def l; has_def k a l; another_def k a l; with_size_def a l;
  match l with
  | [] -> ()
  | m :: later ->
    same_size_def m.amount a; equal_area_def m.amount a;
    if m.of_key = k then begin others_counted k a later; (if has k a later then lacks_has k a later else ()) end else counted_with k a later
let (tie_right @ total) (k : t) (a : fraction) (tie : bool) (l : {l : met list | differ l && top_says l k a tie}) : {u : unit | tie_counts l a tie} =
  top_says_def l k a tie; tie_counts_def l a tie; counted_with k a l

let rec (has_sized @ total) (k : t) (a : fraction) (l : {l : met list | sized l && has k a l}) : {u : unit | 0Z < a.n && 0Z < a.d} =
  sized_def l; has_def k a l; match l with [] -> () | m :: later -> if m.of_key = k && m.amount.n = a.n && m.amount.d = a.d then () else has_sized k a later
let rec (key_above @ total) (k : t) (a : fraction) (cover : fraction) (last : t) (l : {l : met list | each_sound cover last l && has k a l}) : {u : unit | last < k} =
  each_sound_def cover last l; has_def k a l; match l with [] -> () | m :: later -> if m.of_key = k then () else key_above k a cover m.of_key later

(* Every other key has a smaller area, or the same area and a higher number. *)
let[@def] precedes (a : fraction) (k : t) (b : fraction) (j : t) : bool = b.n * a.d < a.n * b.d || (same_size a b && k < j)
let[@def] rec comes_first (k : t) (a : fraction) (l : met list) : bool = match l with [] -> true | m :: later -> (m.of_key = k || precedes a k m.amount m.of_key) && comes_first k a later
let rec (first_from @ total) (k : t) (a : fraction) (l : {l : met list | best k a l}) : {u : unit | comes_first k a l} =
  best_def k a l; comes_first_def k a l; match l with [] -> () | m :: later -> beats_def a k m.amount m.of_key; precedes_def a k m.amount m.of_key; same_size_def a m.amount; first_from k a later

(* {1 Enough}  The share [a] / [w] beside the limit: below it, at it or above it. *)

type beside = Below | At | Above
let[@def] beside (limit : fraction) (a : fraction) (w : fraction) : beside =
  let share = limit.d * (a.n * w.d) in let least = limit.n * (w.n * a.d) in if share < least then Below else if least < share then Above else At
(* A figure is given when something is known and its share is at the limit or above it. *)
let[@def] given_when (limit : fraction) (known : fraction) (w : fraction) (is_given : bool) : bool =
  if known.n = 0Z then not is_given else match beside limit known w with Below -> not is_given | At -> is_given | Above -> is_given
let (beside_is @ total) (limit : fraction) (a : fraction) (w : fraction) : {u : unit | if at_least limit a w then not (beside limit a w === Below) else beside limit a w === Below} =
  at_least_def limit a w; beside_def limit a w;
  let _ : {u : unit | limit.n * (a.d * w.n) = limit.n * (w.n * a.d) && a.n * w.d * limit.d = limit.d * (a.n * w.d)} = () in ()

let[@def] rec reaching (limit : fraction) (w : fraction) (l : met list) : t =
  match l with [] -> 0Z | m :: later -> (match beside limit m.amount w with Below -> 0Z | At -> 1Z | Above -> 1Z) + reaching limit w later
let rec (reaching_not @ total) (limit : fraction) (w : fraction) (l : met list) : {u : unit | 0Z <= reaching limit w l} =
  reaching_def limit w l; match l with [] -> () | _ :: later -> reaching_not limit w later
let rec (reaching_has @ total) (limit : fraction) (w : fraction) (l : met list) (m : {m : met | has m.of_key m.amount l && at_least limit m.amount w}) : {u : unit | 1Z <= reaching limit w l} =
  reaching_def limit w l; has_def m.of_key m.amount l;
  match l with
  | [] -> ()
  | x :: later ->
    reaching_not limit w later; beside_is limit x.amount w;
    if x.of_key = m.of_key && x.amount.n = m.amount.n && x.amount.d = m.amount.d then begin at_least_def limit x.amount w; at_least_def limit m.amount w end else reaching_has limit w later m

(* {1 Places in the list of polygons} *)

(* The number of the polygon at place [k], from 1. *)
let[@def] rec nth (k : t) (layer : polygon list) : t = match layer with [] -> -1Z | p :: later -> if k = 1Z then p.key else nth (k - 1Z) later
let rec (nth_is @ total) (k : {k : t | 1Z <= k}) (layer : polygon list) : {u : unit | nth k layer = number_at k layer} =
  nth_def k layer; number_at_def k layer; match layer with [] -> () | _ :: later -> if k = 1Z then () else nth_is (k - 1Z) later

(* For a stage every polygon counts, and its key is its place. *)
let[@def] rec every_place (k : t) (layer : polygon list) : polygon list = match layer with [] -> [] | p :: later -> { key = k; parts = p.parts } :: every_place (k + 1Z) later
(* For a yield those with a yield count, and also 0 is one. *)
let[@def] rec yield_places (k : t) (layer : polygon list) : polygon list =
  match layer with [] -> [] | p :: later -> { key = (if p.key = -1Z then 0Z else k); parts = p.parts } :: yield_places (k + 1Z) later
(* For the largest single polygon those with a rock count. *)
let[@def] rec rock_places (k : t) (layer : polygon list) : polygon list =
  match layer with [] -> [] | p :: later -> { key = (if p.key = 0Z then 0Z else k); parts = p.parts } :: rock_places (k + 1Z) later

let rec (every_place_is @ total) (k : t) (high : t) (layer : {l : polygon list | numbers_in 0Z high l}) : {u : unit | by_position 0Z k layer === every_place k layer} =
  by_position_def 0Z k layer; every_place_def k layer; numbers_in_def 0Z high layer; match layer with [] -> () | _ :: later -> every_place_is (k + 1Z) high later
let rec (yield_places_is @ total) (k : t) (high : t) (layer : {l : polygon list | numbers_in (-1Z) high l}) : {u : unit | by_position 0Z k layer === yield_places k layer} =
  by_position_def 0Z k layer; yield_places_def k layer; numbers_in_def (-1Z) high layer; match layer with [] -> () | _ :: later -> yield_places_is (k + 1Z) high later
let rec (rock_places_is @ total) (k : t) (high : t) (layer : {l : polygon list | numbers_in 0Z high l}) : {u : unit | by_position 1Z k layer === rock_places k layer} =
  by_position_def 1Z k layer; rock_places_def k layer; numbers_in_def 0Z high layer; match layer with [] -> () | _ :: later -> rock_places_is (k + 1Z) high later

(* {1 Limits} *)

(* The smallest and the greatest number of the polygons, and [none] without a polygon. *)
let[@def] rec smallest (none : t) (l : polygon list) : t = match l with [] -> none | p :: later -> let r = smallest none later in if p.key < r then p.key else r
let[@def] rec greatest (none : t) (l : polygon list) : t = match l with [] -> none | p :: later -> let r = greatest none later in if r < p.key then p.key else r
let rec (extremes @ total) (low : t) (high : {h : t | low <= h}) (l : polygon list) :
    {u : unit | if numbers_in low high l then low <= smallest low l && greatest high l <= high else smallest low l < low || high < greatest high l} =
  numbers_in_def low high l; smallest_def low l; greatest_def high l; match l with [] -> () | _ :: later -> extremes low high later

let[@def] fraction_fits (f : fraction) : bool = f.d <> 0Z && 0Z <= f.n && not (f.d < f.n)
(* The numbers of the polygons and the key of alluvium are within their ranges. *)
let[@def] numbers_fit (r : request) (l : polygon list) : bool =
  let keys = 0Z <= smallest 0Z l && greatest 1_000_000_000Z l <= 1_000_000_000Z in
  match r with
  | Yield _ -> -1Z <= smallest (-1Z) l && greatest 10_000Z l <= 10_000Z
  | Rocks (alluvium, _) -> 0Z < alluvium && alluvium < 1_000_000_001Z && keys
  | Shares -> keys | Villages -> keys | Largest _ -> keys | Listed _ -> keys | Stage _ -> keys | Mean _ -> keys | Intensity _ -> keys
let[@def] limit_fits (r : request) : bool =
  match r with
  | Shares -> true | Villages -> true | Rocks _ -> true
  | Largest enough -> fraction_fits enough | Listed least -> fraction_fits least | Yield known -> fraction_fits known | Stage enough -> fraction_fits enough
  | Mean (enough, _) -> fraction_fits enough | Intensity (enough, _, _) -> fraction_fits enough
let (numbers_fit_is @ total) (r : request) (l : polygon list) : {u : unit | (if numbers_right r l then numbers_fit r l else not (numbers_fit r l)) && (if is_limit (limit r) then limit_fits r else not (limit_fits r))} =
  numbers_right_def r l; limit_def r; is_limit_def (limit r); zero_def (); numbers_fit_def r l; limit_fits_def r; fraction_fits_def (limit r); extremes 0Z 1_000_000_000Z l; extremes (-1Z) 10_000Z l

(* {1 Villages} *)

(* A village of half a square metre or more has a line, with its square metres and the share of its exact area. *)
let[@def] rec village_lines_plain (w : fraction) (l : met list) (out : village list) : bool =
  match l with
  | [] -> (match out with [] -> true | _ -> false)
  | m :: later ->
    if m.amount.n < 5_000Z * m.amount.d then village_lines_plain w later out
    else
      (match out with
       | [] -> false
       | v :: rest -> v.village = m.of_key && rounded v.metres m.amount.n (10_000Z * m.amount.d) && part_is v.its_share 1_000_000Z m.amount w && village_lines_plain w later rest)
let rec (village_lines_from @ total) (w : fraction) (l : met list) (out : {o : village list | villages_say w l o}) : {u : unit | village_lines_plain w l out} =
  villages_say_def w l out; village_lines_plain_def w l out;
  match l with
  | [] -> ()
  | m :: later ->
    if 2Z * m.amount.n < 10_000Z * m.amount.d then village_lines_from w later out
    else match out with [] -> () | v :: rest -> rounded_is v.metres m.amount.n (10_000Z * m.amount.d); part_from_share v.its_share m.amount w; village_lines_from w later rest

let[@def] villages_plain (m : measure) (f : figures) : bool =
  match f with Villages_are r -> rounded r.square_metres m.whole.n (10_000Z * m.whole.d) && village_lines_plain m.whole m.each r.villages && double_plain r.villages_double m | _ -> false
let (villages_plain_right @ total) (m : {m : measure | sound m && 0Z < m.whole.n}) (f : {f : figures | area_list_says m f}) : {u : unit | villages_plain m f} =
  area_list_says_def m f; villages_plain_def m f;
  match f with Villages_are r -> rounded_is r.square_metres m.whole.n (10_000Z * m.whole.d); village_lines_from m.whole m.each r.villages; double_from r.villages_double m | _ -> ()

(* {1 Yield} *)

let (alike_whole @ total) (a : fraction) (b : {b : fraction | alike a b && 0Z < a.n}) : {u : unit | 0Z < b.n} = alike_def a b; above_0 a.n b.d; if b.n = 0Z then () else ()
(* The limit is reached by an area however it is written. *)
let (given_other @ total) (limit : fraction) (a : fraction) (b : {b : fraction | alike a b}) (w : fraction) (is_given : {g : bool | if g then a.n <> 0Z && at_least limit a w else a.n = 0Z || not (at_least limit a w)}) :
    {u : unit | given_when limit b w is_given} =
  alike_def a b; at_least_def limit a w; at_least_def limit b w; beside_is limit b w; given_when_def limit b w is_given;
  let g = limit.n * w.n in let h = w.d * limit.d in
  let _ : {u : unit | limit.n * (a.d * w.n) = g * a.d && a.n * w.d * limit.d = h * a.n && limit.n * (b.d * w.n) = g * b.d && b.n * w.d * limit.d = h * b.n} = () in
  let _ : {u : unit | h * a.n * b.d = h * b.n * a.d && g * a.d * b.d = g * b.d * a.d} = () in
  (if b.n = 0Z then (if a.n = 0Z then () else above_0 a.n b.d) else if a.n = 0Z then above_0 b.n a.d else ());
  if g * a.d <= h * a.n then begin grow (g * a.d) (h * a.n) b.d; cut (g * b.d) (h * b.n) a.d end
  else if g * b.d <= h * b.n then begin grow (g * b.d) (h * b.n) a.d; cut (g * a.d) (h * a.n) b.d end else ()

(* Area times yield of each polygon that is met, by its place. *)
let[@def] rec yield_total (layer : polygon list) (l : met list) : fraction = match l with [] -> nil () | m :: later -> add { n = m.amount.n * nth m.of_key layer; d = m.amount.d } (yield_total layer later)
let rec (yield_total_from @ total) (layer : polygon list) (l : {l : met list | sized l && placed 0Z 1Z layer l}) : {u : unit | alike (weighted layer l) (yield_total layer l)} =
  weighted_def layer l; yield_total_def layer l; sized_def l; placed_def 0Z 1Z layer l; alike_nil ();
  match l with
  | [] -> ()
  | m :: later -> yield_total_from layer later; nth_is m.of_key layer; sign m.amount.n (nth m.of_key layer); alike_add { n = m.amount.n * nth m.of_key layer; d = m.amount.d } (weighted layer later) (yield_total layer later)

let[@def] yield_plain (known : fraction) (layer : polygon list) (m : measure) (f : figures) : bool =
  match f with
  | Yield_is r ->
    let sum = yield_total layer m.each in
    part_is r.over_whole 100Z sum m.whole && part_is r.known_share 1_000_000Z m.cover m.whole && double_plain r.double_too m
    && given_when known m.cover m.whole (match r.over_known with None -> false | Some _ -> true) && (match r.over_known with None -> true | Some q -> part_is q 100Z sum (add_up m.each))
  | _ -> false
let (yield_plain_right @ total) (known : fraction) (layer : polygon list) (m : {m : measure | sound m && 0Z < m.whole.n && mets_come m.each (by_position 0Z 1Z layer)}) (f : {f : figures | yield_says known layer m f}) :
    {u : unit | yield_plain known layer m f} =
  yield_says_def known layer m f; yield_plain_def known layer m f; sound_parts m; sound_keys m.cover 0Z m.each 0Z; all_placed 0Z 1Z layer m.cover 0Z m.each;
  let by = by_place 1Z layer m.each in let was = weighted layer m.each in let sum = yield_total layer m.each in let w = m.whole in
  place_right 1Z layer m.cover m.each; from_one layer m.each; yield_total_from layer m.each; alike_self w; alike_self m.cover;
  match f with
  | Yield_is r ->
    mean_same r.over_whole 100Z by was w; part_from_mean r.over_whole 100Z was w; part_other r.over_whole 100Z was w sum w; part_from_share r.known_share m.cover w; double_from r.double_too m;
    given_other known m.cover m.cover w (match r.over_known with None -> false | Some _ -> true);
    (match r.over_known with
     | None -> ()
     | Some q ->
       let t = total m.each in total_sign w m.each; at_most_def m.cover t; above_0 m.cover.n t.d; alike_total w m.each; alike_whole t (add_up m.each);
       mean_same q 100Z by was t; part_from_mean q 100Z was t; part_other q 100Z was t sum (add_up m.each))
  | _ -> ()

(* {1 Values of a map} *)

(* Row 0 is the first one in the text and lies in the north, and column 0 lies in the west. *)
let[@def] rec row_number (r : t) (rows : t list list) : t list = match rows with [] -> [] | row :: later -> if r = 0Z then row else row_number (r - 1Z) later
let[@def] rec entry (c : t) (row : t list) : t = match row with [] -> -1Z | v :: later -> if c = 0Z then v else entry (c - 1Z) later
let[@def] look (m : raster) (p : pixel) : t = entry p.column (row_number p.row m.values)
let rec (row_number_is @ total) (r : {r : t | 0Z <= r}) (rows : t list list) : {u : unit | row_number r rows === row_at r rows} =
  row_number_def r rows; row_at_def r rows; match rows with [] -> () | _ :: later -> if r = 0Z then () else row_number_is (r - 1Z) later
let rec (entry_is @ total) (c : {c : t | 0Z <= c}) (row : t list) : {u : unit | entry c row = item_at c row} =
  entry_def c row; item_at_def c row; match row with [] -> () | _ :: later -> if c = 0Z then () else entry_is (c - 1Z) later
let (look_is @ total) (m : {m : raster | has_pixels m}) (p : {p : pixel | 0Z <= p.row && p.row < m.of_grid.rows && 0Z <= p.column && p.column < m.of_grid.columns}) : {u : unit | look m p = value_of m p} =
  look_def m p; value_at_def m p; row_number_is p.row m.values; entry_is p.column (row_at p.row m.values); value_right m p

(* {1 Mean} *)

let[@def] rec valued (m : raster) (l : pixel list) : fraction = match l with [] -> nil () | p :: later -> if look m p < 0Z then valued m later else add p.inside_it (valued m later)
let[@def] rec value_total (m : raster) (l : pixel list) : fraction =
  match l with [] -> nil () | p :: later -> let v = look m p in if v < 0Z then value_total m later else add { n = p.inside_it.n * v; d = p.inside_it.d } (value_total m later)
let rec (values_from @ total) (m : {m : raster | has_pixels m}) (l : {l : pixel list | on_grid m.of_grid l && each_pixel l}) : {u : unit | alike (with_value m l) (valued m l) && alike (value_sum m l) (value_total m l)} =
  on_grid_def m.of_grid l; each_pixel_def l; with_value_def m l; value_sum_def m l; valued_def m l; value_total_def m l; alike_nil ();
  match l with
  | [] -> ()
  | p :: later ->
    values_from m later; look_is m p; let v = look m p in times_of_def v p.inside_it;
    if v < 0Z then () else begin sign p.inside_it.n v; alike_add p.inside_it (with_value m later) (valued m later); alike_add { n = p.inside_it.n * v; d = p.inside_it.d } (value_sum m later) (value_total m later) end
let (alike_times @ total) (v : {v : t | 0Z < v}) (a : fraction) (b : {b : fraction | alike a b}) : {u : unit | alike { n = a.n * v; d = a.d } { n = b.n * v; d = b.d }} =
  let x = { n = a.n * v; d = a.d } in let y = { n = b.n * v; d = b.d } in alike_def a b; alike_def x y; sign a.n v; sign b.n v; let _ : {u : unit | a.n * v * b.d = a.n * b.d * v && b.n * v * a.d = b.n * a.d * v} = () in ()

let[@def] mean_plain (enough : fraction) (m : raster) (whole : fraction) (l : pixel list) (f : figures) : bool =
  match f with
  | Mean_is r ->
    let known = valued m l in
    part_is r.known_part 1_000_000Z known whole && given_when enough known whole (match r.mean with None -> false | Some _ -> true)
    && (match r.mean with None -> true | Some q -> part_is q 10_000Z (value_total m l) { n = known.n * m.per; d = known.d })
  | _ -> false
let (mean_plain_right @ total) (enough : fraction) (m : {m : raster | has_pixels m}) (whole : whole) (l : {l : pixel list | on_grid m.of_grid l && each_pixel l})
    (f : {f : figures | Maps.mean_says enough m whole l f}) : {u : unit | mean_plain enough m whole l f} =
  Maps.mean_says_def enough m whole l f; mean_plain_def enough m whole l f; values_from m l; has_pixels_def m; alike_self whole; let k = with_value m l in let k' = valued m l in
  match f with
  | Mean_is r ->
    part_from_share r.known_part k whole; part_other r.known_part 1_000_000Z k whole k' whole; given_other enough k k' whole (match r.mean with None -> false | Some _ -> true);
    (match r.mean with
     | None -> ()
     | Some q ->
       let a = { n = k.n * m.per; d = k.d } in let b = { n = k'.n * m.per; d = k'.d } in above_0 k.n m.per; alike_times m.per k k'; alike_whole a b;
       part_from_mean q 10_000Z (value_sum m l) a; part_other q 10_000Z (value_sum m l) a (value_total m l) b)
  | _ -> ()

(* {1 Land cover} *)

let[@def] one_to_13 (c : t) : bool =
  c = 1Z || c = 2Z || c = 3Z || c = 4Z || c = 5Z || c = 6Z || c = 7Z || c = 8Z || c = 9Z || c = 10Z || c = 11Z || c = 12Z || c = 13Z
let[@def] harvests (c : t) : t = if c = 8Z then 1Z else if c = 9Z then 1Z else if c = 10Z then 2Z else if c = 11Z then 3Z else 0Z
let[@def] rec any_harvest (maps : raster list) (p : pixel) : bool = match maps with [] -> false | m :: later -> 1Z <= harvests (look m p) || any_harvest later p
(* With a gap counted as 0 every pixel counts, and else those with a code in this year. *)
let[@def] counts (gap : gap) (m : raster) (p : pixel) : bool = match gap with Zero -> true | Known -> one_to_13 (look m p)

let[@def] rec coded (m : raster) (l : pixel list) : fraction = match l with [] -> nil () | p :: later -> if one_to_13 (look m p) then add p.inside_it (coded m later) else coded m later
let[@def] rec farmed (gap : gap) (m : raster) (maps : raster list) (l : pixel list) : fraction =
  match l with [] -> nil () | p :: later -> if counts gap m p && any_harvest maps p then add p.inside_it (farmed gap m maps later) else farmed gap m maps later
let[@def] rec harvest_total (m : raster) (l : pixel list) : fraction =
  match l with [] -> nil () | p :: later -> add { n = p.inside_it.n * harvests (look m p); d = p.inside_it.d } (harvest_total m later)

let rec (any_harvest_is @ total) (g : grid) (maps : {l : raster list | fit g l}) (p : {p : pixel | 0Z <= p.row && p.row < g.rows && 0Z <= p.column && p.column < g.columns}) :
    {u : unit | 0Z <= crop_years maps p && (if any_harvest maps p then 0Z < crop_years maps p else crop_years maps p = 0Z)} =
  fit_def g maps; any_harvest_def maps p; crop_years_def maps p;
  match maps with [] -> () | m :: later -> any_harvest_is g later p; look_is m p; let v = look m p in harvests_def v; crops_in_def v
let rec (codes_from @ total) (gap : gap) (g : grid) (maps : {l : raster list | fit g l}) (m : {m : raster | has_pixels m && m.of_grid.rows = g.rows && m.of_grid.columns = g.columns})
    (l : {l : pixel list | on_grid g l && each_pixel l}) : {u : unit | alike (covered m l) (coded m l) && alike (cropped gap m maps l) (farmed gap m maps l) && alike (season_sum m l) (harvest_total m l)} =
  on_grid_def g l; each_pixel_def l; covered_def m l; cropped_def gap m maps l; season_sum_def m l; coded_def m l; farmed_def gap m maps l; harvest_total_def m l; alike_nil ();
  match l with
  | [] -> ()
  | p :: later ->
    codes_from gap g maps m later; look_is m p; any_harvest_is g maps p; let v = look m p in let y = p.inside_it in
    harvests_def v; crops_in_def v; one_to_13_def v; land_cover_def v; used_def gap m p; counts_def gap m p; times_of_def (crops_in v) y; sign y.n (harvests v);
    alike_add y (covered m later) (coded m later); alike_add y (cropped gap m maps later) (farmed gap m maps later);
    alike_add { n = y.n * harvests v; d = y.d } (season_sum m later) (harvest_total m later)

let[@def] year_plain (enough : fraction) (gap : gap) (maps : raster list) (whole : fraction) (l : pixel list) (m : raster) (y : year) : bool =
  let known = coded m l in
  part_is y.known_is 1_000_000Z known whole && given_when enough known whole (match y.crop with None -> false | Some _ -> true)
  && (match y.crop with
      | None -> true
      | Some c -> let crop = farmed gap m maps l in part_is c.crop_share 1_000_000Z crop whole && (if crop.n = 0Z then c.intensity = 0Z else part_is c.intensity 10_000Z (harvest_total m l) crop))
let[@def] rec years_plain (enough : fraction) (gap : gap) (maps : raster list) (whole : fraction) (l : pixel list) (years : raster list) (out : year list) : bool =
  match years, out with [], [] -> true | m :: years, y :: out -> year_plain enough gap maps whole l m y && years_plain enough gap maps whole l years out | _ -> false

let (year_plain_right @ total) (enough : fraction) (gap : gap) (g : grid) (maps : {l : raster list | fit g l}) (whole : whole) (l : {l : pixel list | on_grid g l && each_pixel l})
    (m : {m : raster | has_pixels m && m.of_grid.rows = g.rows && m.of_grid.columns = g.columns}) (y : {y : year | year_says enough gap maps whole l m y}) : {u : unit | year_plain enough gap maps whole l m y} =
  let k = covered m l in let k' = coded m l in let e = cropped gap m maps l in let e' = farmed gap m maps l in
  year_says_def enough gap maps whole l m y; year_plain_def enough gap maps whole l m y; codes_from gap g maps m l; alike_self whole;
  part_from_share y.known_is k whole; part_other y.known_is 1_000_000Z k whole k' whole; given_other enough k k' whole (match y.crop with None -> false | Some _ -> true);
  match y.crop with
  | None -> ()
  | Some c ->
    part_from_share c.crop_share e whole; part_other c.crop_share 1_000_000Z e whole e' whole; alike_def e e';
    if e.n = 0Z then (if e'.n = 0Z then () else above_0 e'.n e.d)
    else begin alike_whole e e'; part_from_mean c.intensity 10_000Z (season_sum m l) e; part_other c.intensity 10_000Z (season_sum m l) e (harvest_total m l) e' end
let rec (years_plain_right @ total) (enough : fraction) (gap : gap) (g : grid) (maps : {l : raster list | fit g l}) (whole : whole) (l : {l : pixel list | on_grid g l && each_pixel l})
    (part : {p : raster list | fit g p}) (out : {o : year list | each_year enough gap maps whole l part o}) : {u : unit | years_plain enough gap maps whole l part out} =
  fit_def g part; each_year_def enough gap maps whole l part out; years_plain_def enough gap maps whole l part out;
  match part, out with m :: later, y :: rest -> year_plain_right enough gap g maps whole l m y; years_plain_right enough gap g maps whole l later rest | _ -> ()

(* {1 The largest, lists, rocks and stages} *)

let[@def] is_empty (l : met list) : bool = match l with [] -> true | _ -> false
(* The line of the key that comes first, with its area and share, and the tie. A key that is not met has the area 0. *)
let[@def] top_plain (s : surface) (m : measure) (x : line) (tie : bool) : bool =
  let a = area_at x.key_is m.each in 0Z < a.n && comes_first x.key_is a m.each && tie_counts m.each a tie && line_plain s m.whole x.key_is a x
let (top_from @ total) (s : surface) (m : {m : measure | sound m && 0Z < m.whole.n}) (x : line) (tie : {t : bool | let a = find x.key_is m.each in top_says m.each x.key_is a t && line_is s m.whole x.key_is a x}) :
    {u : unit | top_plain s m x tie} =
  let k = x.key_is in let a = find k m.each in top_plain_def s m x tie; top_says_def m.each k a tie; sound_parts m; sound_keys m.cover 0Z m.each 0Z; area_at_is k m.each;
  has_sized k a m.each; first_from k a m.each; tie_right k a tie m.each; line_from s m.whole k a x

let[@def] largest_plain (s : surface) (enough : fraction) (m : measure) (f : figures) : bool =
  match f with
  | Largest_is None -> is_empty m.each
  | Largest_is (Some x) -> top_plain s m x.most_is x.most_tie && given_when enough (area_at x.most_is.key_is m.each) m.whole x.is_enough
  | _ -> false
let (largest_plain_right @ total) (s : surface) (enough : fraction) (m : {m : measure | sound m && 0Z < m.whole.n}) (f : {f : figures | largest_says s enough m f}) : {u : unit | largest_plain s enough m f} =
  largest_says_def s enough m f; largest_plain_def s enough m f; is_empty_def m.each;
  match f with
  | Largest_is (Some x) ->
    let k = x.most_is.key_is in let a = find k m.each in top_from s m x.most_is x.most_tie; top_plain_def s m x.most_is x.most_tie; area_at_is k m.each; beside_is enough a m.whole; given_when_def enough a m.whole x.is_enough
  | _ -> ()

(* Every line has a key that is met and whose share is at the limit or above it, with its area and share, and comes before
   the next one. So no key has two lines, and as there are as many lines as such keys, none is left out. *)
let[@def] rec lines_in_order (s : surface) (least : fraction) (w : fraction) (all : met list) (lines : line list) : bool =
  match lines with
  | [] -> true
  | x :: later ->
    let a = area_at x.key_is all in
    given_when least a w true && line_plain s w x.key_is a x && (match later with [] -> true | y :: _ -> precedes a x.key_is (area_at y.key_is all) y.key_is) && lines_in_order s least w all later
let rec (lines_in_order_from @ total) (s : surface) (least : fraction) (w : fraction) (all : met list) (lines : {x : line list | lines_reach s least w all x && lines_fall all x}) : {u : unit | lines_in_order s least w all lines} =
  lines_reach_def s least w all lines; lines_fall_def all lines; lines_in_order_def s least w all lines;
  match lines with
  | [] -> ()
  | x :: later ->
    let k = x.key_is in let a = find k all in area_at_is k all; line_from s w k a x; beside_is least a w; given_when_def least a w true; leads_line_def all x later; lines_in_order_from s least w all later;
    (match later with [] -> () | y :: _ -> let b = find y.key_is all in area_at_is y.key_is all; beats_def a k b y.key_is; precedes_def a k b y.key_is; same_size_def a b)

let[@def] rec how_many_lines (l : line list) : t = match l with [] -> 0Z | _ :: later -> 1Z + how_many_lines later
let rec (none_after @ total) (least : part_of_one) (w : whole) (x : {x : sized | not (at_least least x.amount w)}) (l : {l : met list | sized l && falling l && leads x l}) : {u : unit | reaching least w l = 0Z} =
  sized_def l; falling_def l; leads_def x l; reaching_def least w l;
  match l with
  | [] -> ()
  | m :: later -> beats_def x.amount x.of_key m.amount m.of_key; beside_is least m.amount w; (if at_least least m.amount w then reach_up least w m x else ()); none_after least w m later
let rec (put_reaching @ total) (least : fraction) (w : fraction) (m : met) (l : met list) : {u : unit | reaching least w (put m l) = reaching least w (m :: l)} =
  put_def m l; reaching_def least w l; reaching_def least w (put m l); reaching_def least w (m :: l); match l with [] -> () | x :: later -> put_reaching least w m later; reaching_def least w (m :: later)
let rec (ranked_reaching @ total) (least : fraction) (w : fraction) (l : met list) : {u : unit | reaching least w (ranked l) = reaching least w l} =
  ranked_def l; reaching_def least w l; match l with [] -> () | m :: later -> ranked_reaching least w later; put_reaching least w m (ranked later); reaching_def least w (m :: ranked later)
let rec (down_counted @ total) (s : surface) (least : part_of_one) (w : whole) (r : {r : met list | sized r && falling r}) : {u : unit | how_many_lines (lines_of s w (down_to least w r)) = reaching least w r} =
  sized_def r; falling_def r; down_to_def least w r; lines_of_def s w (down_to least w r); how_many_lines_def (lines_of s w (down_to least w r)); reaching_def least w r;
  match r with
  | [] -> ()
  | m :: later -> reach_is least m.amount w; beside_is least m.amount w; if reaches least m.amount w then down_counted s least w later else none_after least w m later

let[@def] list_plain (s : surface) (least : fraction) (m : measure) (f : figures) : bool =
  match f with List_is l -> how_many_lines l = reaching least m.whole m.each && lines_in_order s least m.whole m.each l | _ -> false
let (list_plain_right @ total) (s : surface) (least : part_of_one) (m : {m : measure | sound m && 0Z < m.whole.n && listed_says s least m (list_of s least m)}) : {u : unit | list_plain s least m (list_of s least m)} =
  list_of_def s least m; list_plain_def s least m (list_of s least m); listed_says_def s least m (list_of s least m); sound_parts m; sound_keys m.cover 0Z m.each 0Z; ranked_keeps m.each 0Z { n = 0Z; d = 1Z };
  ranked_reaching least m.whole m.each; down_counted s least m.whole (ranked m.each);
  let l = lines_of s m.whole (down_to least m.whole (ranked m.each)) in list_says_def s least m.whole m.each l; lines_in_order_from s least m.whole m.each l

(* One of [part] has the number [key] at its place and comes first, and the tie is counted. *)
let[@def] rec rock_on_top (layer : polygon list) (all : met list) (key : t) (tie : bool) (part : met list) : bool =
  match part with [] -> false | m :: later -> (nth m.of_key layer = key && comes_first m.of_key m.amount all && tie_counts all m.amount tie) || rock_on_top layer all key tie later
let rec (rock_on_top_is @ total) (layer : polygon list) (all : {l : met list | sized l && differ l}) (key : t) (tie : bool) (cover : fraction) (last : {l : t | 0Z <= l})
    (part : {p : met list | each_sound cover last p && top_number layer all key tie p}) : {u : unit | rock_on_top layer all key tie part} =
  top_number_def layer all key tie part; rock_on_top_def layer all key tie part; each_sound_def cover last part;
  match part with
  | [] -> ()
  | m :: later ->
    if top_says all m.of_key m.amount tie && number_at m.of_key layer = key then begin nth_is m.of_key layer; tie_right m.of_key m.amount tie all; top_says_def all m.of_key m.amount tie; first_from m.of_key m.amount all end
    else rock_on_top_is layer all key tie cover m.of_key later

(* The line of the dominant rock has the area of the rock, also where it is that of the largest single polygon. Class 1 is
   alluvium, 2 every other rock, and 0 is without a rock. *)
let[@def] rocks_plain (s : surface) (alluvium : t) (by : by) (layer : polygon list) (m : measure) (single : measure) (f : figures) : bool =
  match f with
  | Rocks_are r ->
    all_lines_plain s m.whole m.each r.rocks && open_plain r.none m.cover m.whole && double_plain r.rocks_double m
    && (match r.dominant with
        | None -> r.rock_class = 0Z && is_empty (match by with Rock -> m.each | Polygon -> single.each)
        | Some x ->
          let k = x.rock.key_is in
          (if r.rock_class = 1Z then k = alluvium else r.rock_class = 2Z && k <> alluvium)
          && (match by with Rock -> top_plain s m x.rock x.rock_tie | Polygon -> line_plain s m.whole k (area_at k m.each) x.rock && rock_on_top layer single.each k x.rock_tie single.each))
  | _ -> false
let (rocks_plain_right @ total) (s : surface) (alluvium : t) (by : by) (layer : polygon list) (m : {m : measure | sound m && 0Z < m.whole.n}) (single : {m : measure | sound m && 0Z < m.whole.n})
    (f : {f : figures | rocks_say s alluvium by layer m single f}) : {u : unit | rocks_plain s alluvium by layer m single f} =
  rocks_say_def s alluvium by layer m single f; rocks_plain_def s alluvium by layer m single f; sound_parts m; sound_parts single; sound_keys single.cover 0Z single.each 0Z; is_empty_def m.each; is_empty_def single.each;
  match f with
  | Rocks_are r ->
    all_lines_from s m.whole m.each r.rocks; open_from r.none m.cover m.whole; double_from r.rocks_double m;
    (match r.dominant with
     | None -> ()
     | Some x ->
       let k = x.rock.key_is in area_at_is k m.each; line_from s m.whole k (find k m.each) x.rock;
       (match by with Rock -> top_from s m x.rock x.rock_tie | Polygon -> rock_on_top_is layer single.each k x.rock_tie single.cover 0Z single.each))
  | _ -> ()

let rec (none_reaching @ total) (enough : fraction) (w : fraction) (l : {l : met list | none_reaches enough w l}) : {u : unit | reaching enough w l = 0Z} =
  none_reaches_def enough w l; reaching_def enough w l; match l with [] -> () | m :: later -> beside_is enough m.amount w; none_reaching enough w later

(* A stage is given when a polygon reaches the limit, whatever its class is, and the class is that of the polygon. *)
let[@def] stage_plain (s : surface) (enough : fraction) (layer : polygon list) (m : measure) (f : figures) : bool =
  match f with
  | Stage_is None -> reaching enough m.whole m.each = 0Z
  | Stage_is (Some x) -> 1Z <= reaching enough m.whole m.each && top_plain s m x.stage_line x.stage_tie && x.stage_class = nth x.stage_line.key_is layer
  | _ -> false
let (stage_plain_right @ total) (s : surface) (enough : fraction) (layer : polygon list) (m : {m : measure | sound m && 0Z < m.whole.n}) (f : {f : figures | stage_says s enough layer m f}) :
    {u : unit | stage_plain s enough layer m f} =
  stage_says_def s enough layer m f; stage_plain_def s enough layer m f; sound_parts m;
  match f with
  | Stage_is None -> none_reaching enough m.whole m.each
  | Stage_is (Some x) ->
    let k = x.stage_line.key_is in let a = find k m.each in top_from s m x.stage_line x.stage_tie; top_says_def m.each k a x.stage_tie;
    reaching_has enough m.whole m.each { of_key = k; amount = a }; key_above k a m.cover 0Z m.each; nth_is k layer
  | _ -> ()
