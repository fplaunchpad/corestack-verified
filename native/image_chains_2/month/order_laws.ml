(* The two orders of the means. A corner is the mean of its numbers, each the mean over the images of the day. The other way is the mean over the images, each the mean of
   its numbers. When each number is there in all images of the day or in none, both are the same fraction. *)
open Bigint
open Word_spec
open Chain_spec
open Plain_forest
open Weather_laws
open Plain_scene
open Corner_laws

(* {1 The other way} *)

(* One image: how many of its numbers from place [j] up to [n] are there, and what they add up to. *)
let[@def] one_there (j : t) (k : t) (is_right : bool) (is_upper : bool) (w : weather) : t = match number_said j k is_right is_upper w with Some _ -> 1Z | None -> 0Z
let[@def] one_adds (j : t) (k : t) (is_right : bool) (is_upper : bool) (w : weather) : t = match number_said j k is_right is_upper w with Some v -> v | None -> 0Z
let[@def] rec image_known (k : t) (is_right : bool) (is_upper : bool) (w : weather) (j : t) (n : t) : t = if n <= j then 0Z else one_there j k is_right is_upper w + image_known k is_right is_upper w (j + 1Z) n
[@@decreases if n <= j then 0Z else n - j]
let[@def] rec image_adds (k : t) (is_right : bool) (is_upper : bool) (w : weather) (j : t) (n : t) : t = if n <= j then 0Z else one_adds j k is_right is_upper w + image_adds k is_right is_upper w (j + 1Z) n
[@@decreases if n <= j then 0Z else n - j]
let[@def] rec images_told (time : t) (k : t) (is_right : bool) (is_upper : bool) (n : t) (l : weather list) : part list =
  match l with
  | [] -> []
  | w :: r -> let m = images_told time k is_right is_upper n r in if in_day time w.given_at then { heavy = 1Z; adds = image_adds k is_right is_upper w 0Z n; known = image_known k is_right is_upper w 0Z n } :: m else m
let[@def] other_corner (c : chain) (time : t) (k : t) (is_right : bool) (is_upper : bool) : part =
  let l = images_told time k is_right is_upper (c.side * c.side) c.weathers in { heavy = (corner c time k is_right is_upper).heavy; adds = excess 0Z l; known = members_known l * unders l }
let[@def] rec days_in (time : t) (l : weather list) : t = match l with [] -> 0Z | w :: r -> days_in time r + (if in_day time w.given_at then 1Z else 0Z)
(* Each number from place [j] up to [n] is there in all images of the day among [r], or in none. In which of the two cases it is, [c] says. *)
let[@def] rec steady (c : chain) (time : t) (k : t) (is_right : bool) (is_upper : bool) (j : t) (n : t) (r : weather list) : bool =
  n <= j || (known_days time j k is_right is_upper r = (if known_days time j k is_right is_upper c.weathers = 0Z then 0Z else days_in time r) && steady c time k is_right is_upper (j + 1Z) n r)
[@@decreases if n <= j then 0Z else n - j]

(* {1 Means of equally many} *)

(* Each part has the weight 1 and [m] images, or none and adds nothing. *)
let[@def] rec all_of (m : t) (l : part list) : bool = match l with [] -> true | p :: r -> p.heavy = 1Z && (p.known = m || p.known = 0Z) && (p.known <> 0Z || p.adds = 0Z) && all_of m r
let[@def] rec added (l : part list) : t = match l with [] -> 0Z | p :: r -> p.adds + added r
let rec (even_mean @ total) (m : {m : t | 0Z < m}) (l : {l : part list | all_of m l}) : {u : unit | excess 0Z l * m = unders l * added l} =
  all_of_def m l; added_def l; excess_def 0Z l; unders_def l;
  match l with
  | [] -> ()
  | p :: r -> even_mean m r; if p.known = 0Z then () else begin let e = excess 0Z r in let u = unders r in let a = p.adds in let s = added r in
      let _ : {ok : unit | (1Z * (a - 0Z * m) * u + m * e) * m = m * (a * u) + m * (e * m)} = () in let _ : {ok : unit | m * u * (a + s) = m * (a * u) + m * (u * s)} = () in () end

(* {1 One image more} *)

let rec (known_none @ total) (time : t) (j : t) (k : t) (is_right : bool) (is_upper : bool) (l : weather list) :
    {u : unit | let n = known_days time j k is_right is_upper l in 0Z <= n && n <= days_in time l && (n <> 0Z || total_days time j k is_right is_upper l = 0Z)} =
  known_days_def time j k is_right is_upper l; total_days_def time j k is_right is_upper l; days_in_def time l; match l with [] -> () | _ :: r -> known_none time j k is_right is_upper r
let rec (image_none @ total) (k : t) (is_right : bool) (is_upper : bool) (w : weather) (j : t) (n : t) : {u : unit | let m = image_known k is_right is_upper w j n in 0Z <= m && (m <> 0Z || image_adds k is_right is_upper w j n = 0Z)} =
  image_known_def k is_right is_upper w j n; image_adds_def k is_right is_upper w j n; one_there_def j k is_right is_upper w; one_adds_def j k is_right is_upper w; if n <= j then () else image_none k is_right is_upper w (j + 1Z) n
[@@decreases if n <= j then 0Z else n - j]
let rec (steady_step @ total) (c : chain) (time : t) (k : t) (is_right : bool) (is_upper : bool) (j : t) (n : t) (w : weather) (r : {r : weather list | steady c time k is_right is_upper j n (w :: r)}) :
    {u : unit | steady c time k is_right is_upper j n r && (not (in_day time w.given_at) || image_known k is_right is_upper w j n = members_known (members c time k is_right is_upper j n))} =
  steady_def c time k is_right is_upper j n (w :: r); steady_def c time k is_right is_upper j n r; let l = members c time k is_right is_upper j n in members_def c time k is_right is_upper j n; members_known_def l; image_known_def k is_right is_upper w j n;
  if n <= j then () else begin one_there_def j k is_right is_upper w; known_days_def time j k is_right is_upper (w :: r); days_in_def time (w :: r); known_none time j k is_right is_upper r; steady_step c time k is_right is_upper (j + 1Z) n w r end
[@@decreases if n <= j then 0Z else n - j]
let rec (images_even @ total) (c : chain) (time : t) (k : t) (is_right : bool) (is_upper : bool) (n : t) (r : {r : weather list | steady c time k is_right is_upper 0Z n r}) :
    {u : unit | let m = members_known (members c time k is_right is_upper 0Z n) in let l = images_told time k is_right is_upper n r in all_of m l && members_known l = (if m = 0Z then 0Z else days_in time r)} =
  let l = images_told time k is_right is_upper n r in images_told_def time k is_right is_upper n r; all_of_def (members_known (members c time k is_right is_upper 0Z n)) l; members_known_def l; days_in_def time r;
  match r with [] -> () | w :: s -> steady_step c time k is_right is_upper 0Z n w s; image_none k is_right is_upper w 0Z n; images_even c time k is_right is_upper n s
let rec (numbers_even @ total) (c : chain) (time : t) (k : t) (is_right : bool) (is_upper : bool) (j : t) (n : {n : t | steady c time k is_right is_upper j n c.weathers}) : {u : unit | all_of (days_in time c.weathers) (members c time k is_right is_upper j n)} =
  steady_def c time k is_right is_upper j n c.weathers; let l = members c time k is_right is_upper j n in members_def c time k is_right is_upper j n; all_of_def (days_in time c.weathers) l;
  if n <= j then () else begin known_none time j k is_right is_upper c.weathers; numbers_even c time k is_right is_upper (j + 1Z) n end
[@@decreases if n <= j then 0Z else n - j]

(* {1 The same sum, by rows and by columns} *)

let[@def] rec totals (time : t) (k : t) (is_right : bool) (is_upper : bool) (l : weather list) (j : t) (n : t) : t = if n <= j then 0Z else total_days time j k is_right is_upper l + totals time k is_right is_upper l (j + 1Z) n
[@@decreases if n <= j then 0Z else n - j]
let rec (by_numbers @ total) (c : chain) (time : t) (k : t) (is_right : bool) (is_upper : bool) (j : t) (n : t) : {u : unit | added (members c time k is_right is_upper j n) = totals time k is_right is_upper c.weathers j n} =
  members_def c time k is_right is_upper j n; added_def (members c time k is_right is_upper j n); totals_def time k is_right is_upper c.weathers j n; if n <= j then () else by_numbers c time k is_right is_upper (j + 1Z) n
[@@decreases if n <= j then 0Z else n - j]
let rec (row_more @ total) (time : t) (k : t) (is_right : bool) (is_upper : bool) (w : weather) (r : weather list) (j : t) (n : t) :
    {u : unit | totals time k is_right is_upper (w :: r) j n = totals time k is_right is_upper r j n + (if in_day time w.given_at then image_adds k is_right is_upper w j n else 0Z)} =
  totals_def time k is_right is_upper (w :: r) j n; totals_def time k is_right is_upper r j n; image_adds_def k is_right is_upper w j n; one_adds_def j k is_right is_upper w; total_days_def time j k is_right is_upper (w :: r); if n <= j then () else row_more time k is_right is_upper w r (j + 1Z) n
[@@decreases if n <= j then 0Z else n - j]
let rec (no_rows @ total) (time : t) (k : t) (is_right : bool) (is_upper : bool) (j : t) (n : t) : {u : unit | totals time k is_right is_upper [] j n = 0Z} =
  totals_def time k is_right is_upper [] j n; total_days_def time j k is_right is_upper []; if n <= j then () else no_rows time k is_right is_upper (j + 1Z) n
[@@decreases if n <= j then 0Z else n - j]
let rec (by_images @ total) (time : t) (k : t) (is_right : bool) (is_upper : bool) (n : t) (l : weather list) : {u : unit | added (images_told time k is_right is_upper n l) = totals time k is_right is_upper l 0Z n} =
  images_told_def time k is_right is_upper n l; added_def (images_told time k is_right is_upper n l); match l with [] -> no_rows time k is_right is_upper 0Z n | w :: r -> row_more time k is_right is_upper w r 0Z n; by_images time k is_right is_upper n r

(* {1 So both are one fraction} *)

let (crossed @ total) (e : t) (f : t) (u : t) (v : t) (s : t) (m : t) (n : {n : t | e * n = u * s && f * m = v * s}) : {ok : unit | e * (n * v) = f * (m * u)} =
  let _ : {ok : unit | e * (n * v) = e * n * v && f * (m * u) = f * m * u} = () in let _ : {ok : unit | u * s * v = v * s * u} = () in ()
let rec (counts_up @ total) (l : part list) : {u : unit | 0Z <= members_known l} = members_known_def l; match l with [] -> () | _ :: r -> counts_up r
let rec (none_there @ total) (m : t) (l : {l : part list | all_of m l && members_known l = 0Z}) : {u : unit | excess 0Z l = 0Z} =
  all_of_def m l; members_known_def l; excess_def 0Z l; match l with [] -> () | p :: r -> counts_up r; none_there m r
let rec (days_up @ total) (time : t) (l : weather list) : {u : unit | 0Z <= days_in time l} = days_in_def time l; match l with [] -> () | _ :: r -> days_up time r
let rec (unders_up @ total) (m : {m : t | 0Z <= m}) (l : {l : part list | all_of m l}) : {u : unit | 0Z < unders l} =
  all_of_def m l; unders_def l; match l with [] -> () | p :: r -> unders_up m r; if p.known = 0Z then () else up_product p.known (unders r)
let rec (no_days @ total) (l : {l : part list | all_of 0Z l}) : {u : unit | members_known l = 0Z} = all_of_def 0Z l; members_known_def l; match l with [] -> () | _ :: r -> no_days r
let (both_orders @ total) (c : chain) (time : t) (k : t) (is_right : bool) (is_upper : {u : bool | steady c time k is_right u 0Z (c.side * c.side) c.weathers}) :
    {u : unit | let a = corner c time k is_right is_upper in let b = other_corner c time k is_right is_upper in a.adds * b.known = b.adds * a.known && a.heavy = b.heavy && (a.known = 0Z) === (b.known = 0Z)} =
  let n = c.side * c.side in let l = members c time k is_right is_upper 0Z n in let i = images_told time k is_right is_upper n c.weathers in let d = days_in time c.weathers in let m = members_known l in
  corner_def c time k is_right is_upper; other_corner_def c time k is_right is_upper; numbers_even c time k is_right is_upper 0Z n; images_even c time k is_right is_upper n c.weathers; by_numbers c time k is_right is_upper 0Z n; by_images time k is_right is_upper n c.weathers; counts_up l;
  days_up time c.weathers; unders_up d l; unders_up m i;
  if m = 0Z then none_there d l
  else if d = 0Z then no_days l
  else begin even_mean d l; even_mean m i; crossed (excess 0Z l) (excess 0Z i) (unders l) (unders i) (added l) m d; up_product m (unders l); up_product d (unders i) end
