(* The code for the angle in a quarter turn. A table of tangents with 32 binary digits decides nearly all directions in machine numbers. The few that
   lie too close to a limit of it are decided by the bounds of the definition. *)
open Bounds_spec
module B = Bigint

(* {1 Products} *)

let (more @ total) (a : B.t) (b : B.t) (c : {c : B.t | B.( <= ) 0Z c && B.( <= ) a b}) : {u : unit | B.( <= ) (B.mul a c) (B.mul b c)} = let _ : {u : unit | B.( <= ) 0Z (B.mul (B.sub b a) c)} = () in ()
let (much_more @ total) (a : B.t) (b : B.t) (c : {c : B.t | B.( < ) 0Z c && B.( < ) a b}) : {u : unit | B.( < ) (B.mul a c) (B.mul b c)} = let _ : {u : unit | B.( < ) 0Z (B.mul (B.sub b a) c)} = () in ()
let[@def transparent] big (u : unit) : B.t = 4_294_967_296Z

(* {1 The table}  For the angle [s] and a half a number within 2 of its tangent times 2^32, or -1 when that is not certain. *)

let[@def] sine_low (s : B.t) : B.t = B.sub (rise s) (wave_error ())
let[@def] sine_high (s : B.t) : B.t = B.add (rise s) (wave_error ())
let[@def] cosine_low (s : B.t) : B.t = B.sub (run s) (wave_error ())
let[@def] cosine_high (s : B.t) : B.t = B.add (run s) (wave_error ())
let[@def] is_limit (s : int) (v : int) : bool =
  let t = B.of_int s in let w = B.of_int v in
  v = -1 || (0 <= v && v <= 5_000_000_000 && B.( <= ) 0Z (cosine_low t) && B.( < ) (B.mul (big ()) (sine_high t)) (B.mul (B.add w 2Z) (cosine_low t)) && B.( < ) (B.mul (B.sub w 1Z) (cosine_high t)) (B.mul (big ()) (sine_low t)))
let[@def] limit_fits : (int -> int -> bool) = fun s v -> is_limit s v
let (limit_of @ total) (s : int) : {v : int | is_limit s v} =
  let t = B.of_int s in let e = wave_error () in let up = rise t in let over = run t in
  ghost_ (sine_low_def t; sine_high_def t; cosine_low_def t; cosine_high_def t; is_limit_def s (-1));
  let low = B.sub over e in
  if B.( <= ) low 0Z then -1
  else begin
    match B.to_int_opt (B.div (B.mul (big ()) up) over) with
    | None -> -1
    | Some v ->
      let w = B.of_int v in ghost_ (is_limit_def s v);
      if 0 <= v && v <= 5_000_000_000 && B.( < ) (B.mul (big ()) (B.add up e)) (B.mul (B.add w 2Z) low) && B.( < ) (B.mul (B.sub w 1Z) (B.add over e)) (B.mul (big ()) (B.sub up e)) then v else -1 end

(* {1 A quotient with 32 binary digits} *)

let[@def] is_quotient (n : int) (d : int) (x : int) : bool = 0 <= x && x <= 4_294_967_296 && (let x = B.of_int x in B.( <= ) (B.mul x (B.of_int d)) (B.mul (big ()) (B.of_int n)) && B.( < ) (B.mul (big ()) (B.of_int n)) (B.mul (B.add x 1Z) (B.of_int d)))
type part = { whole : int; left : int }
(* n 2^16 = whole d + left. *)
let[@inline] (divide @ total) (n : int) (d : {d : int | 1 <= d && 0 <= n && n <= d && d <= 4_000_000_000_000}) :
    {p : part | 0 <= p.left && p.left < d && 0 <= p.whole && p.whole <= 65_536 && B.mul 65_536Z (B.of_int n) = B.add (B.mul (B.of_int p.whole) (B.of_int d)) (B.of_int p.left)} =
  let whole = Int.Refined.div (65_536 * n) d in let left = Int.Refined.rem (65_536 * n) d in
  ghost_ (if 65_536 < whole then more 65_537Z (B.of_int whole) (B.of_int d) else ()); { whole; left }
let[@inline] (quotient @ total) (n : int) (d : {d : int | 1 <= d && 0 <= n && n <= d && d <= 4_000_000_000_000}) : {x : int | is_quotient n d x} =
  let p = divide n d in let q = divide p.left d in let x = 65_536 * p.whole + q.whole in
  ghost_ (is_quotient_def n d x; if 4_294_967_296 < x then more 4_294_967_297Z (B.of_int x) (B.of_int d) else ()); x

(* {1 What the table decides} *)

(* The direction is beyond the angle, and by more than nothing. *)
let[@def] beyond (s : B.t) (n : B.t) (d : B.t) : bool = B.( < ) (B.mul d (sine_high s)) (B.mul n (cosine_low s))
let[@def] short (s : B.t) (n : B.t) (d : B.t) : bool = B.( < ) (B.mul n (cosine_high s)) (B.mul d (sine_low s))
let (is_beyond @ total) (s : int) (v : {v : int | is_limit s v && v <> -1}) (n : int) (d : {d : int | 1 <= d}) (x : {x : int | is_quotient n d x && v + 2 <= x}) : {u : unit | beyond (B.of_int s) (B.of_int n) (B.of_int d)} =
  let t = B.of_int s in let nn = B.of_int n in let dd = B.of_int d in let c = cosine_low t in let xx = B.of_int x in let w = B.add (B.of_int v) 2Z in is_limit_def s v; is_quotient_def n d x; beyond_def t nn dd;
  (* 2^32 d sine < d (v + 2) cosine <= d x cosine <= 2^32 n cosine *)
  much_more (B.mul (big ()) (sine_high t)) (B.mul w c) dd; more w xx (B.mul c dd); more (B.mul xx dd) (B.mul (big ()) nn) c;
  let _ : {u : unit | B.mul (B.mul w c) dd = B.mul w (B.mul c dd) && B.mul xx (B.mul c dd) = B.mul (B.mul xx dd) c} = () in
  let _ : {u : unit | B.( < ) (B.mul (big ()) (B.mul dd (sine_high t))) (B.mul (big ()) (B.mul nn c))} = () in ()
let (is_short @ total) (s : int) (v : {v : int | is_limit s v && v <> -1}) (n : int) (d : {d : int | 1 <= d}) (x : {x : int | is_quotient n d x && x + 1 <= v - 1}) : {u : unit | short (B.of_int s) (B.of_int n) (B.of_int d)} =
  let t = B.of_int s in let nn = B.of_int n in let dd = B.of_int d in let c = cosine_high t in let xx = B.add (B.of_int x) 1Z in let w = B.sub (B.of_int v) 1Z in is_limit_def s v; is_quotient_def n d x; short_def t nn dd;
  cosine_low_def t; cosine_high_def t; wave_error_def ();
  (* 2^32 n cosine <= (x + 1) d cosine <= (v - 1) d cosine < 2^32 d sine *)
  more (B.mul (big ()) nn) (B.mul xx dd) c; more xx w (B.mul c dd); much_more (B.mul w c) (B.mul (big ()) (sine_low t)) dd;
  let _ : {u : unit | B.mul (B.mul w c) dd = B.mul w (B.mul c dd) && B.mul xx (B.mul c dd) = B.mul (B.mul xx dd) c} = () in
  let _ : {u : unit | B.( < ) (B.mul (big ()) (B.mul nn c)) (B.mul (big ()) (B.mul dd (sine_low t)))} = () in ()

(* The same in the words of the definition, and seen from the other side of the quarter. *)
let (beyond_told @ total) (s : B.t) (n : B.t) (d : {d : B.t | beyond s n d}) : {u : unit | reaches s n d} = beyond_def s n d; reaches_def s n d; sine_high_def s; cosine_low_def s
let (short_told @ total) (s : B.t) (n : {n : B.t | B.( <= ) 0Z n}) (d : {d : B.t | B.( <= ) 0Z d && short s n d}) : {u : unit | misses s n d && not (reaches s n d)} =
  short_def s n d; misses_def s n d; reaches_def s n d; sine_low_def s; cosine_high_def s; wave_error_def (); let r = rise s in let c = run s in
  let _ : {u : unit | B.( <= ) (B.mul d (B.sub r 6_100Z)) (B.mul d (B.add r 6_100Z)) && B.( <= ) (B.mul n (B.sub c 6_100Z)) (B.mul n (B.add c 6_100Z))} = () in ()
let (mirror @ total) (s : B.t) (n : B.t) (d : B.t) : {u : unit | let t = B.sub 89_999Z s in beyond s n d = short t d n && short s n d = beyond t d n} =
  let t = B.sub 89_999Z s in rise_def s; run_def s; rise_def t; run_def t;
  let _ : {u : unit | B.add (B.mul 2Z t) 1Z = B.sub 179_999Z (B.mul 2Z s) && B.sub 179_999Z (B.mul 2Z t) = B.add (B.mul 2Z s) 1Z} = () in
  sine_low_def s; sine_high_def s; cosine_low_def s; cosine_high_def s; sine_low_def t; sine_high_def t; cosine_low_def t; cosine_high_def t; beyond_def s n d; short_def s n d; beyond_def t d n; short_def t d n

(* {1 The tables}  [limits] has the tangents of the angles from 1/2 to 45,001 and a half. [turns] is a guess of the angle for each 65,536th part of the
   tangent, in parts of which 65,536 are a thousandth of a degree. Nothing is known of a guess: what it leads to is tested. *)

type tables = { limits : int iarray; turns : int iarray }
let[@def] any_guess : (int -> int -> bool) = fun _ _ -> true
let[@def] tables_right (t : tables) : bool @ ghost = ghost_ (Fill.every limit_fits t.limits 0 (Iarray.length t.limits))
let (no_tables @ total) (u : unit) : {t : tables | tables_right t} =
  let none : int iarray = [: :] in let t = { limits = none; turns = none } in ghost_ (tables_right_def t; Fill.every_def limit_fits none 0 0); t
let (item_of @ total) (a : int iarray) (i : int) : int = if 0 <= i && i < Iarray.length a then Iarray.Refined.get a i else -1
(* The first place from [low] + 1 to [high] with a tangent above [x], when they grow. *)
let rec (first_above @ total) (a : int iarray) (x : int) (low : int) (high : int) : int =
  if low < 0 || high <= low || 100_000 < high || high - low <= 1 then high
  else begin let m = low + Int.Refined.div (high - low) 2 in if x < item_of a m then first_above a x low m else first_above a x m high end
[@@decreases let a : int = low in let b : int = high in if 0 <= a && a < b && b <= 100_000 then b - a else 0]
let (guess_for @ total) (a : int iarray) (j : int) : int =
  let x = if 0 <= j && j <= 70_000 then 65_536 * j else 0 in
  let s = if x < item_of a 0 then 0 else first_above a x 0 45_001 in
  let high = item_of a s in let low = if s = 0 then 0 - high else item_of a (s - 1) in let d = high - low in
  if 0 < d && d < 1_000_000_000 && 0 <= x - low && x - low < 1_000_000_000 && 0 <= s && s <= 45_001 then 65_536 * s - 32_768 + Int.Refined.div (65_536 * (x - low)) d else 65_536 * s
(* The two arguments are arrays to be filled, of 45,002 and 65,538 places. *)
let (tables_of @ total) (first : int iarray) (second : int iarray) : {t : tables | tables_right t} =
  let limits = Fill.tabulate limit_fits (Iarray.length first) (fun s -> let v = limit_of s in ghost_ (limit_fits_def s v); v) first in
  let turns = Fill.tabulate any_guess (Iarray.length second) (fun j -> let v = guess_for limits j in ghost_ (any_guess_def j v); v) second in
  let t = { limits; turns } in ghost_ (tables_right_def t); t
let (guess @ total) (t : tables) (x : {x : int | 0 <= x && x <= 4_294_967_296}) : int =
  let j = Int.Refined.div x 65_536 in let a = item_of t.turns j in let b = item_of t.turns (j + 1) in
  Int.Refined.div (a + Int.Refined.div ((b - a) * (x - 65_536 * j)) 65_536 + 32_768) 65_536
let[@inline] (limit_at @ total) (t : {t : tables | tables_right t}) (s : int) : {v : int | is_limit s v} =
  let a = t.limits in if 0 <= s && s < Iarray.length a then begin ghost_ (tables_right_def t; Fill.every_at limit_fits a s 0 (Iarray.length a)); let v = Iarray.Refined.get a s in ghost_ (limit_fits_def s v); v end
  else begin ghost_ (is_limit_def s (-1)); -1 end

(* {1 The angle} *)

type angle = { s : int; sure : bool }
let[@def] is_angle (n : int) (d : int) (v : angle) : bool = 0 <= v.s && v.s <= 90_000 && quarter_is (B.of_int v.s) (B.of_int n) (B.of_int d) && v.sure = quarter_sure (B.of_int v.s) (B.of_int n) (B.of_int d)
type sides = {n : int | 0 <= n && n <= 4_000_000_000_000}
let[@def] sides_fit (n : int) (d : int) : bool = 0 <= n && n <= 4_000_000_000_000 && 1 <= d && d <= 4_000_000_000_000

(* [low] is reached or -1, and [high] is not reached or 90,000. *)
let rec (between @ total) (n : int) (d : {d : int | sides_fit n d}) (low : {a : int | -1 <= a && (a = -1 || reaches (B.of_int a) (B.of_int n) (B.of_int d))})
    (high : {b : int | low < b && b <= 90_000 && (b = 90_000 || not (reaches (B.of_int b) (B.of_int n) (B.of_int d)))}) : {v : angle | is_angle n d v} =
  let nn = B.of_int n in let dd = B.of_int d in let e = wave_error () in
  if high - low <= 1 then begin
    let t = B.of_int high in let sure = high = 90_000 || B.( < ) (B.mul nn (B.add (run t) e)) (B.mul dd (B.sub (rise t) e)) in let v = { s = high; sure } in
    ghost_ (misses_def t nn dd; quarter_is_def t nn dd; quarter_sure_def t nn dd; is_angle_def n d v); v end
  else begin
    let m = low + Int.Refined.div (high - low) 2 in let t = B.of_int m in ghost_ (reaches_def t nn dd);
    if B.( <= ) (B.mul dd (B.add (rise t) e)) (B.mul nn (B.sub (run t) e)) then between n d m high else between n d low m end
[@@decreases let a : int = low in let b : int = high in if -1 <= a && a < b && b <= 90_000 then b - a else 0]

(* For the shorter side [n] and the longer side [d]: the direction is short of the angle [s] and a half, and beyond the one before it. *)
let[@def] settled (n : int) (d : int) (s : int) : bool = 0 <= s && s <= 90_000 && short (B.of_int s) (B.of_int n) (B.of_int d) && (s = 0 || beyond (B.of_int (s - 1)) (B.of_int n) (B.of_int d))
let[@inline] (settle @ total) (t : {t : tables | tables_right t}) (n : int) (d : {d : int | sides_fit n d && n <= d}) : {s : int | s = -1 || settled n d s} =
  ghost_ (sides_fit_def n d);
  let x = quotient n d in ghost_ (is_quotient_def n d x); let s = guess t x in
  if s < 0 || 90_000 < s then -1
  else begin
    let v = limit_at t s in let w = if s = 0 then 0 else limit_at t (s - 1) in ghost_ (is_limit_def s v; settled_def n d s);
    if v <> -1 && x + 1 <= v - 1 && (s = 0 || (w <> -1 && w + 2 <= x)) then begin ghost_ (is_short s v n d x; if s = 0 then () else begin is_limit_def (s - 1) w; is_beyond (s - 1) w n d x end); s end else -1 end
let (direct @ total) (n : int) (d : {d : int | sides_fit n d}) (s : {s : int | settled n d s}) : {u : unit | is_angle n d { s; sure = true }} =
  let nn = B.of_int n in let dd = B.of_int d in let t = B.of_int s in sides_fit_def n d; settled_def n d s; short_told t nn dd; quarter_is_def t nn dd; quarter_sure_def t nn dd; is_angle_def n d { s; sure = true };
  if s = 0 then () else beyond_told (B.sub t 1Z) nn dd
let (mirrored @ total) (n : int) (d : {d : int | sides_fit n d && 1 <= n}) (s : {s : int | settled d n s}) : {u : unit | is_angle n d { s = 90_000 - s; sure = true }} =
  let nn = B.of_int n in let dd = B.of_int d in let t = B.of_int s in let r = B.sub 90_000Z t in sides_fit_def n d; settled_def d n s; quarter_is_def r nn dd; quarter_sure_def r nn dd; is_angle_def n d { s = 90_000 - s; sure = true };
  (* The angle r - 1 and a half is reached, as its mirror s is not, and r and a half is missed. *)
  mirror (B.sub r 1Z) nn dd; let _ : {u : unit | B.sub 89_999Z (B.sub r 1Z) = t} = () in beyond_told (B.sub r 1Z) nn dd;
  if s = 0 then () else begin mirror r nn dd; let _ : {u : unit | B.sub 89_999Z r = B.sub t 1Z} = () in short_told r nn dd end
let (angle_of @ total) (t : {t : tables | tables_right t}) (n : int) (d : {d : int | sides_fit n d}) : {v : angle | is_angle n d v} =
  ghost_ (sides_fit_def n d; sides_fit_def d n);
  let s = if n <= d then settle t n d else settle t d n in
  if s = -1 then between n d (-1) 90_000
  else if n <= d then begin ghost_ (direct n d s); { s; sure = true } end
  else begin ghost_ (mirrored n d s; settled_def d n s); { s = 90_000 - s; sure = true } end
