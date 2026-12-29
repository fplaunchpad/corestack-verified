(* The code for a question about rings. The ring of a pixel is found by halving. *)
open File_spec
open Ring_spec
open Asked_spec
open Circle_laws

(* {1 One pixel} *)

(* The distance is beyond circle [lo] and within circle [hi]. *)
let rec (halved @ total) (c : {c : point | is_point c}) (d : Bigint.t) (lo : {lo : int | 0 <= lo && Bigint.( < ) (circle c lo) d}) (hi : {hi : int | lo < hi && hi <= c.rings && Bigint.( <= ) d (circle c hi)}) :
    {k : int | k = ring_from c d 1 && k <> 0} =
  ghost_ (is_point_def c);
  if hi - lo = 1 then begin ghost_ (in_ring_def c d hi; ring_is c d hi 1); hi end
  else begin let mid = lo + Int.Refined.div (hi - lo) 2 in if Bigint.( <= ) d (circle c mid) then halved c d lo mid else halved c d mid hi end
[@@decreases let lo : int = lo in let hi : int = hi in hi - lo]
let (ring_of @ total) (c : {c : point | is_point c}) (d : {d : Bigint.t | Bigint.( <= ) 0Z d}) : {k : int | k = ring_from c d 1} =
  ghost_ (is_point_def c; circle_grows c 0 c.rings; ring_from_def c d 1);
  if Bigint.( <= ) d (circle c 0) then begin
    if Bigint.equal c.inner 0Z && Bigint.equal d 0Z && 1 <= c.rings then begin ghost_ (in_ring_def c d 1; ring_is c d 1 1); 1 end
    else begin ghost_ (if 1 <= c.rings then no_ring c d 1 else ()); 0 end end
  else if Bigint.( <= ) d (circle c c.rings) then (if c.rings = 0 then 0 else halved c d 0 c.rings)
  else begin ghost_ (no_ring c d 1); 0 end
let (distance_above @ total) (c : point) (p : spot) : {u : unit | Bigint.( <= ) 0Z (distance c p)} =
  distance_def c p; let e = Bigint.mul (Bigint.sub p.x c.px) c.kx in let n = Bigint.mul (Bigint.sub p.y c.py) c.ky in square_def e; square_def n
(* The class and the height are looked at first, as they cost less. *)
let (code_of @ total) (c : {c : point | is_point c}) (p : spot) : {f : Pixel_spec.field | f === code c p} =
  ghost_ (code_def c p; distance_above c p);
  if (match p.class_ with None -> false | Some v -> not (Group_spec.among v c.wanted)) then Pixel_spec.Number 0Z
  else if (match p.height with None -> false | Some v -> (match c.h with None -> false | Some h -> not (Bigint.( < ) v h))) then Pixel_spec.Number 0Z
  else begin
    let k = ring_of c (distance c p) in
    if k = 0 then Pixel_spec.Number 0Z
    else if (match p.class_ with None -> true | Some _ -> false) || (match p.height with None -> true | Some _ -> false) || (match c.h with None -> true | Some _ -> false) then Pixel_spec.Nothing
    else Pixel_spec.Number (Bigint.of_int k) end

(* {1 A file} *)

let (refusal_of @ total) (b : file @ ghost) (read : ((k : int) -> {v : int | v = number b k}) @ total) (bytes : {n : int | n = extent b}) : {v : int | v = rings_refusal b} =
  ghost_ (rings_refusal_def b; pixels_def b; spots_start_def b; asked_for_def b; is_east_def (number b 4));
  let n = read 1 in let l = read 3 in let p = 11 + l in let fit = Group_code.fit_of b read in
  if not (0 <= n && n <= 10_000_000 && 1 <= read 2 && read 2 <= 255 && 1 <= l && l <= 256) then 21
  else if bytes <> 8 * (p + 4 * n) then 2
  else if not (fits (read 4) (-180_000_000_000) 180_000_000_000 false && fits (read 5) (-60_000_000_000) 60_000_000_000 false) then 22
  else if not (fits (read 7) 1 112_000_000 false && fits (read 8) 1 112_000_000 false) then 23
  else if not (fits (read 9) 0 10_000_000 false && fits (read 10) 1 10_000_000 false) then 24
  else if not (fit p n (-180_000_000_000) 180_000_000_000 false) then 25
  else if not (fit (p + n) n (-60_000_000_000) 60_000_000_000 false) then 25
  else if not (fit (p + 2 * n) n 0 255 true) then 26
  else if not (fit 11 l 0 255 false) then 26
  else if not (fits (read 6) (-100_000) 1_000_000 true) then 27
  else if not (fit (p + 3 * n) n (-100_000) 1_000_000 true) then 27
  else 0
let[@def] accepted (b : file) : bool = number b 0 = 2 && 11 <= count b && rings_refusal b = 0
let (point_told @ total) (b : {b : file | accepted b}) : {u : unit | is_point (point_of b)} =
  accepted_def b; rings_refusal_def b; let c = point_of b in point_of_def b; is_point_def c; big_def (number b 7); big_def (number b 8); big_def (number b 9); big_def (number b 10);
  fits_def (number b 7) 1 112_000_000 false; fits_def (number b 8) 1 112_000_000 false; fits_def (number b 9) 0 10_000_000 false; fits_def (number b 10) 1 10_000_000 false
let (point_from @ total) (b : file @ ghost) (read : ((k : int) -> {v : int | v = number b k}) @ total) : {c : point | c === point_of b} =
  ghost_ (point_of_def b; asked_for_def b);
  let l = read 3 in let wanted = Group_code.run_of b read 11 l in
  { px = big (read 4); py = big (read 5); h = big_there (read 6); kx = big (read 7); ky = big (read 8); inner = big (read 9); step = big (read 10); rings = read 2; wanted }
let (spot_of @ total) (b : file @ ghost) (read : ((k : int) -> {v : int | v = number b k}) @ total) (p : {p : int | p = spots_start b}) (n : {n : int | n = pixels b}) (i : int) : {r : spot | r === spot_at b i} =
  ghost_ (spot_at_def b i);
  { x = big (read (p + i)); y = big (read (p + n + i)); class_ = there (read (p + 2 * n + i)); height = big_there (read (p + 3 * n + i)) }

(* The lines of the pixels from [i] on, from the last to the first, so that no stack is used up. *)
let rec (texts_from @ total) (b : file @ ghost) (read : ((k : int) -> {v : int | v = number b k}) @ total) (c : {c : point | c === point_of b && is_point c}) (p : {p : int | p = spots_start b}) (n : {n : int | n = pixels b})
    (i : {i : int | i <= n}) (o : {o : int list | o === Answer_spec.lines (codes_from b i)}) : {r : int list | r === Answer_spec.lines (codes_from b (if i <= 0 then i else 0))} =
  if i <= 0 then o
  else begin
    let j = i - 1 in let f = code_of c (spot_of b read p n j) in
    ghost_ (codes_from_def b j; Answer_spec.lines_def (codes_from b j)); texts_from b read c p n j (Answer_spec.field_text f o) end
[@@decreases let i : int = i in if 0 < i then i else 0]
let (text_of @ total) (b : file @ ghost) (read : ((k : int) -> {v : int | v = number b k}) @ total) (u : {u : unit | accepted b}) : {r : int list | r === Answer_spec.lines (codes_from b 0)} =
  ghost_ (point_told b; accepted_def b; rings_refusal_def b; spots_start_def b; asked_for_def b; pixels_def b; codes_from_def b (pixels b); Answer_spec.lines_def []);
  let n = read 1 in texts_from b read (point_from b read) (11 + read 3) n n []
