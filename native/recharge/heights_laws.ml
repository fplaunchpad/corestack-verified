(* T from heights: what heights_spec.ml gives out is right by heights_plain.ml, the program gives out just that, and the second statement
   allows one answer only. *)
open Bigint
open Text_spec
open Bytes_spec
open Bytes_laws
open Heights_spec
module B = Bytes_plain
module P = Heights_plain
module View = Vox_string_view

type near = {n : int | Stdlib.( <= ) 0 n && Stdlib.( <= ) n 2_000_000_000}

(* {1 The numbers of the file} *)

(* The sizes are in their range, and the lists and the map have the lengths that they ask for. *)
let[@def] is_sized (b : characters) : bool =
  Stdlib.( <= ) 1 (rows b) && Stdlib.( <= ) (rows b) 40_000 && Stdlib.( <= ) 1 (cols b) && Stdlib.( <= ) (cols b) 40_000 && of_int (rows b) = P.rows b && of_int (cols b) = P.cols b
let[@def] is_mapped (b : characters) : bool = is_sized b && Stdlib.( <= ) 0 (size b) && Stdlib.( <= ) (size b) 1_600_000_000 && of_int (size b) = P.cols b * P.rows b
let (number_is @ total) (b : characters) (k : {k : int | Stdlib.( <= ) 0 k && Stdlib.( <= ) k 1_000_000}) : {u : unit | word b (Stdlib.( * ) 8 k) = P.number b (of_int k)} = word_is b (Stdlib.( * ) 8 k); P.number_def b (of_int k)
let (six_are @ total) (b : characters) : {u : unit | word b 0 = P.number b 0Z && word b 8 = P.number b 1Z && word b 16 = P.number b 2Z && word b 24 = P.number b 3Z && word b 32 = P.number b 4Z && word b 40 = P.number b 5Z && P.rows b = P.number b 0Z && P.cols b = P.number b 1Z} =
  number_is b 0; number_is b 1; number_is b 2; number_is b 3; number_is b 4; number_is b 5; P.rows_def b; P.cols_def b
let (ground_is @ total) (b : {b : characters | is_sized b}) (r : {r : int | Stdlib.( <= ) 0 r && Stdlib.( < ) r (rows b)}) : {u : unit | east b r = P.east b (of_int r) && south b r = P.south b (of_int r)} =
  is_sized_def b; east_def b r; south_def b r; P.east_def b (of_int r); P.south_def b (of_int r); number_is b (Stdlib.( + ) 6 r); number_is b (Stdlib.( + ) (Stdlib.( + ) 6 (rows b)) r)
(* Height [p] is the one at row [r] and column [c]. *)
let[@def transparent] stands (b : characters) (r : t) (c : t) (p : int) : bool = of_int p = P.cols b * r + c
let (height_is @ total) (b : {b : characters | is_sized b}) (r : t) (c : t) (p : {p : near | stands b r c p}) : {u : unit | of_int (height b p) = P.height b r c && Stdlib.( <= ) (-2_147_483_648) (height b p) && Stdlib.( <= ) (height b p) 2_147_483_647} =
  is_sized_def b; height_def b p; P.height_def b r c; upper_is b (Stdlib.( + ) (Stdlib.( + ) 48 (Stdlib.( * ) 16 (rows b))) (Stdlib.( * ) 4 p))

(* {1 Refusals} *)

let rec (sizes_are @ total) (b : {b : characters | is_sized b}) (r : {r : int | Stdlib.( <= ) 0 r && Stdlib.( <= ) r (rows b)}) : {u : unit | P.some_size b (of_int r) === not (all_ground b r)} =
  is_sized_def b; P.some_size_def b (of_int r); all_ground_def b r;
  if Stdlib.( < ) r (rows b) then begin ground_is b r; is_ground_def (east b r); is_ground_def (south b r); sizes_are b (Stdlib.( + ) r 1) end else ()
[@@decreases let r : int = r in Stdlib.( - ) 40_000 r]
let rec (heights_are @ total) (b : {b : characters | is_mapped b}) (r : t) (c : {c : t | 0Z <= c && c < P.cols b}) (p : {p : near | Stdlib.( <= ) p (size b) && stands b r c p}) : {u : unit | P.some_height b r c (of_int (size b) - of_int p) === not (all_heights b p)} =
  is_mapped_def b; is_sized_def b; P.some_height_def b r c (of_int (size b) - of_int p); all_heights_def b p;
  if Stdlib.( < ) p (size b) then begin
    height_is b r c p; is_height_def (height b p); gone_def (height b p); P.is_odd_def (P.height b r c); let q = Stdlib.( + ) p 1 in
    if c + 1Z = P.cols b then begin let _ : {u : unit | P.cols b * (r + 1Z) = P.cols b * r + P.cols b} = () in heights_are b (r + 1Z) 0Z q end else heights_are b r (c + 1Z) q end
  else ()
[@@decreases let p : int = p in Stdlib.( - ) 2_000_000_000 p]

let (sized @ total) (b : {b : characters | is_side (word b 0) && is_side (word b 8)}) : {u : unit | is_sized b} = is_sized_def b; six_are b; is_side_def (word b 0); is_side_def (word b 8); rows_def b; cols_def b; whole_def (word b 0); whole_def (word b 8)
let (mapped @ total) (b : {b : characters | is_sized b && word b 32 = word b 0 && word b 40 = word b 8}) : {u : unit | is_mapped b} =
  is_mapped_def b; is_sized_def b; six_are b; size_def b; let h = P.rows b in let w = P.cols b in whole_def (word b 32 * word b 40);
  let _ : {u : unit | word b 32 * word b 40 = w * h && 0Z <= w * h} = () in let _ : {u : unit | w * h <= 1_600_000_000Z} = (let _ : {u : unit | 0Z <= (40_000Z - w) * h} = () in ()) in ()
let (refused_told @ total) (b : characters) : {u : unit | let why = of_int (refusal b) in if why = 0Z then P.is_accepted b && is_mapped b else P.is_refused b why} =
  let why = of_int (refusal b) in
  refusal_def b; due_def b; P.is_accepted_def b; P.is_refused_def b why; six_are b; B.length_def b;
  P.wrong_def b 1Z; P.wrong_def b 81Z; P.wrong_def b 82Z; P.wrong_def b 83Z; P.wrong_def b 84Z; P.wrong_def b 85Z;
  is_side_def (word b 0); is_side_def (word b 8); is_count_def (word b 16); is_count_def (word b 24); is_count_def (word b 32); is_count_def (word b 40);
  let _ : {u : unit | word b 32 * word b 40 = word b 40 * word b 32} = () in
  if is_side (word b 0) && is_side (word b 8) then begin
    sized b; is_sized_def b; sizes_are b 0;
    if word b 32 = word b 0 && word b 40 = word b 8 then begin mapped b; is_mapped_def b; heights_are b 0Z 0Z 0 end else () end
  else ()

(* {1 T} *)

let (has_is @ total) (b : {b : characters | is_mapped b}) (r : int) (c : int) (p : {p : int | not (Stdlib.( <= ) 0 r && Stdlib.( < ) r (rows b) && Stdlib.( <= ) 0 c && Stdlib.( < ) c (cols b)) || (Stdlib.( <= ) 0 p && Stdlib.( < ) p (size b) && stands b (of_int r) (of_int c) p)}) :
    {u : unit | let v = there b r c p in P.has b (of_int r) (of_int c) === not (gone v) && (gone v || of_int v = P.height b (of_int r) (of_int c)) && Stdlib.( <= ) (-2_147_483_648) v && Stdlib.( <= ) v 2_147_483_647} =
  is_mapped_def b; is_sized_def b; there_def b r c p; gone_def (there b r c p); P.has_def b (of_int r) (of_int c); if Stdlib.( <= ) 0 r && Stdlib.( < ) r (rows b) && Stdlib.( <= ) 0 c && Stdlib.( < ) c (cols b) then height_is b (of_int r) (of_int c) p else ()

(* The rise [a] over the length: 5 a / e is the gradient x / l. *)
let[@def] is_gradient (a : rise) (g : P.gradient) (e : t) : bool = match a, g with Unknown, P.Unknown -> true | Rise a, P.Over (x, l) -> x * e = 5Z * of_int a * l && (l = e || l = 2Z * e) | _ -> false
let (gradient_is @ total) (before : int) (own : {v : int | not (gone v)}) (after : int) (first : {f : bool | f === not (gone before)}) (last : {f : bool | f === not (gone after)}) (e : t)
    (x : {x : t | not first || x = of_int before}) (y : {y : t | not last || y = of_int after}) (u : {u : unit | let small (v : int) = Stdlib.( <= ) (-2_147_483_648) v && Stdlib.( <= ) v 2_147_483_647 in small before && small own && small after}) : {u : unit | is_gradient (rise before own after) (P.gradient first x (of_int own) last y e) e} =
  let g = P.gradient first x (of_int own) last y e in let a = rise before own after in
  rise_def before own after; P.gradient_def first x (of_int own) last y e; is_gradient_def a g e;
  match a, g with Rise a, P.Over (z, l) -> let v = 5Z * of_int a in let _ : {u : unit | (l = e && z = v) || (l = 2Z * e && z = 2Z * v)} = () in let _ : {u : unit | z * e = v * l} = () in () | _ -> ()

(* With x e = a l and y f = b m, (a f)^2 + (b e)^2 over (e f)^2 is x^2 / l^2 + y^2 / m^2. *)
let (squares @ total) (x : t) (e : t) (a : t) (l : {l : t | x * e = a * l}) : {u : unit | x * x * (e * e) = a * a * (l * l)} =
  let _ : {u : unit | x * e * (x * e) = a * l * (a * l)} = () in ()
let (same_square @ total) (a : t) (b : t) : {u : unit | a * b * (a * b) = a * a * (b * b)} = ()
let (swapped @ total) (p : t) (q : t) (r : t) (s : t) : {u : unit | p * q * (r * s) = p * r * (q * s)} = ()
let (turned @ total) (p : t) (q : t) (r : t) (s : t) : {u : unit | p * q * (r * s) = p * s * (q * r)} = ()
let (times_right @ total) (p : t) (q : {q : t | p = q}) (r : t) : {u : unit | p * r = q * r} = ()
let (spread @ total) (p : t) (q : t) (r : t) : {u : unit | (p + q) * r = p * r + q * r} = ()
let (joined @ total) (aa : t) (bb : t) (xx : t) (yy : t) (ee : t) (ff : t) (ll : {ll : t | xx * ee = aa * ll}) (mm : {mm : t | yy * ff = bb * mm}) :
    {u : unit | (aa * ff + bb * ee) * (ll * mm) = (xx * mm + yy * ll) * (ee * ff)} =
  spread (aa * ff) (bb * ee) (ll * mm); spread (xx * mm) (yy * ll) (ee * ff);
  swapped aa ff ll mm; times_right (aa * ll) (xx * ee) (ff * mm); swapped xx ee mm ff; let _ : {u : unit | ff * mm = mm * ff} = () in
  turned bb ee ll mm; times_right (bb * mm) (yy * ff) (ee * ll); turned yy ll ee ff; let _ : {u : unit | ll * ee = ee * ll} = () in ()
let (sum_is @ total) (x : t) (l : t) (e : t) (a : {a : t | x * e = a * l}) (y : t) (m : t) (f : t) (b : {b : t | y * f = b * m}) :
    {u : unit | let n = a * f * (a * f) + b * e * (b * e) in let d = e * f * (e * f) in n * (l * l * (m * m)) = (x * x * (m * m) + y * y * (l * l)) * d} =
  squares x e a l; squares y f b m; same_square a f; same_square b e; same_square e f;
  let ff = f * f in let ee = e * e in let ll = l * l in let mm = m * m in let xx = x * x in let yy = y * y in let aa = a * a in let bb = b * b in
  joined aa bb xx yy ee ff ll mm

(* A numerator and a denominator fit in their 16 bytes. *)
let[@def transparent] top_ (u : unit) : t = 340_282_366_920_938_463_463_374_607_431_768_211_455Z
let (bounded @ total) (a : t) (m : {m : t | - m <= a && a <= m}) (b : {b : t | 0Z <= b}) (k : {k : t | b <= k}) : {u : unit | 0Z <= a * b * (a * b) && a * b * (a * b) <= m * k * (m * k)} =
  let _ : {u : unit | a * b <= m * k && - (m * k) <= a * b} = (let _ : {u : unit | 0Z <= (m - a) * b && 0Z <= (m + a) * b && 0Z <= m * (k - b)} = () in ()) in
  let p = a * b in let q = m * k in let _ : {u : unit | 0Z <= (q - p) * (q + p)} = () in let _ : {u : unit | (q - p) * (q + p) = q * q - p * p} = () in ()

let (east_right @ total) (b : {b : characters | refusal b === 0}) (r : {r : int | Stdlib.( <= ) 0 r && Stdlib.( < ) r (rows b)}) : {u : unit | is_ground (east b r) && is_ground (south b r)} =
  refusal_def b; let rec (at @ total) (k : {k : int | Stdlib.( <= ) 0 k && Stdlib.( <= ) k r && all_ground b k}) : {u : unit | is_ground (east b r) && is_ground (south b r)} = all_ground_def b k; if Stdlib.( = ) k r then () else at (Stdlib.( + ) k 1) [@@decreases let k : int = k in Stdlib.( - ) r k] in at 0
let (height_right @ total) (b : {b : characters | refusal b === 0}) (p : {p : int | Stdlib.( <= ) 0 p && Stdlib.( < ) p (size b)}) : {u : unit | is_height (height b p)} =
  refusal_def b; let rec (at @ total) (k : {k : int | Stdlib.( <= ) 0 k && Stdlib.( <= ) k p && all_heights b k}) : {u : unit | is_height (height b p)} = all_heights_def b k; if Stdlib.( = ) k p then () else at (Stdlib.( + ) k 1) [@@decreases let k : int = k in Stdlib.( - ) p k] in at 0
let (there_right @ total) (b : {b : characters | refusal b === 0}) (r : int) (c : int) (p : {p : int | not (Stdlib.( <= ) 0 r && Stdlib.( < ) r (rows b) && Stdlib.( <= ) 0 c && Stdlib.( < ) c (cols b)) || (Stdlib.( <= ) 0 p && Stdlib.( < ) p (size b))}) : {u : unit | is_height (there b r c p)} =
  there_def b r c p; is_height_def (there b r c p); gone_def (there b r c p); if Stdlib.( <= ) 0 r && Stdlib.( < ) r (rows b) && Stdlib.( <= ) 0 c && Stdlib.( < ) c (cols b) then height_right b p else ()
let (rise_small @ total) (x : {v : int | is_height v}) (y : {v : int | is_height v}) (z : {v : int | is_height v}) : {u : unit | match rise x y z with Unknown -> true | Rise a -> Stdlib.( <= ) (-2_200_000) a && Stdlib.( <= ) a 2_200_000} =
  rise_def x y z; is_height_def x; is_height_def y; is_height_def z; gone_def x; gone_def y; gone_def z

type pixel = { z : Heights.sizes; r : int; c : int; p : int }
let[@def] is_pixel (b : characters) (q : pixel) : bool = is_mapped b && Heights.is_sized b q.z && Heights.is_full q.z && Heights.is_place q.z q.r q.c q.p && Stdlib.( < ) q.r q.z.Heights.h
let (t_told @ total) (b : {b : characters | refusal b === 0}) (q : {q : pixel | is_pixel b q}) :
    {u : unit | let t = tangent_at b q.r q.c q.p in P.t_right b (of_int q.r) (of_int q.c) t.above t.below && 0Z <= t.above && t.above <= top_ () && 0Z <= t.below && t.below <= top_ ()} =
  let z = q.z in let r = q.r in let c = q.c in let p = q.p in let w = cols b in
  is_pixel_def b q; Heights.is_sized_def b z; Heights.is_place_def z r c p; Heights.rows_apart z r c p; is_mapped_def b; is_sized_def b;
  let t = tangent_at b r c p in let i = of_int r in let j = of_int c in let k = P.cols b in
  let _ : {u : unit | k * (i + 1Z) = k * i + k && k * (i - 1Z) = k * i - k} = () in
  has_is b r c p; has_is b r (Stdlib.( - ) c 1) (Stdlib.( - ) p 1); has_is b r (Stdlib.( + ) c 1) (Stdlib.( + ) p 1); has_is b (Stdlib.( - ) r 1) c (Stdlib.( - ) p w); has_is b (Stdlib.( + ) r 1) c (Stdlib.( + ) p w);
  there_right b r c p; there_right b r (Stdlib.( - ) c 1) (Stdlib.( - ) p 1); there_right b r (Stdlib.( + ) c 1) (Stdlib.( + ) p 1); there_right b (Stdlib.( - ) r 1) c (Stdlib.( - ) p w); there_right b (Stdlib.( + ) r 1) c (Stdlib.( + ) p w);
  ground_is b r; east_right b r; let e = east b r in let f = south b r in is_ground_def e; is_ground_def f;
  let own = there b r c p in let west = there b r (Stdlib.( - ) c 1) (Stdlib.( - ) p 1) in let next = there b r (Stdlib.( + ) c 1) (Stdlib.( + ) p 1) in let north = there b (Stdlib.( - ) r 1) c (Stdlib.( - ) p w) in let down = there b (Stdlib.( + ) r 1) c (Stdlib.( + ) p w) in
  tangent_at_def b r c p; let x = rise west own next in let y = rise north own down in tangent_def x y e f; rise_def west own next; rise_def north own down; rise_small west own next; rise_small north own down;
  P.t_right_def b i j t.above t.below; P.to_east_def b i j; P.to_south_def b i j;
  if gone own then () else begin
    gradient_is west own next (P.has b i (j - 1Z)) (P.has b i (j + 1Z)) e (P.height b i (j - 1Z)) (P.height b i (j + 1Z)) ();
    gradient_is north own down (P.has b (i - 1Z) j) (P.has b (i + 1Z) j) f (P.height b (i - 1Z) j) (P.height b (i + 1Z) j) ();
    let g = P.to_east b i j in let h = P.to_south b i j in
    is_gradient_def x g e; is_gradient_def y h f;
    match x, y, g, h with
    | Rise a, Rise b, P.Over (x, l), P.Over (y, m) ->
      let a = 5Z * of_int a in let b = 5Z * of_int b in square_def (a * f); square_def (b * e); square_def (e * f);
      bounded e 1_000_000Z f 1_000_000Z; bounded a 11_000_000Z f 1_000_000Z; bounded b 11_000_000Z e 1_000_000Z; sum_is x l e a y m f b
    | _ -> () end

(* {1 The bytes of a record} *)

(* [p] is 256 to the power of [n]. *)
let[@def] rec is_power (n : int) (p : t) : bool = if Stdlib.( < ) 0 n then p mod 256Z = 0Z && is_power (Stdlib.( - ) n 1) (p / 256Z) else p = 1Z
[@@decreases let n : int = n in if Stdlib.( < ) 0 n then n else 0]
(* What is left of [v] when its [n] lowest bytes are taken away, with zeros in their places. *)
let[@def] rec left (n : int) (v : t) : t = if Stdlib.( < ) 0 n then 256Z * left (Stdlib.( - ) n 1) (v / 256Z) else v
[@@decreases let n : int = n in if Stdlib.( < ) 0 n then n else 0]
let (nothing_left @ total) (v : {v : t | 0Z <= v && v <= top_ ()}) : {u : unit | left 16 v = 0Z} =
  let rec (go @ total) (n : {n : int | Stdlib.( <= ) 0 n && Stdlib.( <= ) n 16}) (v : {v : t | 0Z <= v}) (p : {p : t | v < p && is_power n p}) : {u : unit | left n v = 0Z} =
    left_def n v; is_power_def n p; if Stdlib.( = ) n 0 then () else go (Stdlib.( - ) n 1) (v / 256Z) (p / 256Z) [@@decreases let n : int = n in n] in
  let p = 340_282_366_920_938_463_463_374_607_431_768_211_456Z in let d (n : {n : int | Stdlib.( <= ) 0 n}) (p : t) : {q : t | q = p / 256Z && is_power n p === (if Stdlib.( = ) n 0 then p = 1Z else p mod 256Z = 0Z && is_power (Stdlib.( - ) n 1) (p / 256Z))} = is_power_def n p; p / 256Z in
  let p1 = d 16 p in let p2 = d 15 p1 in let p3 = d 14 p2 in let p4 = d 13 p3 in let p5 = d 12 p4 in let p6 = d 11 p5 in let p7 = d 10 p6 in let p8 = d 9 p7 in
  let p9 = d 8 p8 in let p10 = d 7 p9 in let p11 = d 6 p10 in let p12 = d 5 p11 in let p13 = d 4 p12 in let p14 = d 3 p13 in let p15 = d 2 p14 in let p16 = d 1 p15 in let _ = d 0 p16 in
  go 16 v p
let rec (are_some @ total) (l : int list) (k : {k : t | P.are_bytes l k}) : {u : unit | 0Z <= k} = P.are_bytes_def l k; match l with [] -> () | _ :: rest -> are_some rest (k - 1Z)
let rec (lowest_is @ total) (n : {n : int | Stdlib.( <= ) 0 n && Stdlib.( <= ) n 16}) (v : {v : t | 0Z <= v}) (onto : text) (k : {k : t | P.are_bytes onto k}) :
    {u : unit | let l = lowest n v onto in P.are_bytes l (of_int n + k) && P.behind l (of_int n) === onto && P.value l (of_int n) = v - left n v} =
  let l = lowest n v onto in lowest_def n v onto; left_def n v; P.behind_def l (of_int n); P.value_def l (of_int n); P.are_bytes_def l (of_int n + k);
  if Stdlib.( = ) n 0 then () else begin low_byte_def v; let _ : {u : unit | 0Z <= k} = are_some onto k in lowest_is (Stdlib.( - ) n 1) (v / 256Z) onto k end
[@@decreases let n : int = n in n]

let (record_told @ total) (b : {b : characters | refusal b === 0}) (q : {q : pixel | is_pixel b q}) : {u : unit | P.record_right b (of_int q.r) (of_int q.c) (record (tangent_at b q.r q.c q.p))} =
  let t = tangent_at b q.r q.c q.p in let l = record t in t_told b q; record_def t; P.record_right_def b (of_int q.r) (of_int q.c) l;
  P.are_bytes_def [] 0Z; lowest_is 16 t.below [] 0Z; lowest_is 16 t.above (lowest 16 t.below []) 16Z; nothing_left t.above; nothing_left t.below

(* {1 All pixels} *)

let rec (all_told @ total) (b : {b : characters | refusal b === 0 && is_mapped b}) (z : {z : Heights.sizes | Heights.is_sized b z && Heights.is_full z}) (r : int) (c : int) (p : {p : int | Heights.is_place z r c p}) :
    {u : unit | P.all_right b (of_int r) (of_int c) (records b r c p)} =
  Heights.is_sized_def b z; Heights.is_place_def z r c p; Heights.rows_apart z r c p; is_mapped_def b; is_sized_def b; records_def b r c p; P.all_right_def b (of_int r) (of_int c) (records b r c p); Heights.is_full_def z;
  if Stdlib.( < ) p (size b) then begin
    let q = { z; r; c; p } in is_pixel_def b q; record_told b q; let k = Stdlib.( + ) p 1 in
    if Stdlib.( < ) (Stdlib.( + ) c 1) (cols b) then begin Heights.is_place_def z r (Stdlib.( + ) c 1) k; all_told b z r (Stdlib.( + ) c 1) k end
    else begin let w = P.cols b in let _ : {u : unit | w * (of_int r + 1Z) = w * of_int r + w} = () in Heights.is_place_def z (Stdlib.( + ) r 1) 0 k; all_told b z (Stdlib.( + ) r 1) 0 k end end
  else ()
[@@decreases let p : int = p in if Stdlib.( <= ) 0 p && Stdlib.( <= ) p 1_600_000_000 then Stdlib.( - ) 1_600_000_000 p else 0]

let[@def] told_of (r : result) : P.told = match r with Refused why -> P.No why | Given out -> P.Yes out
let (sizes_made @ total) (b : {b : characters | refusal b === 0 && is_mapped b}) : {z : Heights.sizes | Heights.is_sized b z && Heights.is_full z} =
  let z = { Heights.h = rows b; w = cols b; n = size b } in
  ghost_ (is_mapped_def b; is_sized_def b; six_are b; refusal_def b; due_def b; size_def b; whole_def (word b 32 * word b 40); is_side_def (word b 0); is_side_def (word b 8); Heights.is_sized_def b z; Heights.full b z); z
let (result_told @ total) (b : characters) : {u : unit | P.right b (told_of (result b))} =
  result_def b; told_of_def (result b); P.right_def b (told_of (result b)); refused_told b;
  if Stdlib.( <> ) (refusal b) 0 then () else begin
    let z = sizes_made b in Heights.is_sized_def b z; Heights.is_place_def z 0 0 0; let _ : {u : unit | of_int z.Heights.w * 0Z = 0Z} = () in all_told b z 0 0 0 end

(* {1 The program}  It is asked for one pixel after the other until there is none, as run.ml does. *)

let rec (asked @ total) (s : string) (z : {z : Heights.sizes | Heights.is_sized (View.contents s) z && Heights.is_full z}) (q : {q : Heights.spot | Heights.is_place z q.Heights.r q.Heights.c q.Heights.p && Stdlib.( <= ) 0 q.Heights.p && Stdlib.( <= ) q.Heights.p z.Heights.n} @ unique) :
    {a : text list | a === records (View.contents s) q.Heights.r q.Heights.c q.Heights.p} =
  ghost_ (Heights.is_sized_def (View.contents s) z);
  match Heights.next s z q with Heights.Done -> [] | Heights.Next (l, later) -> let more = asked s z later in l :: more
[@@decreases Stdlib.( - ) z.Heights.n q.Heights.p]
let (everything @ total) (s : string) : {r : P.told | P.right (View.contents s) r && r === told_of (result (View.contents s))} =
  let b = ghost_ (View.contents s) in
  ghost_ (result_told b; result_def b; told_of_def (result b));
  match Heights.judge s with
  | Heights.Bad why -> P.No why
  | Heights.Good z -> ghost_ (Heights.full b z; Heights.is_sized_def b z); P.Yes (asked s z (Heights.origin s z))

(* {1 One answer} *)

let rec (one_value @ total) (l : int list) (m : int list) (n : t) (k : {k : t | P.are_bytes l k && P.are_bytes m k && P.value l n = P.value m n && P.behind l n === P.behind m n}) : {u : unit | l === m} =
  P.are_bytes_def l k; P.are_bytes_def m k; P.value_def l n; P.value_def m n; P.behind_def l n; P.behind_def m n;
  if n <= 0Z then () else match l, m with _ :: l, _ :: m -> one_value l m (n - 1Z) (k - 1Z) | _ -> ()
let rec (rest_bytes @ total) (l : int list) (n : t) (k : {k : t | P.are_bytes l k && n <= k}) : {u : unit | P.are_bytes (P.behind l n) (k - (if n <= 0Z then 0Z else n))} =
  P.are_bytes_def l k; P.behind_def l n; if n <= 0Z then () else match l with [] -> () | _ :: rest -> rest_bytes rest (n - 1Z) (k - 1Z)
let rec (all_there @ total) (l : int list) (k : {k : t | P.are_bytes l k}) : {u : unit | P.behind l k === []} = P.are_bytes_def l k; P.behind_def l k; are_some l k; match l with [] -> () | _ :: rest -> all_there rest (k - 1Z)
let (one_t @ total) (b : B.file) (r : t) (c : t) (n : t) (d : {d : t | P.t_right b r c n d}) (m : t) (e : {e : t | P.t_right b r c m e}) (u : {u : unit | 1Z <= P.east b r && 1Z <= P.south b r}) : {u : unit | n = m && d = e} =
  P.t_right_def b r c n d; P.t_right_def b r c m e;
  match P.has b r c, P.to_east b r c, P.to_south b r c with
  | true, P.Over (_, x), P.Over (_, y) ->
    P.to_east_def b r c; P.to_south_def b r c;
    P.gradient_def (P.has b r (c - 1Z)) (P.height b r (c - 1Z)) (P.height b r c) (P.has b r (c + 1Z)) (P.height b r (c + 1Z)) (P.east b r);
    P.gradient_def (P.has b (r - 1Z) c) (P.height b (r - 1Z) c) (P.height b r c) (P.has b (r + 1Z) c) (P.height b (r + 1Z) c) (P.south b r);
    let _ : {u : unit | 1Z <= x && 1Z <= y} = () in let k = x * x * (y * y) in
    let _ : {u : unit | 1Z <= x * x && 1Z <= y * y} = () in let _ : {u : unit | 1Z <= k} = () in
    let _ : {u : unit | n * k = m * k} = () in let _ : {u : unit | (n - m) * k = 0Z} = () in ()
  | _ -> ()
let rec (size_at @ total) (b : B.file) (r : {r : t | not (P.some_size b r)}) (k : {k : t | r <= k && k < P.rows b}) : {u : unit | 1Z <= P.east b k && 1Z <= P.south b k} = P.some_size_def b r; if r = k then () else size_at b (r + 1Z) k
[@@decreases k - r]
let rec (one_list @ total) (b : {b : B.file | not (P.some_size b 0Z)}) (r : {r : t | 0Z <= r}) (c : t) (x : {x : int list list | P.all_right b r c x}) (y : {y : int list list | P.all_right b r c y}) : {u : unit | x === y} =
  P.all_right_def b r c x; P.all_right_def b r c y;
  match x, y with
  | l :: x, m :: y ->
    P.record_right_def b r c l; P.record_right_def b r c m; size_at b 0Z r;
    let l' = P.behind l 16Z in let m' = P.behind m 16Z in
    one_t b r c (P.value l 16Z) (P.value l' 16Z) (P.value m 16Z) (P.value m' 16Z) ();
    rest_bytes l 16Z 32Z; rest_bytes m 16Z 32Z; all_there l' 16Z; all_there m' 16Z; one_value l' m' 16Z 16Z; one_value l m 16Z 32Z;
    if c + 1Z = P.cols b then one_list b (r + 1Z) 0Z x y else one_list b r (c + 1Z) x y
  | _ -> ()
let (only_one @ total) (b : B.file) (x : {x : P.told | P.right b x}) (y : {y : P.told | P.right b y}) : {u : unit | x === y} =
  P.right_def b x; P.right_def b y; P.is_accepted_def b; P.wrong_def b 83Z;
  match x, y with
  | P.No v, P.No w -> P.is_refused_def b (of_int v); P.is_refused_def b (of_int w); P.wrong_def b (of_int v); P.wrong_def b (of_int w)
  | P.Yes x, P.Yes y -> one_list b 0Z 0Z x y
  | P.No v, P.Yes _ | P.Yes _, P.No v -> P.is_refused_def b (of_int v); P.wrong_def b (of_int v)
