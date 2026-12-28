(* The code that makes T from heights: it reads the numbers of the file from its bytes and gives 32 bytes for one pixel after the other. *)
open Text_spec
open Bytes_spec
open Bytes_read
open Heights_spec
module View = Vox_string_view

(* {1 Refusals} *)

(* A file as long as its six numbers say. [n] is how many heights it has, [e] how many numbers for the sizes. *)
type sizes = { h : int; w : int; n : int }
let[@def] is_sized (b : characters) (z : sizes) : bool =
  z.h = rows b && z.w = cols b && z.n = size b && 1 <= z.h && z.h <= 40_000 && 1 <= z.w && z.w <= 40_000 && Bigint.equal (word b 16) (Bigint.of_int z.h) && Bigint.equal (word b 24) (Bigint.of_int z.h)
  && 0 <= z.n && z.n <= 1_152_921_504_606_846_975 && Iarray.length b = 48 + 16 * z.h + 4 * z.n

let rec (grounds_of @ total) (s : string) (z : {z : sizes | is_sized (View.contents s) z}) (all : bool @ ghost) (r : {r : int | 0 <= r && r <= z.h && all = all_ground (View.contents s) r}) : {t : bool | t = all} =
  ghost_ (let b = View.contents s in is_sized_def b z; all_ground_def b r; east_def b r; south_def b r);
  if r < z.h then (if is_ground (word_of s (48 + 8 * r)) && is_ground (word_of s (48 + 8 * z.h + 8 * r)) then grounds_of s z (ghost_ all) (r + 1) else false) else true
[@@decreases let r : int = r in let h : int = z.h in if r <= h then h - r else 0]
let[@inline] (height_of @ total) (s : string) (z : {z : sizes | is_sized (View.contents s) z}) (p : {p : int | 0 <= p && p < z.n}) : {v : int | v = height (View.contents s) p && -2_147_483_648 <= v && v <= 2_147_483_647} =
  ghost_ (is_sized_def (View.contents s) z; height_def (View.contents s) p); upper_of s (48 + 16 * z.h + 4 * p)
let rec (heights_of @ total) (s : string) (z : {z : sizes | is_sized (View.contents s) z}) (all : bool @ ghost) (p : {p : int | 0 <= p && p <= z.n && all = all_heights (View.contents s) p}) : {t : bool | t = all} =
  ghost_ (let b = View.contents s in is_sized_def b z; all_heights_def b p);
  if p < z.n then (if is_height (height_of s z p) then heights_of s z (ghost_ all) (p + 1) else false) else true
[@@decreases let p : int = p in let n : int = z.n in if p <= n then n - p else 0]

(* The reason, or the sizes when there is none. *)
type judged = Bad of int | Good of sizes
let (judge @ total) (s : string) : {r : judged | match r with Bad why -> why <> 0 && refusal (View.contents s) = why | Good z -> refusal (View.contents s) = 0 && is_sized (View.contents s) z} =
  let b = ghost_ (View.contents s) in
  ghost_ (refusal_def b; due_def b; rows_def b; cols_def b; whole_def (word b 0); whole_def (word b 8); size_def b; whole_def (Bigint.mul (word b 32) (word b 40)); is_side_def (word b 0); is_side_def (word b 8);
    is_count_def (word b 16); is_count_def (word b 24); is_count_def (word b 32); is_count_def (word b 40));
  let length = View.length s in
  if length < 48 then Bad 1
  else begin
    let e = word_of s 16 in let f = word_of s 24 in let r = word_of s 32 in let c = word_of s 40 in
    if not (is_count e && is_count f && is_count r && is_count c) then Bad 1
    else begin
      let area = Bigint.mul r c in
      if not (Bigint.equal (Bigint.of_int length) (Bigint.add (Bigint.add 48Z (Bigint.mul 8Z (Bigint.add e f))) (Bigint.mul 4Z area))) then Bad 1
      else begin
        let h = word_of s 0 in let w = word_of s 8 in
        if not (is_side h && is_side w) then Bad 81
        else if not (Bigint.equal e h && Bigint.equal f h) then Bad 82
        else begin
          let z = { h = whole h; w = whole w; n = whole area } in
          ghost_ (let _ : {u : unit | Bigint.( <= ) 0Z (Bigint.mul r c)} = () in whole_def area; is_sized_def b z);
          if not (grounds_of s z (ghost_ (all_ground b 0)) 0) then Bad 83
          else if not (Bigint.equal r h && Bigint.equal c w) then Bad 84
          else if not (heights_of s z (ghost_ (all_heights b 0)) 0) then Bad 85 else Good z end end end end

(* {1 Sixteen bytes} *)

let[@def transparent] is_quarter (q : int) (v : int) : bool = 0 <= q && q <= 16_777_215 && 256 * q <= v && v - 256 * q <= 255
(* The lowest byte of a number whose part below 2^32 is [v], and what is above it. *)
let (one_down @ total) (v : {v : int | 0 <= v && v <= 4_294_967_295}) (x : {x : Bigint.t | Bigint.modulo x 4_294_967_296Z = Bigint.of_int v}) :
    {q : int | is_quarter q v && low_byte x = v - 256 * q && Bigint.modulo (Bigint.div x 256Z) 16_777_216Z = Bigint.of_int q && Bigint.div (Bigint.div x 256Z) 16_777_216Z = Bigint.div x 4_294_967_296Z} = low_byte_def x; Int.Refined.div v 256
let (two_down @ total) (v : {v : int | 0 <= v && v <= 16_777_215}) (x : {x : Bigint.t | Bigint.modulo x 16_777_216Z = Bigint.of_int v}) :
    {q : int | is_quarter q v && low_byte x = v - 256 * q && Bigint.modulo (Bigint.div x 256Z) 65_536Z = Bigint.of_int q && Bigint.div (Bigint.div x 256Z) 65_536Z = Bigint.div x 16_777_216Z} = low_byte_def x; Int.Refined.div v 256
let (three_down @ total) (v : {v : int | 0 <= v && v <= 65_535}) (x : {x : Bigint.t | Bigint.modulo x 65_536Z = Bigint.of_int v}) :
    {q : int | is_quarter q v && low_byte x = v - 256 * q && low_byte (Bigint.div x 256Z) = q && Bigint.div (Bigint.div x 256Z) 256Z = Bigint.div x 65_536Z} = low_byte_def x; low_byte_def (Bigint.div x 256Z); Int.Refined.div v 256
let (one_quarter @ total) (v : int) (p : {p : int | is_quarter p v}) (q : {q : int | is_quarter q v}) : {u : unit | p = q} = ()
let (four_down @ total) (v : {v : int | 0 <= v && v <= 4_294_967_295}) (q1 : {q : int | is_quarter q v}) (q2 : {q : int | is_quarter q q1}) (q3 : {q : int | is_quarter q q2}) (n : {n : int | 4 <= n && n <= 16})
    (x : {x : Bigint.t | Bigint.modulo x 4_294_967_296Z = Bigint.of_int v}) (onto : text) :
    {u : unit | lowest n x onto === (v - 256 * q1) :: (q1 - 256 * q2) :: (q2 - 256 * q3) :: q3 :: lowest (n - 4) (Bigint.div x 4_294_967_296Z) onto} =
  let a = Bigint.div x 256Z in let b = Bigint.div a 256Z in let c = Bigint.div b 256Z in
  lowest_def n x onto; lowest_def (n - 1) a onto; lowest_def (n - 2) b onto; lowest_def (n - 3) c onto;
  let p1 = ghost_ (one_down v x) in let p2 = ghost_ (two_down p1 a) in let p3 = ghost_ (three_down p2 b) in
  one_quarter v p1 q1; one_quarter q1 p2 q2; one_quarter q2 p3 q3; let _ : {u : unit | Bigint.div c 256Z = Bigint.div x 4_294_967_296Z} = () in ()
(* Four bytes of a number of the machine in front of a list. *)
let[@inline] (four_on @ total) (v : {v : int | 0 <= v && v <= 4_294_967_295}) (n : {n : int | 4 <= n && n <= 16}) (exact : {x : Bigint.t | Bigint.modulo x 4_294_967_296Z = Bigint.of_int v} @ ghost) (onto : text @ ghost)
    (rest : {l : text | l === lowest (n - 4) (Bigint.div exact 4_294_967_296Z) onto}) : {l : text | l === lowest n exact onto} =
  let q1 = Int.Refined.div v 256 in let q2 = Int.Refined.div q1 256 in let q3 = Int.Refined.div q2 256 in
  ghost_ (four_down v q1 q2 q3 n exact onto);
  (v - 256 * q1) :: (q1 - 256 * q2) :: (q2 - 256 * q3) :: q3 :: rest
let (low_four @ total) (v : Bigint.t) : {r : int | 0 <= r && r <= 4_294_967_295 && Bigint.of_int r = Bigint.modulo v 4_294_967_296Z} = match Bigint.to_int_opt (Bigint.modulo v 4_294_967_296Z) with Some r -> r | None -> 0
let (sixteen @ total) (v : Bigint.t) (onto : text) : {l : text | l === lowest 16 v onto} =
  let a = Bigint.div v 4_294_967_296Z in let b = Bigint.div a 4_294_967_296Z in let c = Bigint.div b 4_294_967_296Z in
  ghost_ (lowest_def 0 (Bigint.div c 4_294_967_296Z) onto);
  let l = four_on (low_four c) 4 (ghost_ c) (ghost_ onto) onto in let l = four_on (low_four b) 8 (ghost_ b) (ghost_ onto) l in let l = four_on (low_four a) 12 (ghost_ a) (ghost_ onto) l in four_on (low_four v) 16 (ghost_ v) (ghost_ onto) l

(* {1 One pixel after the other} *)

let[@inline] (there_of @ total) (s : string) (z : {z : sizes | is_sized (View.contents s) z}) (r : int) (c : int) (p : {p : int | not (0 <= r && r < z.h && 0 <= c && c < z.w) || (0 <= p && p < z.n)}) :
    {v : int | v = there (View.contents s) r c p && -2_147_483_648 <= v && v <= 2_147_483_647} =
  ghost_ (there_def (View.contents s) r c p; is_sized_def (View.contents s) z); if 0 <= r && r < z.h && 0 <= c && c < z.w then height_of s z p else -1_000_000

(* The pixels to the north and to the south are a row away in the file. *)
let[@def] is_place (z : sizes) (r : int) (c : int) (p : int) : bool =
  0 <= r && r <= z.h && 0 <= c && c < z.w && 0 <= p && p <= z.n && Bigint.of_int p = Bigint.add (Bigint.mul (Bigint.of_int z.w) (Bigint.of_int r)) (Bigint.of_int c)
let[@def] is_full (z : sizes) : bool = Bigint.of_int z.n = Bigint.mul (Bigint.of_int z.w) (Bigint.of_int z.h)
let (rows_apart @ total) (z : {z : sizes | is_full z && 1 <= z.w && z.w <= 40_000 && 1 <= z.h && z.h <= 40_000}) (r : int) (c : int) (p : {p : int | is_place z r c p}) :
    {u : unit | (r = z.h || (p < z.n && p + (z.w - c) <= z.n)) && (r <> z.h || p = z.n + c) && (r = 0 || z.w <= p) && (z.h <= r + 1 || p + z.w < z.n) && z.n <= 1_600_000_000} =
  is_full_def z; is_place_def z r c p;
  let w = ghost_ (Bigint.of_int z.w) in let h = ghost_ (Bigint.of_int z.h) in let q = ghost_ (Bigint.of_int r) in
  let _ : {u : unit | r = z.h || Bigint.( <= ) (Bigint.add (Bigint.mul w q) w) (Bigint.mul w h)} = (if r < z.h then (let _ : {u : unit | Bigint.( <= ) 0Z (Bigint.mul w (Bigint.sub (Bigint.sub h q) 1Z))} = () in ()) else ()) in
  let _ : {u : unit | z.h <= r + 1 || Bigint.( <= ) (Bigint.add (Bigint.mul w q) (Bigint.mul 2Z w)) (Bigint.mul w h)} = (if r + 1 < z.h then (let _ : {u : unit | Bigint.( <= ) 0Z (Bigint.mul w (Bigint.sub (Bigint.sub h q) 2Z))} = () in ()) else ()) in
  let _ : {u : unit | r = 0 || Bigint.( <= ) w (Bigint.mul w q)} = (if 0 < r then (let _ : {u : unit | Bigint.( <= ) 0Z (Bigint.mul w (Bigint.sub q 1Z))} = () in ()) else ()) in
  let _ : {u : unit | Bigint.( <= ) (Bigint.mul w h) 1_600_000_000Z} = (let _ : {u : unit | Bigint.( <= ) 0Z (Bigint.mul (Bigint.sub 40_000Z w) h)} = () in ()) in ()

let (record_of @ total) (s : string) (z : {z : sizes | is_sized (View.contents s) z && is_full z}) (r : int) (c : int) (p : {p : int | is_place z r c p && r < z.h}) : {l : text | l === record (tangent_at (View.contents s) r c p)} =
  let b = ghost_ (View.contents s) in
  ghost_ (is_sized_def b z; is_place_def z r c p; rows_apart z r c p; tangent_at_def b r c p; east_def b r; south_def b r);
  let own = there_of s z r c p in let w = z.w in
  let x = rise (there_of s z r (c - 1) (p - 1)) own (there_of s z r (c + 1) (p + 1)) in
  let y = rise (there_of s z (r - 1) c (p - w)) own (there_of s z (r + 1) c (p + w)) in
  let e = word_of s (48 + 8 * r) in let f = word_of s (48 + 8 * z.h + 8 * r) in
  let t = tangent x y e f in
  ghost_ (record_def t);
  sixteen t.above (sixteen t.below [])

(* A place is used up by asking for its pixel, and the answer comes with the next place. *)
type spot = { r : int; c : int; p : int }
type step = Done | Next of text @@ aliased * spot
let (origin @ total) (s : string) (z : {z : sizes | is_sized (View.contents s) z}) : {q : spot | is_place z q.r q.c q.p && q.r = 0 && q.c = 0 && q.p = 0} @ unique = ghost_ (is_sized_def (View.contents s) z; is_place_def z 0 0 0); { r = 0; c = 0; p = 0 }
let (next @ total) (s : string) (z : {z : sizes | is_sized (View.contents s) z && is_full z}) (q : {q : spot | is_place z q.r q.c q.p} @ unique) :
    {a : step | match a with
      | Done -> records (View.contents s) q.r q.c q.p === []
      | Next (l, later) -> records (View.contents s) q.r q.c q.p === l :: records (View.contents s) later.r later.c later.p && is_place z later.r later.c later.p && q.p < later.p && later.p <= z.n} @ unique =
  let r = q.r in let c = q.c in let p = q.p in
  ghost_ (let b = View.contents s in is_sized_def b z; is_place_def z r c p; rows_apart z r c p; records_def b r c p; is_full_def z);
  if p < z.n then begin
    let l = record_of s z r c p in
    if c + 1 < z.w then begin ghost_ (is_place_def z r (c + 1) (p + 1)); Next (l, { r; c = c + 1; p = p + 1 }) end
    else begin
      ghost_ (let _ : {u : unit | Bigint.mul (Bigint.of_int z.w) (Bigint.of_int (r + 1)) = Bigint.add (Bigint.mul (Bigint.of_int z.w) (Bigint.of_int r)) (Bigint.of_int z.w)} = () in is_place_def z (r + 1) 0 (p + 1));
      Next (l, { r = r + 1; c = 0; p = p + 1 }) end end
  else Done
(* The sizes of a file that is not refused fit together. *)
let (full @ total) (b : characters) (z : {z : sizes | is_sized b z && refusal b = 0}) : {u : unit | is_full z} =
  is_sized_def b z; is_full_def z; refusal_def b; rows_def b; cols_def b; size_def b; whole_def (word b 0); whole_def (word b 8); whole_def (Bigint.mul (word b 32) (word b 40));
  is_side_def (word b 0); is_side_def (word b 8); let _ : {u : unit | Bigint.mul (word b 32) (word b 40) = Bigint.mul (Bigint.of_int z.w) (Bigint.of_int z.h)} = () in ()
