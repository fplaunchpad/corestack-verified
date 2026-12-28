(* Section 2: what mosaic_spec.ml gives out is right by mosaic_plain.ml, and the program gives out just that. *)
open Bigint
open Text_spec
open Mosaic_spec
module P = Mosaic_plain
module View = Vox_string_view

(* {1 The numbers of the file} *)

let (byte_is @ total) (b : characters) (i : int) : {u : unit | octet b i === P.byte_at b (of_int i) && P.is_byte (octet b i)} = octet_def b i; at_def b i; P.byte_at_def b (of_int i)
type near = {n : int | Stdlib.( <= ) 0 n && Stdlib.( <= ) n 2_000_000_000_000}
let (word_is @ total) (b : characters) (n : near) : {u : unit | word b n = P.number b (of_int n)} =
  let i = Stdlib.( * ) 8 n in let c (h : {h : int | Stdlib.( <= ) 0 h && Stdlib.( <= ) h 7}) : {u : unit | octet b (Stdlib.( + ) i h) === P.byte_at b (8Z * of_int n + of_int h) && P.is_byte (octet b (Stdlib.( + ) i h))} = byte_is b (Stdlib.( + ) i h) in
  c 0; c 1; c 2; c 3; c 4; c 5; c 6; c 7;
  word_def b n; upper_def b (Stdlib.( + ) i 4); four_def b i; four_def b (Stdlib.( + ) i 4); P.number_def b (of_int n);
  P.eight_def (octet b i) (octet b (Stdlib.( + ) i 1)) (octet b (Stdlib.( + ) i 2)) (octet b (Stdlib.( + ) i 3)) (octet b (Stdlib.( + ) i 4)) (octet b (Stdlib.( + ) i 5)) (octet b (Stdlib.( + ) i 6)) (octet b (Stdlib.( + ) i 7))

let[@def] is_sized (b : characters) (z : Mosaic.sizes) : bool = Mosaic.fits_in b z && of_int z.Mosaic.maps_ = P.maps b && of_int z.Mosaic.bands_ = P.bands b && of_int z.Mosaic.pixels_ = P.pixels b
let (sized @ total) (b : characters) (z : {z : Mosaic.sizes | Mosaic.fits_in b z}) : {u : unit | is_sized b z} =
  Mosaic.fits_in_def b z; is_sized_def b z; maps_def b; bands_def b; pixels_def b; word_is b 2; word_is b 3; word_is b 4; whole_def (word b 2); whole_def (word b 3); whole_def (word b 4); P.maps_def b; P.bands_def b; P.pixels_def b

let rec (start_is @ total) (b : characters) (z : {z : Mosaic.sizes | is_sized b z}) (k : {k : int | Stdlib.( <= ) 0 k && Stdlib.( <= ) k 100}) : {u : unit | of_int (start b k) = 5Z + 2Z * P.maps b + P.pixels b * P.bands b * of_int k} =
  is_sized_def b z; Mosaic.fits_in_def b z; start_def b k;
  if Stdlib.( = ) k 0 then () else begin
    let m = Stdlib.( - ) k 1 in start_is b z m; Mosaic.start_is b z m;
    let _ : {u : unit | P.pixels b * P.bands b * of_int k = P.pixels b * P.bands b * of_int m + P.pixels b * P.bands b} = () in () end
[@@decreases let k : int = k in k]
let (value_is @ total) (b : characters) (z : {z : Mosaic.sizes | is_sized b z}) (k : {k : int | Stdlib.( <= ) 0 k && Stdlib.( < ) k (maps b)}) (j : {j : int | Stdlib.( <= ) 0 j && Stdlib.( < ) j (size b)})
    (band : t) (p : {p : t | of_int j = P.pixels b * band + p}) : {u : unit | value b k j = P.value b (of_int k + 1Z) band p} =
  is_sized_def b z; Mosaic.fits_in_def b z; start_is b z k; Mosaic.start_is b z k; value_def b k j; P.value_def b (of_int k + 1Z) band p; word_is b (Stdlib.( + ) (start b k) j)

(* {1 Refusals} *)

let rec (odd_is @ total) (b : characters) (n : near) (stop : near) : {u : unit | P.some_odd b (of_int n) (of_int stop) === not (all_allowed b n stop)} =
  P.some_odd_def b (of_int n) (of_int stop); all_allowed_def b n stop;
  if Stdlib.( < ) n stop then begin word_is b n; let w = word b n in is_allowed_def w; is_missing_def w; between_def (-1_000_000_000_000) w 1_000_000_000_000; odd_is b (Stdlib.( + ) n 1) stop end else ()
[@@decreases let n : int = n in let stop : int = stop in if Stdlib.( < ) n stop then Stdlib.( - ) stop n else 0]
let rec (unlike_is @ total) (b : characters) (z : {z : Mosaic.sizes | is_sized b z}) (k : {k : int | Stdlib.( <= ) 0 k && Stdlib.( <= ) k (maps b)}) : {u : unit | maps_fit b 0 === (not (P.some_unlike b (of_int k)) && maps_fit b k)} =
  is_sized_def b z; Mosaic.fits_in_def b z; P.some_unlike_def b (of_int k);
  if Stdlib.( = ) k 0 then () else begin
    let m = Stdlib.( - ) k 1 in unlike_is b z m; maps_fit_def b m; word_is b (Stdlib.( + ) 5 (Stdlib.( * ) 2 m)); word_is b (Stdlib.( + ) 6 (Stdlib.( * ) 2 m)); word_is b 3; word_is b 4; P.bands_def b; P.pixels_def b end
[@@decreases let k : int = k in k]

let (sizes_made @ total) (b : characters) (u : {u : unit | between 1 (word b 2) 100 && between 1 (word b 3) 100 && between 1 (word b 4) 100_000_000}) : {z : Mosaic.sizes | is_sized b z} =
  let k = word b 2 in let n = word b 3 in let p = word b 4 in let area = n * p in
  let z = { Mosaic.maps_ = whole k; bands_ = whole n; pixels_ = whole p; size_ = whole area } in
  ghost_ (between_def 1 k 100; between_def 1 n 100; between_def 1 p 100_000_000; whole_def k; whole_def n; whole_def p; whole_def area; maps_def b; bands_def b; pixels_def b; size_def b; Mosaic.fits_in_def b z;
    (let _ : {u : unit | p <= n * p && n * p <= 100Z * p} = (let _ : {u : unit | 0Z <= (n - 1Z) * p && 0Z <= (100Z - n) * p} = () in ()) in ()); sized b z);
  z

let (refused_told @ total) (b : characters) : {u : unit | let why = of_int (refusal b) in if why = 0Z then P.is_accepted b else P.is_refused b why} =
  let why = of_int (refusal b) in
  refusal_def b; P.is_accepted_def b; P.is_refused_def b why; P.wrong_def b 1Z; P.wrong_def b 21Z; P.wrong_def b 22Z; P.wrong_def b 23Z; P.length_def b;
  word_is b 0; word_is b 1; word_is b 2; word_is b 3; word_is b 4; P.maps_def b; P.bands_def b; P.pixels_def b;
  between_def 0 (word b 0) 1; between_def 0 (word b 1) 1; between_def 1 (word b 2) 100; between_def 1 (word b 3) 100; between_def 1 (word b 4) 100_000_000;
  if between 1 (word b 2) 100 && between 1 (word b 3) 100 && between 1 (word b 4) 100_000_000 then begin
    let z = sizes_made b () in let k = maps b in
    is_sized_def b z; Mosaic.fits_in_def b z; P.values_end_def b; start_is b z k; start_is b z 0; Mosaic.start_is b z k; Mosaic.start_is b z 0; unlike_is b z k; maps_fit_def b k; odd_is b (start b 0) (start b k)
  end else ()

(* {1 The map of a pixel} *)

let[@def transparent] on_grid (b : characters) (band : t) (p : t) (j : int) = 0Z <= band && band < P.bands b && 0Z <= p && p < P.pixels b && of_int j = P.pixels b * band + p
let (good_is @ total) (b : characters) (v : t) : {u : unit | is_there b v === P.is_good b v} = is_there_def b v; is_missing_def v; P.is_good_def b v; word_is b 0

(* The values [j], [j] + P and so on are those of the bands from [band] on. *)
let rec (bands_are @ total) (b : characters) (z : {z : Mosaic.sizes | is_sized b z}) (k : {k : int | Stdlib.( <= ) 0 k && Stdlib.( < ) k (maps b)}) (band : {n : t | 0Z <= n && n <= P.bands b}) (p : {p : t | 0Z <= p && p < P.pixels b})
    (j : {j : int | of_int j = P.pixels b * band + p}) : {u : unit | some_band b k j === P.good_from b (of_int k + 1Z) band p} =
  is_sized_def b z; Mosaic.fits_in_def b z; some_band_def b k j; P.good_from_def b (of_int k + 1Z) band p;
  let n = ghost_ (P.pixels b) in let m = P.bands b in
  let _ : {u : unit | 0Z <= n * band} = () in
  if band = m then begin let _ : {u : unit | n * band = m * n} = () in () end
  else begin
    let _ : {u : unit | n * band + n <= m * n} = (let _ : {u : unit | 0Z <= n * (m - 1Z - band)} = () in ()) in
    value_is b z k j band p; good_is b (value b k j);
    let _ : {u : unit | n * (band + 1Z) = n * band + n} = () in bands_are b z k (band + 1Z) p (Stdlib.( + ) j (pixels b)) end
[@@decreases P.bands b - band]
let rec (good_has @ total) (b : characters) (k : t) (from : t) (band : {n : t | from <= n && n < P.bands b}) (p : {p : t | P.is_good b (P.value b k band p)}) : {u : unit | P.good_from b k from p} =
  P.good_from_def b k from p; if from = band then () else good_has b k (from + 1Z) band p
[@@decreases band - from]

(* [r] is the first map from 1 to [last] that settles the pixel, or 0 when none does. *)
let[@def] is_first (b : characters) (band : t) (p : t) (last : t) (r : t) : bool = if r = 0Z then P.none_settles b last band p else 1Z <= r && r <= last && P.settles b r band p && P.none_settles b (r - 1Z) band p
let rec (first_there_is @ total) (b : characters) (z : {z : Mosaic.sizes | is_sized b z && P.number b 1Z = 0Z}) (band : t) (p : t) (j : {j : int | Stdlib.( <= ) 0 j && Stdlib.( < ) j (size b) && on_grid b band p j})
    (k : {k : int | Stdlib.( <= ) 0 k && Stdlib.( <= ) k (maps b) && P.none_settles b (of_int k) band p}) : {u : unit | is_first b band p (P.maps b) (of_int (first_there b k j))} =
  is_sized_def b z; Mosaic.fits_in_def b z; first_there_def b k j; is_first_def b band p (P.maps b) (of_int (first_there b k j)); let next = of_int k + 1Z in
  P.none_settles_def b next band p; P.settles_def b next band p;
  if Stdlib.( = ) k (maps b) then () else begin value_is b z k j band p; good_is b (value b k j); if is_there b (value b k j) then () else first_there_is b z band p j (Stdlib.( + ) k 1) end
[@@decreases let k : int = k in Stdlib.( - ) 100 k]
let rec (first_with_is @ total) (b : characters) (z : {z : Mosaic.sizes | is_sized b z && P.number b 1Z <> 0Z}) (band : t) (p : {p : int | 0Z <= of_int p && of_int p < P.pixels b})
    (k : {k : int | Stdlib.( <= ) 0 k && Stdlib.( <= ) k (maps b) && P.none_settles b (of_int k) band (of_int p)}) : {u : unit | is_first b band (of_int p) (P.maps b) (of_int (first_with b k p))} =
  is_sized_def b z; Mosaic.fits_in_def b z; first_with_def b k p; is_first_def b band (of_int p) (P.maps b) (of_int (first_with b k p)); let next = of_int k + 1Z in
  P.none_settles_def b next band (of_int p); P.settles_def b next band (of_int p);
  if Stdlib.( = ) k (maps b) then () else begin bands_are b z k 0Z (of_int p) p; if some_band b k p then () else first_with_is b z band p (Stdlib.( + ) k 1) end
[@@decreases let k : int = k in Stdlib.( - ) 100 k]

(* When the first map that settles the pixel has no good value for this band, all others are hidden or have none. *)
let rec (settled @ total) (b : characters) (band : t) (p : t) (r : {r : t | 1Z <= r && P.settles b r band p}) (k : {k : t | r <= k}) : {u : unit | not (P.none_settles b k band p)} =
  P.none_settles_def b k band p; if k = r then () else settled b band p r (k - 1Z)
[@@decreases k - r]
let rec (none_below @ total) (b : characters) (band : t) (p : t) (m : {m : t | P.none_settles b m band p}) (k : {k : t | k <= m}) : {u : unit | P.none_settles b k band p} =
  P.none_settles_def b m band p; P.none_settles_def b k band p; if k = m || m <= 0Z then () else none_below b band p (m - 1Z) k
[@@decreases if 0Z <= m then m else 0Z]
let rec (hidden @ total) (b : characters) (band : {n : t | 0Z <= n && n < P.bands b}) (p : t) (last : t) (r : {r : t | is_first b band p last r && (r = 0Z || not (P.is_good b (P.value b r band p)))}) (k : {k : t | k <= last}) : {u : unit | P.all_hidden b k band p} =
  P.all_hidden_def b k band p; is_first_def b band p last r;
  if k <= 0Z then () else begin
    hidden b band p last r (k - 1Z);
    if r <> 0Z && r <= k - 1Z then settled b band p r (k - 1Z)
    else if r = k then ()
    else begin
      none_below b band p (if r = 0Z then last else r - 1Z) k; P.none_settles_def b k band p; P.settles_def b k band p;
      if P.is_good b (P.value b k band p) then good_has b k 0Z band p else () end end
[@@decreases if 0Z <= k then k else 0Z]

(* {1 The bytes of a record} *)

let (low_is @ total) (v : t) : {u : unit | of_int (low_byte v) = v mod 256Z && P.is_byte (low_byte v)} = low_byte_def v
let (record_is @ total) (v : {v : t | -9_223_372_036_854_775_808Z <= v && v <= 9_223_372_036_854_775_807Z}) (k : int) :
    {u : unit | match lowest 8 v k with
      | [ b0; b1; b2; b3; b4; b5; b6; b7; c ] -> P.is_byte b0 && P.is_byte b1 && P.is_byte b2 && P.is_byte b3 && P.is_byte b4 && P.is_byte b5 && P.is_byte b6 && P.is_byte b7 && Stdlib.( = ) c k && P.eight b0 b1 b2 b3 b4 b5 b6 b7 = v
      | _ -> false} =
  let v1 = v / 256Z in let v2 = v1 / 256Z in let v3 = v2 / 256Z in let v4 = v3 / 256Z in let v5 = v4 / 256Z in let v6 = v5 / 256Z in let v7 = v6 / 256Z in
  lowest_def 8 v k; lowest_def 7 v1 k; lowest_def 6 v2 k; lowest_def 5 v3 k; lowest_def 4 v4 k; lowest_def 3 v5 k; lowest_def 2 v6 k; lowest_def 1 v7 k; lowest_def 0 (v7 / 256Z) k;
  low_is v; low_is v1; low_is v2; low_is v3; low_is v4; low_is v5; low_is v6; low_is v7;
  P.eight_def (low_byte v) (low_byte v1) (low_byte v2) (low_byte v3) (low_byte v4) (low_byte v5) (low_byte v6) (low_byte v7)

let (value_small @ total) (b : characters) (n : near) : {u : unit | -9_223_372_036_854_775_808Z <= word b n && word b n <= 9_223_372_036_854_775_807Z} =
  word_def b n; let i = Stdlib.( * ) 8 n in upper_def b (Stdlib.( + ) i 4); four_def b i; four_def b (Stdlib.( + ) i 4);
  byte_is b i; byte_is b (Stdlib.( + ) i 1); byte_is b (Stdlib.( + ) i 2); byte_is b (Stdlib.( + ) i 3); byte_is b (Stdlib.( + ) i 4); byte_is b (Stdlib.( + ) i 5); byte_is b (Stdlib.( + ) i 6); byte_is b (Stdlib.( + ) i 7)

let (nine_told @ total) (b : characters) (z : {z : Mosaic.sizes | is_sized b z}) (band : t) (p : int) (j : {j : int | Stdlib.( <= ) 0 j && Stdlib.( < ) j (size b) && on_grid b band (of_int p) j}) : {u : unit | P.nine_right b band (of_int p) (record b p j)} =
  let q = of_int p in let k = taken_from b p j in
  is_sized_def b z; Mosaic.fits_in_def b z; record_def b p j; taken_from_def b p j; word_is b 1; P.nine_right_def b band q (record b p j); P.none_settles_def b 0Z band q;
  let r = if word b 1 = 0Z then first_there b 0 j else first_with b 0 p in
  (if word b 1 = 0Z then first_there_is b z band q j 0 else first_with_is b z band p 0);
  is_first_def b band q (P.maps b) (of_int r);
  (if Stdlib.( < ) 0 r then begin let m = Stdlib.( - ) r 1 in value_is b z m j band q; good_is b (value b m j); value_def b m j; Mosaic.start_is b z m; value_small b (Stdlib.( + ) (start b m) j); P.settles_def b (of_int r) band q end else ());
  let v = if Stdlib.( < ) 0 k then value b (Stdlib.( - ) k 1) j else -1_000_000_000_000_000_000Z in
  record_is v k;
  if Stdlib.( = ) k 0 then hidden b band q (P.maps b) (of_int r) (P.maps b) else ()

let rec (records_told @ total) (b : characters) (z : {z : Mosaic.sizes | is_sized b z}) (band : t) (p : int)
    (j : {j : int | Stdlib.( <= ) 0 j && Stdlib.( <= ) j (size b) && (on_grid b band (of_int p) j || (band = P.bands b && Stdlib.( = ) p 0 && Stdlib.( = ) j (size b)))}) : {u : unit | P.all_right b (records b p j) band (of_int p)} =
  is_sized_def b z; Mosaic.fits_in_def b z; records_def b p j; P.all_right_def b (records b p j) band (of_int p);
  let n = P.pixels b in let m = P.bands b in
  if band = m then ()
  else begin
    let _ : {u : unit | n * band + n <= m * n && (band <> m - 1Z || n * band + n = m * n) && n * (band + 1Z) = n * band + n} = (let _ : {u : unit | 0Z <= n * (m - 1Z - band)} = () in ()) in
    nine_told b z band p j;
    if of_int p + 1Z = n then records_told b z (band + 1Z) 0 (Stdlib.( + ) j 1) else records_told b z band (Stdlib.( + ) p 1) (Stdlib.( + ) j 1) end
[@@decreases let j : int = j in Stdlib.( - ) (size b) j]

let[@def] told_of (r : result) : P.told = match r with Refused why -> P.No why | Given l -> P.Yes l
let (result_told @ total) (b : characters) : {u : unit | P.right b (told_of (result b))} =
  result_def b; told_of_def (result b); P.right_def b (told_of (result b)); refused_told b;
  if Stdlib.( <> ) (refusal b) 0 then () else begin
    P.is_accepted_def b; P.wrong_def b 21Z; word_is b 2; word_is b 3; word_is b 4; P.maps_def b; P.bands_def b; P.pixels_def b; refusal_def b;
    let z = sizes_made b () in is_sized_def b z; Mosaic.fits_in_def b z; records_told b z 0Z 0 0 end

(* {1 The program}  It is asked for one record after the other until there is none, as run.ml does. *)

let rec (asked @ total) (s : string) (j : {j : Mosaic.job | Mosaic.is_job (View.contents s) j}) (q : {q : Mosaic.spot | Mosaic.is_spot (View.contents s) q.Mosaic.p q.Mosaic.i} @ unique) : {r : text list | r === records (View.contents s) q.Mosaic.p q.Mosaic.i} =
  ghost_ (Mosaic.is_job_def (View.contents s) j; Mosaic.fits_in_def (View.contents s) j.Mosaic.z);
  match Mosaic.next s j q with Mosaic.Done -> [] | Mosaic.Nine (t, later) -> let more = asked s j later in t :: more
[@@decreases Stdlib.( - ) 10_000_000_000 q.Mosaic.i]
let (everything @ total) (s : string) : {r : P.told | P.right (View.contents s) r && r === told_of (result (View.contents s))} =
  let b = ghost_ (View.contents s) in
  ghost_ (result_told b; result_def b; told_of_def (result b));
  match Mosaic.judge s with
  | Mosaic.Bad why -> P.No why
  | Mosaic.Good z -> let j = Mosaic.job_of s z in P.Yes (asked s j (Mosaic.origin s j))
