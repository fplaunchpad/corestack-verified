(* The area sown and the usual area of a season a second time, by the bytes of the maps, and what follows from the rule of
   ../AREA_SOWN.md. All laws are for any place, season and ground areas. *)
open Stages
open Parts
open Shared_whole
open Source_spec

(* {1 In the bytes of the maps} *)

(* The byte of a place in map [k], -1 when there is no such map or no such place in it. *)
let[@def] byte_in (s : scene) (k : int) (r : int) (c : int) =
  match cover_of s.covers k with None -> -1 | Some t -> Outline_map.value_at t.raster r c

(* A byte from 1 to 13 is a class of land. 8 is one crop, in kharif, 10 two crops and 11 three. *)
let[@def] says_class (v : int) = 0 < v && v < 14
let[@def] says_kharif (v : int) = 7 < v && v < 12 && not (v = 9)

(* The place is inside the outline, and the maps of 2017 to 2024 and that of season [j] all have a class for it. *)
let[@def] compared_place (s : scene) (j : int) (r : int) (c : int) =
  inside s r c && says_class (byte_in s 0 r c) && says_class (byte_in s 1 r c) && says_class (byte_in s 2 r c)
  && says_class (byte_in s 3 r c) && says_class (byte_in s 4 r c) && says_class (byte_in s 5 r c) && says_class (byte_in s 6 r c)
  && says_class (byte_in s 7 r c) && says_class (byte_in s j r c)

(* 1 for a place that is compared, and for one that is compared and has a crop in kharif in map [k]. *)
let[@def] all_places : scene -> int -> (Shared_sums.place -> int) @ total = fun s j p -> if compared_place s j p.r p.c then 1 else 0
let[@def] sown_places : scene -> int -> int -> (Shared_sums.place -> int) @ total = fun s j k p ->
  if compared_place s j p.r p.c && says_kharif (byte_in s k p.r p.c) then 1 else 0

let (byte_code @ total) (s : scene) (k : int) (r : int) (c : int) :
    {u : unit | Pixel_spec.has_data (code s k r c) = (inside s r c && says_class (byte_in s k r c))
      && (Pixel_spec.has_data (code s k r c) = false || Pixel_spec.is_kharif (code s k r c) = says_kharif (byte_in s k r c))} =
  code_def s k r c; byte_in_def s k r c; inside_def s r c; Pixel_spec.has_data_def (code s k r c); Pixel_spec.is_kharif_def (code s k r c);
  says_class_def (byte_in s k r c); says_kharif_def (byte_in s k r c);
  match cover_of s.covers k with
  | None -> ()
  | Some t -> Zone.meaning_def (Outline_spec.belongs s.grid s.region r c) (Outline_map.value_at t.raster r c)

let (common_is @ total) (s : scene) (j : int) (r : int) (c : int) : {u : unit | is_common s j r c = compared_place s j r c} =
  is_common_def s j r c; compared_place_def s j r c; byte_code s j r c;
  let one (n : {n : int | 0 <= n && n < 8}) : {u : unit | data_before s (n + 1) r c
      = (inside s r c && says_class (byte_in s n r c) && data_before s n r c)} = data_before_def s (n + 1) r c; byte_code s n r c in
  data_before_def s 0 r c; one 0; one 1; one 2; one 3; one 4; one 5; one 6; one 7

(* A pixel that is compared has data in each of the first eight years. *)
let rec (data_in @ total) (s : scene) (n : {n : int | n <= 8}) (r : int) (c : {c : int | data_before s n r c})
    (k : {k : int | 0 <= k && k < n}) : {u : unit | Pixel_spec.has_data (code s k r c)} =
  data_before_def s n r c; if k = n - 1 then () else data_in s (n - 1) r c k
[@@decreases let n : int = n in if 0 < n then n else 0]

(* The areas are sums over the places with these bytes. *)
let (common_area @ total) (s : scene) (cm2 : (int -> int) @ total) (j : int) :
    {u : unit | let at = all_places s j in part_area s cm2 j Common = Shared_sums.sum times at cm2} =
  let a = part_share Common s j in let b = all_places s j in
  let (same @ total) (p : Shared_sums.place) : {u : unit | Shared_sums.value times a cm2 p = Shared_sums.value times b cm2 p} =
    Shared_sums.value_def times a cm2 p; Shared_sums.value_def times b cm2 p; part_share_def Common s j p; all_places_def s j p;
    in_part_def s j Common p.r p.c; common_is s j p.r p.c in
  part_area_def s cm2 j Common; Shared_sums.sum_same times a b cm2 cm2 same

let (sown_of @ total) (s : scene) (cm2 : (int -> int) @ total) (j : int) (k : {k : int | (0 <= k && k < 8) || k = j}) :
    {u : unit | let at = sown_places s j k in part_area s cm2 j (Sown k) = Shared_sums.sum times at cm2} =
  let q : Pixel_spec.part = Sown k in let a = part_share q s j in let b = sown_places s j k in
  let (same @ total) (p : Shared_sums.place) : {u : unit | Shared_sums.value times a cm2 p = Shared_sums.value times b cm2 p} =
    Shared_sums.value_def times a cm2 p; Shared_sums.value_def times b cm2 p; part_share_def q s j p; sown_places_def s j k p;
    in_part_def s j q p.r p.c; is_common_def s j p.r p.c; common_is s j p.r p.c; byte_code s k p.r p.c;
    if is_common s j p.r p.c && k <> j then data_in s 8 p.r p.c k else () in
  part_area_def s cm2 j q; Shared_sums.sum_same times a b cm2 cm2 same

(* The usual area is the sum of eight years, each on the common land of season [j] and none left out. *)
let (eight_years @ total) (s : scene) (cm2 : (int -> int) @ total) (j : int) :
    {u : unit | let k n = part_area s cm2 j (Sown n) in sown_years s cm2 j 8 = k 0 + k 1 + k 2 + k 3 + k 4 + k 5 + k 6 + k 7} =
  let one (n : {n : int | 0 <= n && n < 8}) : {u : unit | sown_years s cm2 j (n + 1)
    = sown_years s cm2 j n + part_area s cm2 j (Sown n)} = sown_years_def s cm2 j (n + 1) in
  sown_years_def s cm2 j 0; one 0; one 1; one 2; one 3; one 4; one 5; one 6; one 7

(* {1 What follows} *)

(* Both sides are missing together: when the common land has no area, and only then. *)
let (missing_together @ total) (s : scene) (cm2 : (int -> int) @ total) (j : int) (a : {a : Pixel_spec.compared | is_compared a s cm2 j
      && a.common <= 1_000_000_000_000_000}) :
    {u : unit | (sown_area s cm2 j = -1) = (a.common = 0) && (usual_area s cm2 j = -1) = (a.common = 0)
      && sown_area s cm2 j <= 8 * a.common && usual_area s cm2 j <= 8 * a.common} =
  is_compared_def a s cm2 j; sown_area_def s cm2 j; usual_area_def s cm2 j

let rec (years_same @ total) (s : scene) (t : scene) (x : (int -> int) @ total) (y : (int -> int) @ total) (j : int) (n : {n : int | 0 <= n && n <= 8})
    (same : ((k : {k : int | 0 <= k && k < 8}) -> {u : unit | part_area s x j (Sown k) = part_area t y j (Sown k)}) @ total) :
    {u : unit | sown_years s x j n = sown_years t y j n} =
  sown_years_def s x j n; sown_years_def t y j n; if n = 0 then () else begin same (n - 1); years_same s t x y j (n - 1) same end
[@@decreases let n : int = n in n]

(* What two scenes must share in a place for season [j]: it is common land in both or in none, and when it is, the same years
   have a crop in kharif there. Of a place outside the common land nothing more is asked. *)
let[@def] same_use (s : scene) (t : scene) (j : int) (k : int) (r : int) (c : int) =
  is_common s j r c = is_common t j r c
  && (is_common s j r c = false || Pixel_spec.is_kharif (code s k r c) = Pixel_spec.is_kharif (code t k r c))

let (part_alike @ total) (s : scene) (t : scene) (cm2 : (int -> int) @ total) (j : int) (q : Pixel_spec.part)
    (same : ((p : Shared_sums.place) -> {u : unit | in_part s j q p.r p.c = in_part t j q p.r p.c}) @ total) :
    {u : unit | part_area s cm2 j q = part_area t cm2 j q} =
  let a = part_share q s j in let b = part_share q t j in
  let (value @ total) (p : Shared_sums.place) : {u : unit | Shared_sums.value times a cm2 p = Shared_sums.value times b cm2 p} =
    Shared_sums.value_def times a cm2 p; Shared_sums.value_def times b cm2 p; part_share_def q s j p; part_share_def q t j p; same p in
  part_area_def s cm2 j q; part_area_def t cm2 j q; Shared_sums.sum_same times a b cm2 cm2 value

(* Land outside the common land has no influence on the area sown, on the usual area or on the common land itself. *)
let (only_common @ total) (s : scene) (t : scene) (cm2 : (int -> int) @ total) (j : int)
    (same : ((k : {k : int | (0 <= k && k < 8) || k = j}) -> (r : int) -> (c : int) -> {u : unit | same_use s t j k r c}) @ total) :
    {u : unit | sown_area s cm2 j = sown_area t cm2 j && usual_area s cm2 j = usual_area t cm2 j
      && part_area s cm2 j Common = part_area t cm2 j Common} =
  let whole : Pixel_spec.part = Common in
  let (all @ total) (p : Shared_sums.place) : {u : unit | in_part s j whole p.r p.c = in_part t j whole p.r p.c} =
    in_part_def s j whole p.r p.c; in_part_def t j whole p.r p.c; same j p.r p.c; same_use_def s t j j p.r p.c in
  let (sown @ total) (k : {k : int | (0 <= k && k < 8) || k = j}) :
      {u : unit | part_area s cm2 j (Sown k) = part_area t cm2 j (Sown k)} =
    let q : Pixel_spec.part = Sown k in
    let (one @ total) (p : Shared_sums.place) : {u : unit | in_part s j q p.r p.c = in_part t j q p.r p.c} =
      in_part_def s j q p.r p.c; in_part_def t j q p.r p.c; same k p.r p.c; same_use_def s t j k p.r p.c in
    part_alike s t cm2 j q one in
  let (each @ total) (k : {k : int | 0 <= k && k < 8}) : {u : unit | part_area s cm2 j (Sown k) = part_area t cm2 j (Sown k)} = sown k in
  part_alike s t cm2 j whole all; sown j; years_same s t cm2 cm2 j 8 each;
  sown_area_def s cm2 j; sown_area_def t cm2 j; usual_area_def s cm2 j; usual_area_def t cm2 j

let rec (data_alike @ total) (s : scene) (t : scene) (n : {n : int | 0 <= n && n <= 8}) (r : int) (c : int)
    (same : ((k : {k : int | 0 <= k && k < 8}) -> {u : unit | code s k r c = code t k r c}) @ total) :
    {u : unit | data_before s n r c = data_before t n r c} =
  data_before_def s n r c; data_before_def t n r c; if n = 0 then () else begin same (n - 1); data_alike s t (n - 1) r c same end
[@@decreases let n : int = n in n]

(* The figures of season [i] depend on the maps of the eight years and of year [i] alone. So a pixel that is missing only in a
   later year [j] leaves the comparison of season [j] and of no other. *)
let (other_season @ total) (s : scene) (t : scene) (cm2 : (int -> int) @ total) (i : int)
    (same : ((k : {k : int | (0 <= k && k < 8) || k = i}) -> (r : int) -> (c : int) -> {u : unit | code s k r c = code t k r c}) @ total) :
    {u : unit | sown_area s cm2 i = sown_area t cm2 i && usual_area s cm2 i = usual_area t cm2 i
      && part_area s cm2 i Common = part_area t cm2 i Common} =
  let (use @ total) (k : {k : int | (0 <= k && k < 8) || k = i}) (r : int) (c : int) : {u : unit | same_use s t i k r c} =
    let (here @ total) (n : {n : int | 0 <= n && n < 8}) : {u : unit | code s n r c = code t n r c} = same n r c in
    same_use_def s t i k r c; is_common_def s i r c; is_common_def t i r c; same k r c; same i r c; data_alike s t 8 r c here in
  only_common s t cm2 i use

(* {1 Land without a gap}  When each pixel of the watershed has data in the eight years and in year [j], all of the land is
   compared, and the areas are those of whole classes. *)

let rec (along_adds @ total) (a : (Shared_sums.place -> int) @ total) (b : (Shared_sums.place -> int) @ total)
    (c : (Shared_sums.place -> int) @ total) (d : (Shared_sums.place -> int) @ total) (cm2 : (int -> int) @ total)
    (r : int) (from : int) (n : {n : int | 0 <= n})
    (adds : ((p : Shared_sums.place) -> {u : unit | Shared_sums.value times d cm2 p
      = Shared_sums.value times a cm2 p + Shared_sums.value times b cm2 p + Shared_sums.value times c cm2 p}) @ total) :
    {u : unit | Shared_sums.along times d cm2 r from n
      = Shared_sums.along times a cm2 r from n + Shared_sums.along times b cm2 r from n + Shared_sums.along times c cm2 r from n} =
  Shared_sums.along_def times a cm2 r from n; Shared_sums.along_def times b cm2 r from n; Shared_sums.along_def times c cm2 r from n;
  Shared_sums.along_def times d cm2 r from n;
  if n = 0 then () else begin along_adds a b c d cm2 r from (n - 1) adds; adds { r; c = from + (n - 1) } end
[@@decreases let n : int = n in n]
let rec (over_adds @ total) (a : (Shared_sums.place -> int) @ total) (b : (Shared_sums.place -> int) @ total)
    (c : (Shared_sums.place -> int) @ total) (d : (Shared_sums.place -> int) @ total) (cm2 : (int -> int) @ total)
    (row : int) (n : {n : int | 0 <= n}) (col : int) (width : {n : int | 0 <= n})
    (adds : ((p : Shared_sums.place) -> {u : unit | Shared_sums.value times d cm2 p
      = Shared_sums.value times a cm2 p + Shared_sums.value times b cm2 p + Shared_sums.value times c cm2 p}) @ total) :
    {u : unit | Shared_sums.over times d cm2 row n col width = Shared_sums.over times a cm2 row n col width
      + Shared_sums.over times b cm2 row n col width + Shared_sums.over times c cm2 row n col width} =
  Shared_sums.over_def times a cm2 row n col width; Shared_sums.over_def times b cm2 row n col width;
  Shared_sums.over_def times c cm2 row n col width; Shared_sums.over_def times d cm2 row n col width;
  if n = 0 then () else begin
    over_adds a b c d cm2 row (n - 1) col width adds; along_adds a b c d cm2 (row + (n - 1)) col width adds
  end
[@@decreases let n : int = n in n]
let (sum_adds @ total) (a : (Shared_sums.place -> int) @ total) (b : (Shared_sums.place -> int) @ total)
    (c : (Shared_sums.place -> int) @ total) (d : (Shared_sums.place -> int) @ total) (cm2 : (int -> int) @ total)
    (adds : ((p : Shared_sums.place) -> {u : unit | Shared_sums.value times d cm2 p
      = Shared_sums.value times a cm2 p + Shared_sums.value times b cm2 p + Shared_sums.value times c cm2 p}) @ total) :
    {u : unit | Shared_sums.sum times d cm2
      = Shared_sums.sum times a cm2 + Shared_sums.sum times b cm2 + Shared_sums.sum times c cm2} =
  Shared_sums.sum_def times a cm2; Shared_sums.sum_def times b cm2; Shared_sums.sum_def times c cm2; Shared_sums.sum_def times d cm2;
  over_adds a b c d cm2 (-1_000_000_000_000) 2_000_000_000_000 (-1_000_000_000_000) 2_000_000_000_000 adds

(* The land with a crop in kharif of all of the watershed: classes 8, 10 and 11 of year [k]. *)
let[@def] kharif_classes (s : scene) (cm2 : (int -> int) @ total) (k : int) = class_ s cm2 k 8 + class_ s cm2 k 10 + class_ s cm2 k 11

(* The same over the first [n] years. *)
let[@def] rec whole_years (s : scene) (cm2 : (int -> int) @ total) (n : int) =
  if 0 < n then whole_years s cm2 (n - 1) + kharif_classes s cm2 (n - 1) else 0
[@@decreases let n : int = n in if 0 < n then n else 0]

let (class_share @ total) (s : scene) (cm2 : (int -> int) @ total) (k : int) (g : {g : int | 0 <= g && g <= 13}) (p : Shared_sums.place) :
    {u : unit | let m = Land_spec.Class g in let at = share m s k in Shared_sums.value times at cm2 p
      = (let v = code s k p.r p.c in if 1 <= v && v <= 14 && (if v = 14 then 0 else v) = g then Arith.times 1 (cm2 p.r) else 0)} =
  let m = Land_spec.Class g in let at = share m s k in let v = code s k p.r p.c in
  Shared_sums.value_def times at cm2 p; share_def m s k p; Land_spec.counts_def v; land_at_def s k p.r p.c; Land_spec.kind_of_def v;
  Land_spec.weight_def m (land_at s k p.r p.c); times_def (at p) (cm2 p.r); Source_laws.nothing (cm2 p.r)

let (kharif_whole @ total) (s : scene) (cm2 : (int -> int) @ total) (j : int) (k : {k : int | (0 <= k && k < 8) || k = j})
    (full : ((r : int) -> (c : int) -> {u : unit | is_common s j r c || inside s r c = false}) @ total) :
    {u : unit | part_area s cm2 j (Sown k) = kharif_classes s cm2 k} =
  let q : Pixel_spec.part = Sown k in let d = part_share q s j in
  let one = Land_spec.Class 8 in let two = Land_spec.Class 10 in let three = Land_spec.Class 11 in
  let a = share one s k in let b = share two s k in let c = share three s k in
  let (adds @ total) (p : Shared_sums.place) : {u : unit | Shared_sums.value times d cm2 p
      = Shared_sums.value times a cm2 p + Shared_sums.value times b cm2 p + Shared_sums.value times c cm2 p} =
    let v = code s k p.r p.c in
    class_share s cm2 k 8 p; class_share s cm2 k 10 p; class_share s cm2 k 11 p; Shared_sums.value_def times d cm2 p; part_share_def q s j p;
    in_part_def s j q p.r p.c; times_def (d p) (cm2 p.r); Source_laws.nothing (cm2 p.r); full p.r p.c; Pixel_spec.is_kharif_def v;
    code_def s k p.r p.c; inside_def s p.r p.c;
    match cover_of s.covers k with
    | None -> ()
    | Some t -> Zone.meaning_def (Outline_spec.belongs s.grid s.region p.r p.c) (Outline_map.value_at t.raster p.r p.c) in
  part_area_def s cm2 j q; kharif_classes_def s cm2 k; class__def s cm2 k 8; class__def s cm2 k 10; class__def s cm2 k 11;
  total_def one s cm2 k; total_def two s cm2 k; total_def three s cm2 k; sum_adds a b c d cm2 adds

let rec (years_whole @ total) (s : scene) (cm2 : (int -> int) @ total) (j : int) (n : {n : int | 0 <= n && n <= 8})
    (full : ((r : int) -> (c : int) -> {u : unit | is_common s j r c || inside s r c = false}) @ total) :
    {u : unit | sown_years s cm2 j n = whole_years s cm2 n} =
  sown_years_def s cm2 j n; whole_years_def s cm2 n;
  if n = 0 then () else begin kharif_whole s cm2 j (n - 1) full; years_whole s cm2 j (n - 1) full end
[@@decreases let n : int = n in n]

(* No place counts. *)
let[@def] nowhere : (Shared_sums.place -> int) @ total = fun p -> 0

let (land_whole @ total) (s : scene) (cm2 : (int -> int) @ total) (j : int)
    (full : ((r : int) -> (c : int) -> {u : unit | is_common s j r c || inside s r c = false}) @ total) :
    {u : unit | part_area s cm2 j Common = zone_of s cm2 j} =
  let whole : Pixel_spec.part = Common in let d = part_share whole s j in
  let land_ = Land_spec.Land in let gap = Land_spec.Class 0 in
  let a = share land_ s j in let b = share gap s j in
  let (adds @ total) (p : Shared_sums.place) : {u : unit | Shared_sums.value times d cm2 p
      = Shared_sums.value times a cm2 p + Shared_sums.value times b cm2 p + Shared_sums.value times nowhere cm2 p} =
    let v = code s j p.r p.c in nowhere_def p;
    class_share s cm2 j 0 p; Shared_sums.value_def times d cm2 p; Shared_sums.value_def times a cm2 p; Shared_sums.value_def times nowhere cm2 p;
    part_share_def whole s j p; share_def land_ s j p; Land_spec.counts_def v; land_at_def s j p.r p.c; Land_spec.kind_of_def v;
    Land_spec.weight_def land_ (land_at s j p.r p.c); in_part_def s j whole p.r p.c; is_common_def s j p.r p.c; Pixel_spec.has_data_def v;
    times_def (d p) (cm2 p.r); times_def (a p) (cm2 p.r); times_def 0 (cm2 p.r); Source_laws.nothing (cm2 p.r); full p.r p.c;
    code_def s j p.r p.c; inside_def s p.r p.c;
    match cover_of s.covers j with
    | None -> ()
    | Some t -> Zone.meaning_def (Outline_spec.belongs s.grid s.region p.r p.c) (Outline_map.value_at t.raster p.r p.c) in
  let (zero @ total) (p : Shared_sums.place) : {u : unit | Shared_sums.value times nowhere cm2 p = 0} =
    nowhere_def p; Shared_sums.value_def times nowhere cm2 p; times_def 0 (cm2 p.r); Source_laws.nothing (cm2 p.r) in
  let (away @ total) (r : int) (c : {c : int | Shared_sums.out 0 0 0 0 r c}) : {u : unit | Shared_sums.value times nowhere cm2 { r; c } = 0} =
    zero { r; c } in
  Shared_sums.window times nowhere cm2 0 0 0 0 away; Shared_sums.over_def times nowhere cm2 0 0 0 0;
  part_area_def s cm2 j whole; zone_of_def s cm2 j; class__def s cm2 j 0; total_def land_ s cm2 j; total_def gap s cm2 j;
  sum_adds a b nowhere d cm2 adds

(* The figures of a season without a gap: the common land is all land, the area sown is that of classes 8, 10 and 11 of year [j],
   and the usual area is that of the same classes in the eight years. *)
let (without_gap @ total) (s : scene) (cm2 : (int -> int) @ total) (j : int)
    (full : ((r : int) -> (c : int) -> {u : unit | is_common s j r c || inside s r c = false}) @ total) :
    {u : unit | part_area s cm2 j Common = zone_of s cm2 j
      && sown_area s cm2 j = (if zone_of s cm2 j <= 0 then -1 else 8 * kharif_classes s cm2 j)
      && usual_area s cm2 j = (if zone_of s cm2 j <= 0 then -1 else whole_years s cm2 8)} =
  land_whole s cm2 j full; kharif_whole s cm2 j j full; years_whole s cm2 j 8 full; sown_area_def s cm2 j; usual_area_def s cm2 j
