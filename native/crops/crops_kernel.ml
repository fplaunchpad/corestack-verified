(* The code that ships. Every figure is proved right in the sense of [Crops_spec]. *)
open Crops_spec

let[@inline] (is_known @ total) (allowed : int) (y : year) : {b : bool | b = known allowed y} =
  ghost_ (known_def allowed y);
  y.gap <= allowed && y.gap < y.zone

let[@inline] (sown_of @ total) (y : good) :
    {s : int | s = sown y && 0 <= s && s <= 100_000_000_000_000} =
  ghost_ (sown_def y; Crops_laws.sown_range y);
  y.kharif + y.other + y.double + y.triple

let[@inline] (kharif_of @ total) (y : year) : {s : int | s = in_kharif y} =
  ghost_ (in_kharif_def y);
  y.kharif + y.double + y.triple

let[@inline] (crops_of @ total) (y : good) :
    {s : int | s = crops y && 0 <= s && s <= 300_000_000_000_000} =
  ghost_ (crops_def y; Crops_laws.crops_range y);
  y.kharif + y.other + 2 * y.double + 3 * y.triple

let (share @ total) (part : {a : int | 0 <= a && a <= 300_000_000_000_000})
    (of_ : {b : int | b <= 100_000_000_000_000}) : {q : int | is_share part of_ q} =
  if 0 < of_ then begin
    let q = Int.Refined.div (part * 10_000) of_ in
    ghost_ (is_share_def part of_ q; Quotient.whole_def (part * 10_000) of_ q);
    q
  end else begin
    ghost_ (is_share_def part of_ (-1));
    -1
  end

let rec (largest_of @ total) (allowed : int) (ys : good list) : {m : int | m = largest allowed ys} =
  ghost_ (largest_def allowed ys);
  match ys with
  | [] -> -1
  | y :: rest ->
    let m = largest_of allowed rest in
    let s = sown_of y in
    if is_known allowed y && m < s then s else m

let (figures @ total) (allowed : int) (m : {m : int | m <= 100_000_000_000_000}) (y : good) :
    {f : figures | right allowed m y f} =
  if is_known allowed y then begin
    let s = sown_of y in
    let c = crops_of y in
    let f = { sown_area = s; kharif_area = kharif_of y; crop_area = c; per_sown = share c s;
              share = share s m; per_largest = share c m } in
    ghost_ (right_def allowed m y f);
    f
  end else begin
    let f = { sown_area = -1; kharif_area = -1; crop_area = -1; per_sown = -1; share = -1;
              per_largest = -1 } in
    ghost_ (right_def allowed m y f);
    f
  end

let rec (rows @ total) (allowed : int) (m : {m : int | m <= 100_000_000_000_000}) (ys : good list) :
    {fs : figures list | all_right allowed m ys fs} =
  match ys with
  | [] -> let fs = [] in ghost_ (all_right_def allowed m ys fs); fs
  | y :: rest ->
    let f = figures allowed m y in
    let fs = rows allowed m rest in
    let all = f :: fs in
    ghost_ (all_right_def allowed m ys all);
    all

(* The figures of every year, against the largest sown area of the known years. *)
let (run @ total) (allowed : int) (ys : good list) :
    {fs : figures list | all_right allowed (largest allowed ys) ys fs} =
  ghost_ (Crops_laws.largest_range allowed ys);
  rows allowed (largest_of allowed ys) ys
