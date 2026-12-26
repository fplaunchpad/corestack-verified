(* Sown area and cropping intensity of a watershed, from the areas of its classes
   of land. Specification.

   Areas are in square centimetres, shares in hundredths of a percent. -1 stands
   for a missing value. *)

(* One year of a watershed. The four crop classes of the land cover map are
   8 (one crop, in the kharif season), 9 (one crop, in another season),
   10 (two crops) and 11 (three crops). [gap] is the area without data and
   [zone] the area of the whole watershed. *)
type year = {
  kharif : int;
  other : int;
  double : int;
  triple : int;
  gap : int;
  zone : int;
}

(* The areas are real areas that fit in the watershed, which is at most
   10,000 square kilometres. *)
let[@def] fits (y : year) =
  0 <= y.kharif && y.kharif <= 100_000_000_000_000
  && 0 <= y.other && y.other <= 100_000_000_000_000
  && 0 <= y.double && y.double <= 100_000_000_000_000
  && 0 <= y.triple && y.triple <= 100_000_000_000_000
  && 0 <= y.gap && y.gap <= 100_000_000_000_000
  && y.zone <= 100_000_000_000_000
  && y.kharif + y.other + y.double + y.triple + y.gap <= y.zone

type good = {y : year | fits y}

(* A year is known when some land is mapped and at most [allowed] is not. *)
let[@def] known (allowed : int) (y : year) = y.gap <= allowed && y.gap < y.zone

let[@def] sown (y : year) = y.kharif + y.other + y.double + y.triple

(* Land with a crop in the kharif season. *)
let[@def] in_kharif (y : year) = y.kharif + y.double + y.triple

(* Land counted once for each crop. *)
let[@def] crops (y : year) = y.kharif + y.other + 2 * y.double + 3 * y.triple

(* [q] is [10,000 * part / of_] rounded down, or -1 when a part is missing or
   there is nothing to divide by. The products are exact. *)
module Quotient = struct
  open Bigint
  let[@def] whole (n : int) (d : int) (q : int) =
    of_int q * of_int d <= of_int n && of_int n < of_int q * of_int d + of_int d
end

let[@def] is_share (part : int) (of_ : int) (q : int) =
  if 0 <= part && 0 < of_ then 0 <= q && Quotient.whole (part * 10_000) of_ q else q = -1

(* The largest sown area of the known years, -1 when no year is known. *)
let[@def] rec largest (allowed : int) (ys : good list) =
  match ys with
  | [] -> -1
  | y :: rest ->
    let m = largest allowed rest in
    if known allowed y && m < sown y then sown y else m

(* What is reported for a year. [per_sown] is the number of crops for each unit of land
   sown that year. [share] is the sown area, and [per_largest] the number of crops,
   for each unit of the largest sown area of any year. *)
type figures = {
  sown_area : int;
  kharif_area : int;
  crop_area : int;
  per_sown : int;
  share : int;
  per_largest : int;
}

let[@def] right (allowed : int) (m : int) (y : year) (f : figures) =
  if known allowed y then
    f.sown_area = sown y && f.kharif_area = in_kharif y && f.crop_area = crops y
    && is_share (crops y) (sown y) f.per_sown
    && is_share (sown y) m f.share
    && is_share (crops y) m f.per_largest
  else
    f.sown_area = -1 && f.kharif_area = -1 && f.crop_area = -1
    && f.per_sown = -1 && f.share = -1 && f.per_largest = -1

(* One right row for each year, in order. *)
let[@def] rec all_right (allowed : int) (m : int) (ys : good list) (fs : figures list) =
  match ys with
  | [] -> (match fs with [] -> true | _ :: _ -> false)
  | y :: ys -> (match fs with [] -> false | f :: fs -> right allowed m y f && all_right allowed m ys fs)
