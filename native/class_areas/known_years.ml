(* Entry 118 when every year is known: nothing is open, and the intensity is one, two or three crops for each
   pixel, times its area, over the area with a crop in at least one year. *)
open Area_spec
open Plain


let rec (none_missing @ total) (x : input) (j : {j : int | 0 <= j}) (n : {n : int | n <= 1_000}) (r : int) (c : int)
    (known : ((m : {m : int | 0 <= m && m < n}) -> {u : unit | not (gap (seen x m r c))}) @ total) : {u : unit | not (some_year_missing x j n r c)} =
  some_year_missing_def x j n r c; if j < n then begin known j; none_missing x (j + 1) n r c known end else ()
[@@decreases let j : int = j in let n : int = n in if j < n then n - j else 0]

let rec (no_pixels @ total) (x : input) (k : int) (m : int) (years : {n : int | 0 <= m && m < n && n <= 1_000}) (r : {r : int | 0 <= r && r < x.rows}) (n : {n : int | 0 <= n && n <= x.cols})
    (known : ((m : {m : int | 0 <= m && m < years}) -> (r : {r : int | 0 <= r && r < x.rows}) -> (c : {c : int | 0 <= c && c < x.cols && shed_of x r c = k}) -> {u : unit | not (gap (seen x m r c))}) @ total) :
    {u : unit | pixels x k (Year_or_ever_unknown (m, years)) r n = 0Z} =
  let p = Year_or_ever_unknown (m, years) in
  pixels_def x k p r n;
  if n = 0 then () else begin
    let c = n - 1 in
    no_pixels x k m years r c known; holds_def x p r c;
    if shed_of x r c = k then begin known m r c; none_missing x 0 years r c (fun j -> known j r c) end else ()
  end
[@@decreases let n : int = n in n]

let rec (no_size @ total) (x : input) (k : int) (m : int) (years : {n : int | 0 <= m && m < n && n <= 1_000}) (r : {r : int | 0 <= r && r <= x.rows && 0 <= x.cols})
    (known : ((m : {m : int | 0 <= m && m < years}) -> (r : {r : int | 0 <= r && r < x.rows}) -> (c : {c : int | 0 <= c && c < x.cols && shed_of x r c = k}) -> {u : unit | not (gap (seen x m r c))}) @ total) :
    {u : unit | size_to x k (Year_or_ever_unknown (m, years)) r = 0Z} =
  size_to_def x k (Year_or_ever_unknown (m, years)) r;
  if r = 0 then () else begin no_pixels x k m years (r - 1) x.cols known; no_size x k m years (r - 1) known end
[@@decreases let r : int = r in r]

let (all_known @ total) (x : {x : input | 0 <= x.rows && 0 <= x.cols}) (k : int) (m : int) (years : {n : int | 0 <= m && m < n && n <= 1_000})
    (o : {o : column | tells x k (Crops_grown (m, years)) o && not (size x k Everything = 0Z)})
    (known : ((m : {m : int | 0 <= m && m < years}) -> (r : {r : int | 0 <= r && r < x.rows}) -> (c : {c : int | 0 <= c && c < x.cols && shed_of x r c = k}) -> {u : unit | not (gap (seen x m r c))}) @ total) :
    {u : unit | at o.opened k = 0 && Bigint.of_int (at o.area k) = crop_area x k m && Bigint.of_int (at o.under k) = size x k (Ever (A_crop, years))
      && (size x k (Ever (A_crop, years)) = 0Z || nearest (crop_area x k m) (size x k (Ever (A_crop, years))) (at o.share k))} =
  tells_def x k (Crops_grown (m, years)) o; size_def x k (Year_or_ever_unknown (m, years)); no_size x k m years x.rows known
