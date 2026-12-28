(* What a file of maps gives, said a second time on the numbers of its bytes. The places are products here
   and not steps from pixel to pixel. *)
open Years_spec
open Corrected
open Map_spec

(* {1 Where the bytes stand} *)

(* [p] times [n], as a sum. *)
let[@def] rec times (n : int) (p : int) = if p <= 0 then 0 else n + times n (p - 1)
[@@decreases let p : int = p in if p <= 0 then 0 else p]

(* The first byte of pixel [p]. *)
let[@def transparent] first (n : int) (p : int) = 53 + times (n + n) p

type years = Map_laws.years

(* No file of more than 10^12 bytes. *)
type few = {p : int | 0 <= p && p <= 1_000_000_000_000}

(* The sum is the product, in numbers without a bound. *)
let rec (times_is @ total) (n : {n : int | 6 <= n && n <= 80}) (p : {p : int | 0 <= p && p <= 1_000_000_000_001}) :
    {u : unit | Bigint.of_int (times n p) = Bigint.( * ) (Bigint.of_int n) (Bigint.of_int p) && 6 * p <= times n p && times n p <= 80 * p} =
  times_def n p; if p = 0 then () else times_is n (p - 1)
[@@decreases let p : int = p in p]

let rec (first_is @ total) (n : years) (p : few) : {u : unit | start n p = first n p && 53 + 12 * p <= start n p && start n p <= 53 + 80 * p} =
  start_def n p; times_def (n + n) p; if p = 0 then () else first_is n (p - 1)
[@@decreases let p : int = p in p]

let rec (later_starts @ total) (n : years) (p : few) (q : {q : few | p <= q}) : {u : unit | start n p <= start n q && (p = q || start n p + 2 * n <= start n q)} =
  start_def n q; if p = q then () else begin first_is n (q - 1); later_starts n p (q - 1) end
[@@decreases let q : int = q in q]

(* {1 What is refused} *)

(* What is wrong in a file: [Argument] and [Table] have the byte, [Class] and [Crop] the pixel and the year,
   and [Cut] the pixel that is not whole. *)
type wrong = Short | Years | Argument of int | Table of int | Class of int * int | Crop of int * int | Cut of int

let[@def] is_wrong (b : bytes) (w : wrong) =
  let size : int = Iarray.length b in
  let n : int = byte b 0 in
  match w with
  | Short -> size <= 52
  | Years -> n <= 5 || 41 <= n
  | Argument i -> (i = 1 || i = 2 || i = 3) && (match byte b i with 0 | 1 -> false | _ -> true)
  | Table i -> 4 <= i && i <= 52 && (match byte b i with 0 -> false | 1 -> (match i with 4 | 12 | 20 | 28 | 36 | 44 | 52 -> true | _ -> false) | _ -> true)
  | Class (p, t) -> 0 <= p && p < 1_000_000_000_000 && 1 <= t && t <= n && first n (p + 1) <= size && not (Plain.good_class (byte b (first n p + t - 1)))
  | Crop (p, t) -> 0 <= p && p < 1_000_000_000_000 && 1 <= t && t <= n && first n (p + 1) <= size && not (Plain.good_crop (byte b (first n p + n + t - 1)))
  | Cut p -> 0 <= p && p < 1_000_000_000_000 && first n p < size && size < first n (p + 1)

(* The table of a file, place after place. *)
let (table_byte @ total) (b : bytes) (k : {k : int | 0 <= k && k < 49}) : {u : unit | Values.item (rule_in b).table k = byte b (4 + k) && Iarray.length (rule_in b).table = 49} =
  rule_in_def b; Map_laws.row_length b 4 49; Words_laws.table_from (row b 4 49) k; Map_laws.row_at b 4 49 k; Words.zeros ()

(* The first 53 bytes: with a wrong byte they are refused, *)
let (header_right @ total) (b : {b : bytes | header_good b}) (w : wrong) :
    {u : unit | match w with Short | Years | Argument _ | Table _ -> not (is_wrong b w) | _ -> true} =
  header_good_def b; is_wrong_def b w; let r = rule_in b in rule_in_def b;
  rule_good_def r; yes_or_no_def r.later; yes_or_no_def r.same; yes_or_no_def r.again;
  match w with
  | Table i -> if 4 <= i && i <= 52 then begin table_byte b (i - 4); Told.good_places r.table 0 (i - 4); Plain.good_place_def r.table (i - 4) end else ()
  | _ -> ()

(* and without one they are accepted. *)
let (header_wrong @ total) (b : {b : bytes | not (header_good b)}) : {w : wrong | is_wrong b w} =
  header_good_def b; let r = rule_in b in rule_in_def b;
  rule_good_def r; yes_or_no_def r.later; yes_or_no_def r.same; yes_or_no_def r.again;
  is_wrong_def b Short; is_wrong_def b Years; is_wrong_def b (Argument 1); is_wrong_def b (Argument 2); is_wrong_def b (Argument 3); table_byte b 0;
  if Iarray.length b < 53 then Short
  else if byte b 0 < 6 || 40 < byte b 0 then Years
  else if not (table_good r.table 0) then begin
    let k = Told.bad_place r.table 0 in table_byte b k; Plain.good_place_def r.table k; is_wrong_def b (Table (k + 4)); Table (k + 4) end
  else if byte b 1 <> 0 && byte b 1 <> 1 then Argument 1
  else if byte b 2 <> 0 && byte b 2 <> 1 then Argument 2
  else Argument 3

let (history_sizes @ total) (b : bytes) (n : years) (at : int) : {u : unit | let h = history_at b n at in size h.y = n && size h.crop = n} =
  history_at_def b n at; Map_laws.row_size b at n; Map_laws.row_size b (at + n) n

(* A file that is accepted has nothing wrong, *)
let (nothing_wrong @ total) (b : {b : bytes | 0 <= pixels b && Iarray.length b <= 1_000_000_000_000}) (w : wrong) : {u : unit | not (is_wrong b w)} =
  pixels_def b; header_right b w; is_wrong_def b w; Map_laws.whole_file b;
  let n = byte b 0 in let k = pixels b in
  header_good_def b; start_def n 0; Map_laws.fits b n 53;
  let there (p : {p : few | p <= 999_999_999_999}) : {u : unit | if p < k then first n (p + 1) <= Iarray.length b && start n p = first n p else Iarray.length b <= first n p} =
    first_is n p; first_is n (p + 1); if p < k then later_starts n (p + 1) k else later_starts n k p in
  match w with
  | Class (p, t) ->
    if 0 <= p && p <= 999_999_999_999 && 1 <= t && t <= n then begin
      there p; first_is n (p + 1); first_is n p; start_def n (p + 1);
      if p < k then begin
        Map_laws.pixel_good b p; let h = history_at b n (start n p) in
        history_good_def h; Map_laws.year_at b n p t; history_sizes b n (start n p); Agree.nth_is h.y t; Lists.good_years h.y t; is_class_def (year h.y t) end
      else () end else ()
  | Crop (p, t) ->
    if 0 <= p && p <= 999_999_999_999 && 1 <= t && t <= n then begin
      there p; first_is n (p + 1); first_is n p; start_def n (p + 1);
      if p < k then begin
        Map_laws.pixel_good b p; let h = history_at b n (start n p) in
        history_good_def h; Map_laws.year_at b n p t; history_sizes b n (start n p); Agree.nth_is h.crop t; Lists.good_crops h.crop t; is_crop_def (year h.crop t) end
      else () end else ()
  | Cut p -> if 0 <= p && p <= 999_999_999_999 then there p else ()
  | _ -> ()

let rec (sound_is_few @ total) (b : {b : bytes | Iarray.length b <= 1_000_000_000_000}) (n : years) (p : {p : int | 0 <= p && Map_laws.sound b n p}) : {u : unit | p <= Iarray.length b && p <= start n p && start n p <= Iarray.length b + 53} =
  Map_laws.sound_def b n p; start_def n p; if p = 0 then () else sound_is_few b n (p - 1)
[@@decreases let p : int = p in p]

(* and in one that is refused something is wrong. *)
let (what_wrong @ total) (b : {b : bytes | pixels b < 0 && Iarray.length b <= 1_000_000_000_000}) : {w : wrong | is_wrong b w} =
  let f = Map_laws.fault b in
  Map_laws.is_fault_def b f;
  if not (header_good b) then header_wrong b
  else begin
    header_good_def b; let n = byte b 0 in
    match f with
    | Map_laws.Header -> Short
    | Map_laws.At_pixel p ->
      sound_is_few b n p; first_is n p; times_def (n + n) (p + 1); is_wrong_def b (Cut p);
      if Iarray.length b < start n p + 2 * n then Cut p
      else begin
        let h = history_at b n (start n p) in
        history_good_def h; history_sizes b n (start n p);
        if not (classes_good h.y) then begin
          let t = Told.bad_class h.y in Map_laws.year_at b n p t; is_wrong_def b (Class (p, t)); Class (p, t) end
        else begin
          let t = Told.bad_crop h.crop in Map_laws.year_at b n p t; is_wrong_def b (Crop (p, t)); Crop (p, t) end
      end
  end

(* {1 What is written} *)

(* A file with [k] pixels has 53 + 2 n k bytes. *)
let (how_many @ total) (b : {b : bytes | 0 <= pixels b && Iarray.length b <= 1_000_000_000_000}) : {u : unit | Iarray.length b = first (byte b 0) (pixels b) && pixels b <= Iarray.length b} =
  pixels_def b; header_good_def b; Map_laws.whole_file b; let n = byte b 0 in Map_laws.fits b n 53; first_is n (pixels b)

(* Pixel [p] and its year [t]. The classes are those that [plain.ml] says for the history whose values are
   the bytes of this pixel, with the arguments and the table of the first bytes. [k] is a place of the table. *)
let (pixel_says @ total) (b : {b : bytes | Iarray.length b <= 1_000_000_000_000}) (p : {p : int | 0 <= p && p < pixels b}) (t : {t : int | 1 <= t && t <= byte b 0}) (k : {k : int | 0 <= k && k <= 48}) :
    {u : unit | let n = byte b 0 in let r = rule_in b in let h = history_at b n (start n p) in
      Plain.says r h (pixel b p) n t && out_row b p === (pixel b p).classes
      && r.later = byte b 1 && r.same = byte b 2 && r.again = byte b 3 && Iarray.length r.table = 49 && Values.item r.table k = byte b (4 + k)
      && Plain.nth h.y (t - 1) = byte b (first n p + (t - 1)) && Plain.nth h.crop (t - 1) = byte b (first n p + n + (t - 1))} =
  Map_laws.pixel_good b p; header_good_def b; how_many b;
  let n = byte b 0 in pixel_def b p;
  let r = rule_in b in let h = history_at b n (start n p) in
  answer_def r h; history_good_def h; history_sizes b n (start n p); result_of_def r h;
  Told.says r h (pixel b p) t; out_row_def b p; table_byte b k; rule_in_def b; first_is n p; Map_laws.year_at b n p t

let rec (status_place @ total) (n : {n : int | 6 <= n && n <= 40}) (t : {t : int | 1 <= t && t <= n + 1}) (k : {k : int | 0 <= k && k <= n - t}) :
    {u : unit | Plain.nth (status_from n t) k = status_at n (t + k)} =
  status_from_def n t; Plain.nth_def (status_from n t) k; if k = 0 then () else status_place n (t + 1) (k - 1)
[@@decreases let k : int = k in k]

let rec (status_length @ total) (n : {n : int | 6 <= n && n <= 40}) (t : {t : int | 1 <= t && t <= n + 1}) : {u : unit | Plain.has_length (status_from n t) (n - t + 1)} =
  status_from_def n t; Plain.has_length_def (status_from n t) (n - t + 1); if t <= n then status_length n (t + 1) else ()
[@@decreases let n : int = n in let t : int = t in n - t + 1]

(* The first row has n bytes: 1 for a year that is final and 0 for the last one. *)
let (status_says @ total) (b : {b : bytes | 6 <= byte b 0 && byte b 0 <= 40}) (t : {t : int | 1 <= t && t <= byte b 0}) :
    {u : unit | Plain.has_length (out_row b (-1)) (byte b 0) && Plain.nth (out_row b (-1)) (t - 1) = (if t < byte b 0 then 1 else 0)} =
  let n = byte b 0 in out_row_def b (-1); status_length n 1; status_place n 1 (t - 1); status_at_def n t
