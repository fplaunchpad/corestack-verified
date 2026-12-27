(* The words of a result.

   They come in lines, one after another in the file: a line of one word, 1 for accepted and
   0 for refused, then a line for each row of pixels, then a line for each site. *)
open Spec

let[@def] figure_word (f : figures) (n : int) =
  if n = 0 then f.state else if n = 1 then f.suits else if n = 2 then f.land_class else if n = 3 then f.climate_score
  else if n = 4 then f.soil_score else if n = 5 then f.topography_score else if n = 6 then f.ecology_score
  else if n = 7 then f.distances_score else f.final_score

let[@def] answer_word (a : answer) (n : int) =
  if n = 0 then a.suitable else if n = 1 then a.confidence else if n = 2 then a.aridity_name else a.aspect_name

(* {1 Definition} *)

(* Word [k] of a row: nine for each pixel. *)
let[@def] pixel_word (r : figures iarray) (k : int) (v : int) =
  let x : int = Int.Refined.div k 9 in
  match Vox_iarray.at r x with Some f -> v = figure_word f (k - 9 * x) | None -> false

let[@def] row_line (rows : figures iarray iarray) (y : int) (l : int iarray) =
  match Vox_iarray.at rows y with
  | Some r -> Iarray.length r <= 1_000_000 && Iarray.length l = 9 * Iarray.length r && Fill.every (pixel_word r) l 0 (Iarray.length l)
  | None -> false

let[@def] site_line (a : answer) (l : int iarray) =
  Iarray.length l = 4 && Values.item l 0 = a.suitable && Values.item l 1 = a.confidence
  && Values.item l 2 = a.aridity_name && Values.item l 3 = a.aspect_name

let[@def] line_is (r : result) (n : int) (l : int iarray) =
  let h : int = Iarray.length r.pixels in
  if n = 0 then Iarray.length l = 1 && Values.item l 0 = (if r.accepted then 1 else 0)
  else if n <= h then row_line r.pixels (n - 1) l
  else match Vox_iarray.at r.answers (n - 1 - h) with Some a -> site_line a l | None -> false

let[@def] is_written (r : result) (lines : int iarray iarray) =
  let n : int = 1 + Iarray.length r.pixels + Iarray.length r.answers in
  Iarray.length lines = n && Fill.every (line_is r) lines 0 n

(* {1 Laws}  Where each number stands. *)

let (first @ total) (r : result) (lines : {l : int iarray iarray | is_written r l}) :
    {u : unit | match Vox_iarray.at lines 0 with Some l -> Iarray.length l = 1 && (Values.item l 0 = 1) = r.accepted | None -> false} =
  let n = 1 + Iarray.length r.pixels + Iarray.length r.answers in
  is_written_def r lines; Fill.every_at (line_is r) lines 0 0 n; Vox_iarray.at_get lines 0;
  line_is_def r 0 (Iarray.Refined.get lines 0)

(* The number [k] of the pixel in column [x] and row [y]. *)
let (figure @ total) (r : result) (lines : {l : int iarray iarray | is_written r l})
    (y : {y : int | 0 <= y && y < Iarray.length r.pixels}) (x : {x : int | 0 <= x && x <= 1_000_000_000}) (k : {k : int | 0 <= k && k < 9}) :
    {u : unit | match Vox_iarray.at r.pixels y, Vox_iarray.at lines (1 + y) with
      | Some row, Some l -> (match Vox_iarray.at row x with Some f -> Values.item l (9 * x + k) = figure_word f k | None -> true)
      | _, _ -> false} =
  let n = 1 + Iarray.length r.pixels + Iarray.length r.answers in
  is_written_def r lines; Fill.every_at (line_is r) lines (1 + y) 0 n; Vox_iarray.at_get lines (1 + y); Vox_iarray.at_get r.pixels y;
  let l = Iarray.Refined.get lines (1 + y) in
  let row = Iarray.Refined.get r.pixels y in
  line_is_def r (1 + y) l; row_line_def r.pixels y l;
  Vox_iarray.at_outside row x;
  if x < Iarray.length row then begin
    let j = 9 * x + k in
    Vox_iarray.at_get row x; Fill.every_at (pixel_word row) l j 0 (Iarray.length l);
    Values.item_def l j; pixel_word_def row j (Iarray.Refined.get l j)
  end else ()

let (answer @ total) (r : result) (lines : {l : int iarray iarray | is_written r l})
    (s : {s : int | 0 <= s && s < Iarray.length r.answers}) (k : {k : int | 0 <= k && k < 4}) :
    {u : unit | match Vox_iarray.at r.answers s, Vox_iarray.at lines (1 + Iarray.length r.pixels + s) with
      | Some a, Some l -> Iarray.length l = 4 && Values.item l k = answer_word a k | _, _ -> false} =
  let j = 1 + Iarray.length r.pixels + s in
  let n = 1 + Iarray.length r.pixels + Iarray.length r.answers in
  is_written_def r lines; Fill.every_at (line_is r) lines j 0 n; Vox_iarray.at_get lines j; Vox_iarray.at_get r.answers s;
  let l = Iarray.Refined.get lines j in
  let a = Iarray.Refined.get r.answers s in
  line_is_def r j l; site_line_def a l; answer_word_def a k

(* The same by name: the nine numbers of the pixel in column [x] and row [y], and the four of
   site [s]. *)
let (pixel_named @ total) (r : result) (lines : {l : int iarray iarray | is_written r l})
    (y : {y : int | 0 <= y && y < Iarray.length r.pixels}) (x : {x : int | 0 <= x && x <= 1_000_000_000}) :
    {u : unit | match Vox_iarray.at r.pixels y, Vox_iarray.at lines (1 + y) with
      | Some row, Some l -> (match Vox_iarray.at row x with
        | Some f -> let at = Values.item l in let k = 9 * x in
          at k = f.state && at (k + 1) = f.suits && at (k + 2) = f.land_class && at (k + 3) = f.climate_score && at (k + 4) = f.soil_score
          && at (k + 5) = f.topography_score && at (k + 6) = f.ecology_score && at (k + 7) = f.distances_score && at (k + 8) = f.final_score
        | None -> true)
      | _, _ -> false} =
  figure r lines y x 0; figure r lines y x 1; figure r lines y x 2; figure r lines y x 3; figure r lines y x 4; figure r lines y x 5;
  figure r lines y x 6; figure r lines y x 7; figure r lines y x 8;
  match Vox_iarray.at r.pixels y with
  | None -> ()
  | Some row -> (match Vox_iarray.at row x with
    | None -> ()
    | Some f -> figure_word_def f 0; figure_word_def f 1; figure_word_def f 2; figure_word_def f 3; figure_word_def f 4;
      figure_word_def f 5; figure_word_def f 6; figure_word_def f 7; figure_word_def f 8)

let (site_named @ total) (r : result) (lines : {l : int iarray iarray | is_written r l}) (s : {s : int | 0 <= s && s < Iarray.length r.answers}) :
    {u : unit | match Vox_iarray.at r.answers s, Vox_iarray.at lines (1 + Iarray.length r.pixels + s) with
      | Some a, Some l -> let at = Values.item l in
        at 0 = a.suitable && at 1 = a.confidence && at 2 = a.aridity_name && at 3 = a.aspect_name
      | _, _ -> false} =
  answer r lines s 0; answer r lines s 1; answer r lines s 2; answer r lines s 3;
  match Vox_iarray.at r.answers s with
  | None -> () | Some a -> answer_word_def a 0; answer_word_def a 1; answer_word_def a 2; answer_word_def a 3

(* {1 Program} *)

(* [pool] is long enough for the longest row, and [lines] has a place for each line. *)
let[@def] short (w : int) (_ : int) (row : figures iarray) = Iarray.length row <= 1_000_000 && 9 * Iarray.length row <= w

let[@def] fits (r : result) (pool : int iarray) (lines : int iarray iarray) =
  let w : int = Iarray.length pool in
  Iarray.length lines = 1 + Iarray.length r.pixels + Iarray.length r.answers
  && Fill.every (short w) r.pixels 0 (Iarray.length r.pixels)

let (write @ total) (r : result) (pool : int iarray) (lines : {l : int iarray iarray | fits r pool l}) :
    {l : int iarray iarray | is_written r l} =
  let h = Iarray.length r.pixels in
  let n = 1 + h + Iarray.length r.answers in
  ghost_ (fits_def r pool lines);
  let l = Fill.tabulate (line_is r) n (fun j ->
    if j = 0 then begin
      let l = [: if r.accepted then 1 else 0 :] in
      ghost_ (line_is_def r j l; Values.item_def l 0); l
    end else if j <= h then begin
      let row = Iarray.Refined.get r.pixels (j - 1) in
      ghost_ (Fill.every_at (short (Iarray.length pool)) r.pixels (j - 1) 0 h; short_def (Iarray.length pool) (j - 1) row);
      let m = 9 * Iarray.length row in
      let l = Fill.tabulate (pixel_word row) m (fun k ->
        let x = Int.Refined.div k 9 in
        let f = Iarray.Refined.get row x in
        let v = figure_word f (k - 9 * x) in
        ghost_ (pixel_word_def row k v; Vox_iarray.at_get row x);
        v) (Vox_iarray.sub pool 0 m) in
      ghost_ (line_is_def r j l; row_line_def r.pixels (j - 1) l; Vox_iarray.at_get r.pixels (j - 1)); l
    end else begin
      let a = Iarray.Refined.get r.answers (j - 1 - h) in
      let l = [: a.suitable; a.confidence; a.aridity_name; a.aspect_name :] in
      ghost_ (line_is_def r j l; site_line_def a l; Vox_iarray.at_get r.answers (j - 1 - h);
              Values.item_def l 0; Values.item_def l 1; Values.item_def l 2; Values.item_def l 3); l
    end) lines in
  ghost_ (is_written_def r l); l
