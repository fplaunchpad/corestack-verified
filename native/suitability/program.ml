(* From the words of an input to the words of its result. *)
open Values
open Spec

type ran = { input : input; result : result; lines : int iarray iarray; doubts : Doubts.doubts }

let rec (short_rows @ total) (i : input) (g : figures iarray iarray) (h : {h : int | 0 <= h && h <= Iarray.length g})
    (n : {n : int | 0 <= n && n <= h && width i <= 333_333 && Fill.every (row_right i) g n h}) :
    {u : unit | Fill.every (Written.short (9 * width i)) g n h} =
  let w = 9 * width i in
  Fill.every_def (row_right i) g n h; Fill.every_def (Written.short w) g n h;
  if n < h then begin
    let r = Iarray.Refined.get g n in
    Vox_iarray.at_get g n; row_right_def i n r; Written.short_def w n r; short_rows i g h (n + 1)
  end else ()
[@@decreases let n : int = n in let h : int = h in h - n]

(* A map of accepted size, or 0. *)
let[@def] columns (i : input) (r : result) = if r.accepted then 9 * width i else 0

let (has_room @ total) (i : input) (r : {r : result | is_result i r}) (pool : {p : int iarray | Iarray.length p = columns i r})
    (lines : {l : int iarray iarray | Iarray.length l = 1 + Iarray.length r.pixels + Iarray.length r.answers}) :
    {u : unit | Written.fits r pool lines} =
  is_result_def i r; columns_def i r; Written.fits_def r pool lines;
  let h = Iarray.length r.pixels in
  if r.accepted then begin acceptable_def i; width_def i; short_rows i r.pixels h 0 end
  else Fill.every_def (Written.short 0) r.pixels 0 0

(* {1 The arrays}  Every array that the program fills begins as a copy of a part of one of these. *)

type store = {
  pools : Format_read.pools;
  zeros : int iarray;
  empty : int iarray iarray;
  figures : figures iarray;
  rows : figures iarray iarray;
  answers : answer iarray;
}

let[@def] enough (w : Spelled.words) (s : store) =
  Format_read.deep_enough w s.pools && Iarray.length s.zeros = 3_000_000 && Iarray.length s.empty = 1_500_000
  && Iarray.length s.figures = 333_333 && Iarray.length s.rows = 333_333 && Iarray.length s.answers = 1_000_000

(* A list of sites is no longer than any list. *)
let (few_sites @ total) (w : Spelled.words) (i : {i : input | Format.readable w && Format.input_is w i}) :
    {u : unit | Iarray.length i.sites <= 1_000_000} =
  let k = (Format.places w).p_sites in
  Format.readable_def w; Format.input_is_def w i; Format.places_def w; Format.sites_are_def w k i.sites; Format.sites_end_def w k;
  Spelled.list_is_def (Format.site_is w) (Format.site_end w) w k i.sites; Spelled.list_end_def Format.most (Format.site_end w) w k

let (room @ total) (w : Spelled.words) (s : {s : store | enough w s}) (i : {i : input | Iarray.length i.sites <= 1_000_000}) :
    {r : Whole.room | Whole.fits (width i) (height i) (Iarray.length i.sites) r} =
  ghost_ (enough_def w s; width_def i; height_def i);
  let columns = width i in let lines = height i in
  let small = columns <= 333_333 && lines <= 333_333 in
  let columns = if small then columns else 0 in let lines = if small then lines else 0 in
  let r = { Whole.line = Vox_iarray.sub s.zeros 0 columns; wide = Vox_iarray.sub s.zeros 0 (3 * columns);
    lines = Vox_iarray.sub s.empty 0 lines; row = Vox_iarray.sub s.figures 0 columns; rows = Vox_iarray.sub s.rows 0 lines;
    results = Vox_iarray.sub s.answers 0 (Iarray.length i.sites) } in
  ghost_ (Whole.fits_def (width i) (height i) (Iarray.length i.sites) r);
  r

(* {1 Everything that is calculated}  It is total: it comes to an end for any words. *)

let (run @ total) (w : Spelled.words) (s : {s : store | enough w s}) :
    {o : ran option | match o with
      | None -> not (Format.readable w)
      | Some o -> Format.readable w && Format.input_is w o.input && is_result o.input o.result && Written.is_written o.result o.lines} =
  ghost_ (enough_def w s);
  match Format_read.input w s.pools with
  | None -> None
  | Some input ->
    ghost_ (few_sites w input);
    let result = Whole.run input (room w s input) in
    ghost_ (width_def input; height_def input; is_result_def input result; acceptable_def input; columns_def input result);
    let pool = Vox_iarray.sub s.zeros 0 (columns input result) in
    let lines = Vox_iarray.sub s.empty 0 (1 + Iarray.length result.pixels + Iarray.length result.answers) in
    ghost_ (has_room input result pool lines);
    Some { input; result; lines = Written.write result pool lines; doubts = Doubts.look input }

(* The one function that is not total. The library makes the arrays, and stops the program when
   there is no memory. *)
let store (w : Spelled.words) : {s : store | enough w s} =
  let empty : int iarray = [: :] in let row : figures iarray = [: :] in
  let s = { pools = Format_read.make_pools w; zeros = Fill.blank 3_000_000 0; empty = Fill.blank 1_500_000 empty;
    figures = Fill.blank 333_333 nothing; rows = Fill.blank 333_333 row; answers = Fill.blank 1_000_000 no_answer } in
  ghost_ (enough_def w s); s
