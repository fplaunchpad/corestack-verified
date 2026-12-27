(* The two lists of a watershed: laws and code. *)
open Cells_spec
open Cells_spec.Outline_spec
open Cells_spec.Outline_answer
open Cells_spec

(* {1 Laws} *)

type good_site = {s : site | good_part s.images && good_part s.rain && reached s}

(* No pixel of the outline is left out: a row and column of the grid that the images do not have is not in it. *)
let (nothing_left_out @ total) (s : good_site) (r : int) (c : int) :
    {u : unit | belongs s.grid (flat_region s.degree s.region) r c = false
      || (s.images.row <= r && r < s.images.row + s.images.down && s.images.col <= c && c < s.images.col + s.images.across)} =
  let p = s.images in let region = flat_region s.degree s.region in
  good_part_def p; reached_def s; belongs_def s.grid region r c; Outline_window.outside_def p.row p.col p.down p.across r c;
  if s.images.row <= r && r < s.images.row + s.images.down && s.images.col <= c && c < s.images.col + s.images.across then ()
  else Outline_window.region_outside s.grid p.row p.col p.down p.across region r c

let rec (times_grow @ total) (k : {k : int | 1 <= k && k <= 10_000}) (n : {n : int | 0 <= n && n <= 10_000}) :
    {u : unit | 0 <= Indices_spec.times k n && Indices_spec.times k n <= 10_000 * n} =
  Indices_spec.times_def k n; if n = 0 then () else times_grow k (n - 1)
[@@decreases let n : int = n in n]

(* Each number is larger than the one before it, and the first is [k] or more. *)
let[@def] rec rising (l : int list) (k : int) = match l with [] -> true | v :: rest -> k <= v && rising rest (v + 1)

let (rising_from @ total) (l : int list) (k : int) (m : {m : int | m <= k}) : {u : unit | rising l k = false || rising l m} =
  rising_def l k; rising_def l m; match l with [] -> () | _ :: _ -> ()

let rec (row_rises @ total) (s : good_site) (region : region) (r : {r : int | 0 <= r && r < s.images.down})
    (c : {c : int | 0 <= c && c <= s.images.across}) (rest : {l : int list | rising l (place s.images (r + 1) 0)}) :
    {u : unit | rising (row s region Crop r c rest) (place s.images r c)} =
  let p = s.images in
  good_part_def p; row_def s region Crop r c rest; place_def p r c; place_def p (r + 1) 0; Indices_spec.times_def p.across
    (r + 1);
  times_grow p.across r;
  if c = p.across then () else begin
    let next = row s region Crop r (c + 1) rest in
    row_rises s region r (c + 1) rest; place_def p r (c + 1); put_def s region Crop r c next;
    rising_from next (place p r c + 1) (place p r c); rising_def (place p r c :: next) (place p r c)
  end
[@@decreases let c : int = c in s.images.across - c]

let rec (rows_rise @ total) (s : good_site) (region : region) (r : {r : int | 0 <= r && r <= s.images.down}) :
    {u : unit | rising (rows s region Crop r) (place s.images r 0)} =
  let p = s.images in
  good_part_def p; rows_def s region Crop r; rising_def [] (place p r 0);
  if r = p.down then () else begin rows_rise s region (r + 1); row_rises s region r 0 (rows s region Crop (r + 1)) end
[@@decreases let r : int = r in s.images.down - r]

(* The list of the cropland has no pixel twice. *)
let (none_twice @ total) (s : good_site) : {u : unit | rising (listed s Crop) 0} =
  good_part_def s.images; listed_def s Crop; rows_rise s (flat_region s.degree s.region) 0; place_def s.images 0 0;
    Indices_spec.times_def s.images.across 0

(* {1 Code} *)

(* [w] is the window of the projected outline. It says in one step whether a pixel is in the outline. *)
let[@inline] (put_in @ total) (s : site) (region : region) (w : {w : window | window_right s.grid region w}) (which : which)
    (r : int) (c : int) (rest : int list) : {l : int list | l === put s region which r c rest} =
  let y = s.images.row + r in let x = s.images.col + c in
  ghost_ (put_def s region which r c rest; Outline_window.exact s.grid region w y x);
  if has w y x then
    (match which with
     | Every -> cell_under s y x :: rest
     | Crop -> if Values.get s.cropland (place s.images r c) = 1 then place s.images r c :: rest else rest)
  else rest

let rec (row_of @ total) (s : site) (region : region) (w : {w : window | window_right s.grid region w}) (which : which)
    (r : int) (c : {c : int | 0 <= c}) (rest : int list) : {l : int list | l === row s region which r c rest} =
  ghost_ (row_def s region which r c rest);
  if c < s.images.across then put_in s region w which r c (row_of s region w which r (c + 1) rest) else rest
[@@decreases let c : int = c in if c < s.images.across then s.images.across - c else 0]

let rec (rows_of @ total) (s : site) (region : region) (w : {w : window | window_right s.grid region w}) (which : which)
    (r : {r : int | 0 <= r}) : {l : int list | l === rows s region which r} =
  ghost_ (rows_def s region which r);
  if r < s.images.down then row_of s region w which r 0 (rows_of s region w which (r + 1)) else []
[@@decreases let r : int = r in if r < s.images.down then s.images.down - r else 0]

let rec (check @ total) (a : int iarray) (l : int list) (k : {k : int | 0 <= k}) : {b : bool | b = holds a l k} =
  ghost_ (holds_def a l k);
  match l with [] -> k = Iarray.length a | v :: rest -> k < Iarray.length a && Values.get a k = v && check a rest (k + 1)

(* Library code fills the array, and then it is compared with the list. *)
let array_of (l : int list) : {a : int iarray | holds a l 0} =
  let a = (Iarray.of_list : int list -> int iarray) l in
  if check a l 0 then a else failwith "an array was not filled with the numbers of its list"

(* The images reach around the outline, so its window is not refused. *)
let (window_of @ total) (s : good_site) : {w : window | window_right s.grid (flat_region s.degree s.region) w} =
  let region = flat_region s.degree s.region in
  match Outline_kernel.outline s.grid region with
  | Outline w -> ghost_ (right_def s.grid region (Outline w)); w
  | a ->
    let _never : {u : unit | false} = ghost_ (
      let p = s.images in good_part_def p; reached_def s; right_def s.grid region a;
      let on (q : {q : point | is_among q (corners region)}) : {u : unit | framed s.grid p.row p.col p.down p.across q} =
        Outline_window.one_framed s.grid p.row p.col p.down p.across (corners region) q in
      match a with
      | Outline _ -> ()
      | Too_wide (q, c, t) ->
        on q; on t; framed_def s.grid p.row p.col p.down p.across q; framed_def s.grid p.row p.col p.down p.across t;
        if c < p.col then Outline_window.columns_go_east s.grid c (p.col - 1) else Outline_window.columns_go_east s.grid
          (p.col + p.across) (c + 40_000)
      | Too_high (q, r, t) ->
        on q; on t; framed_def s.grid p.row p.col p.down p.across q; framed_def s.grid p.row p.col p.down p.across t;
        if r < p.row then Outline_window.rows_go_south s.grid r (p.row - 1) else Outline_window.rows_go_south s.grid
          (p.row + p.down) (r + 40_000)
      | Too_far q ->
        on q; framed_def s.grid p.row p.col p.down p.across q; far_def s.grid q;
        Outline_window.columns_go_east s.grid (-999_999_999_999) (p.col - 1); Outline_window.columns_go_east s.grid
          (p.col + p.across) 999_999_999_999;
        Outline_window.rows_go_south s.grid (-999_999_999_999) (p.row - 1); Outline_window.rows_go_south s.grid
          (p.row + p.down) 999_999_999_999) in
    { row = 0; col = 0; height = 0; width = 0; rows = [] }
