(* The program: from the inputs to the results, with one contract. *)
open Values
open Spec

let none : {u : unit | absent = -1} = let _n = absent in ()

(* Columns or rows of 30 m. The map of 10 m has three times as many, and at most 1,000,000. *)
type side = {n : int | 0 <= n && 3 * n <= 1_000_000}

(* {1 Pixels} *)

let (pixels @ total) (i : input) (w : {n : side | n = width i}) (h : {n : side | n = height i})
    (s : {s : Near.start | Iarray.length s.Near.answers = w && Iarray.length s.Near.wide = w && Iarray.length s.Near.all = h})
    (s3 : {s : Near.start | Iarray.length s.Near.answers = w && Iarray.length s.Near.wide = 3 * w && Iarray.length s.Near.all = h})
    (row : {r : figures iarray | Iarray.length r = w}) (rows : {r : figures iarray iarray | Iarray.length r = h}) :
    {r : figures iarray iarray | Iarray.length r = h && Fill.every (row_right i) r 0 h} =
  let roads = Marked i.roads in
  let streams = Marked i.streams in
  let houses = Built_up (i.choices.tie, i.years) in
  let near_roads = Near.nearest_rows Near.Each roads h h w w s in
  let near_streams = Near.nearest_rows Near.Each streams h h w w s in
  let near_houses = Near.nearest_rows Near.Third houses h (3 * h) w (3 * w) s3 in
  Fill.tabulate (row_right i) h (fun y ->
    let r = Fill.tabulate (at_pixel i y) w (fun x ->
      Pixel.pixel i x y (Near.at_place Near.Each roads h h w w near_roads x y)
        (Near.at_place Near.Each streams h h w w near_streams x y)
        (Near.at_place Near.Third houses h (3 * h) w (3 * w) near_houses x y)) row in
    ghost_ (row_right_def i y r);
    r) rows

(* {1 Sites} *)

let[@inline] (counts_of @ total) (i : input) (s : site) (what : counted) (x : int) (y : int)
    (f : {f : figures | (at_pixel i y) x f}) : {b : bool | b = counts i s what x y} =
  ghost_ (counts_def i s what x y; at_pixel_def i y x f; same_def f (figures i x y));
  cell s.pixels x y = 1 && (match what with Every -> true | With_class -> f.state = 4 | Suitable -> f.suits = 1)

let rec (row_number @ total) (i : input) (s : site) (what : counted) (y : int) (w : {n : side | n = width i})
    (r : {r : figures iarray | Iarray.length r = w && Fill.every (at_pixel i y) r 0 w})
    (x : {x : int | 0 <= x && x <= w}) (n : {n : int | n = in_row i s what y x && 0 <= n && n <= x}) :
    {n : int | n = in_row i s what y w && 0 <= n && n <= w} =
  if x = w then n
  else begin
    let f = Iarray.Refined.get r x in
    ghost_ (Fill.every_at (at_pixel i y) r x 0 w; in_row_def i s what y (x + 1));
    row_number i s what y w r (x + 1) (if counts_of i s what x y f then n + 1 else n)
  end
[@@decreases let x : int = x in let w : int = w in w - x]

let rec (rows_number @ total) (i : input) (s : site) (what : counted) (w : {n : side | n = width i})
    (h : {n : side | n = height i})
    (p : {r : figures iarray iarray | Iarray.length r = h && Fill.every (row_right i) r 0 h})
    (y : {y : int | 0 <= y && y <= h}) (n : {n : int | n = in_rows i s what y && 0 <= n && n <= 1_000_000 * y}) :
    {n : int | n = number i s what && 0 <= n && n <= 400_000_000_000} =
  ghost_ (number_def i s what);
  if y = h then n
  else begin
    let r = Iarray.Refined.get p y in
    ghost_ (Fill.every_at (row_right i) p y 0 h; row_right_def i y r; in_rows_def i s what (y + 1);
            in_row_def i s what y 0);
    rows_number i s what w h p (y + 1) (n + row_number i s what y w r 0 0)
  end
[@@decreases let y : int = y in let h : int = h in h - y]

let (number_of @ total) (i : input) (s : site) (what : counted) (w : {n : side | n = width i})
    (h : {n : side | n = height i})
    (p : {r : figures iarray iarray | Iarray.length r = h && Fill.every (row_right i) r 0 h}) :
    {n : int | n = number i s what && 0 <= n && n <= 400_000_000_000} =
  ghost_ (in_rows_def i s what 0);
  rows_number i s what w h p 0 0

let (answer @ total) (i : input) (s : site) (w : {n : side | n = width i}) (h : {n : side | n = height i})
    (p : {r : figures iarray iarray | Iarray.length r = h && Fill.every (row_right i) r 0 h}) :
    {a : answer | is_answer i s a} =
  let aridity_name = Levels.level_of aridity_scale s.mean_aridity in
  let l = Levels.level_of direction_scale s.mean_aspect in
  let aspect_name = if l = 8 then 0 else l in
  ghost_ (direction_def s.mean_aspect);
  let n = match i.choices.other with
    | Leave -> number_of i s With_class w h p | Count -> number_of i s Every w h p in
  let good = number_of i s Suitable w h p in
  ghost_ (divisor_def i s; Shares.most_def Shares.Per_ten_thousand);
  let share = Shares.share_of Rounding.Down Shares.Per_ten_thousand in
  let a =
    if not (binary i.choices.scale) || n = 0 then { suitable = absent; confidence = absent; aridity_name; aspect_name }
    else if 2 * good >= n then { suitable = 1; confidence = share good n absent; aridity_name; aspect_name }
    else { suitable = 0; confidence = share (n - good) n absent; aridity_name; aspect_name } in
  ghost_ (is_answer_def i s a; is_verdict_def i.choices.scale n good a.suitable a.confidence);
  a

(* {1 The whole} *)

(* Arrays to start from, for maps of [w] by [h] pixels of 30 m and [n] sites. Only their
   lengths matter: each is copied before it is filled. *)
type room = {
  line : int iarray;
  wide : int iarray;           (* a row of 10 m *)
  lines : int iarray iarray;
  row : figures iarray;
  rows : figures iarray iarray;
  results : answer iarray;
}

(* A map of more than 333,333 columns or rows is refused, and needs no arrays. *)
let[@def] fits (w : int) (h : int) (n : int) (r : room) =
  333_333 < w || 333_333 < h
  || (Iarray.length r.line = w && Iarray.length r.wide = 3 * w && Iarray.length r.lines = h
      && Iarray.length r.row = w && Iarray.length r.rows = h && Iarray.length r.results = n)

(* The program. It is total: it comes to an end and gives a result for every input. *)
let (run @ total) (i : input) (room : {r : room | fits (width i) (height i) (Iarray.length i.sites) r}) :
    {r : result | is_result i r} =
  ghost_ (fits_def (width i) (height i) (Iarray.length i.sites) room);
  let accepted = acceptable i in
  let r =
    if accepted then begin
      ghost_ (acceptable_def i; width_def i; height_def i);
      let w : {n : side | n = width i} = width i in
      let h : {n : side | n = height i} = height i in
      let p = pixels i w h { Near.answers = room.line; wide = room.line; all = room.lines }
        { Near.answers = room.line; wide = room.wide; all = room.lines } room.row room.rows in
      let answers = Fill.tabulate (at_site i) (Iarray.length i.sites) (fun k ->
        let s = Iarray.Refined.get i.sites k in
        let a = answer i s w h p in
        ghost_ (at_site_def i k a);
        a) room.results in
      { accepted; pixels = p; answers }
    end else { accepted; pixels = [: :]; answers = [: :] } in
  ghost_ (is_result_def i r);
  r

(* The arrays for [run]. This is not total: the library makes the arrays, and stops the
   program when there is no memory. *)
let room (i : input) : {r : room | fits (width i) (height i) (Iarray.length i.sites) r} =
  ghost_ (width_def i; height_def i);
  let w = width i in let h = height i in
  let small = w <= 333_333 && h <= 333_333 in
  let w = if small then w else 0 in let h = if small then h else 0 in
  let line = Fill.blank w 0 in
  let row = Fill.blank w nothing in
  let r = { line; wide = Fill.blank (3 * w) 0; lines = Fill.blank h line; row; rows = Fill.blank h row;
    results = Fill.blank (Iarray.length i.sites) no_answer } in
  ghost_ (fits_def (width i) (height i) (Iarray.length i.sites) r);
  r
