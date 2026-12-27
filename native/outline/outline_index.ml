(* The numbers of rows and columns that belong to a coordinate, by division without
   rounding. *)
open Bigint
open Outline_spec
open Outline_laws

(* {1 Division} *)

let (above @ total) (d : positive) (t : number) (r : number) :
    {u : unit | let d : number = d in (d * r > t) === (r > t / d)} =
  let d : number = d in
  let q = t / d in let m = ghost_ (t mod d) in
  let _exact : {o : unit | t = d * q + m && 0Z <= m && m < d} = () in
  let share (r : number) (q : number) (d : number) : {o : unit | (r - q) * d = d * r - d * q && (r - q - 1Z) * d = d * r - d * q - d} = () in
  share r q d; signs (r - q) d; signs (r - q - 1Z) d

let (below @ total) (d : positive) (t : number) (c : number) :
    {u : unit | let d : number = d in (d * c < t) === (c < (t - 1Z) / d + 1Z)} =
  above d (t - 1Z) c

let (twice @ total) (h : positive) : {d : positive | let h : number = h in d = 2Z * h} = let h : number = h in 2Z * h

let (divided @ total) (n : {n : number | n >= 0Z}) (d : positive) :
    {o : number * number | let d : number = d in let (q, m) = o in n = q * d + m && 0Z <= m && m < d && 0Z <= q && q <= n} =
  let d : number = d in let q = n / d in let m = n mod d in
  ghost_ (signs (q + 1Z) d; signs (0Z - q) d;
          let share (q : number) (d : number) : {o : unit | (q + 1Z) * d = q * d + d && (0Z - q) * d = 0Z - q * d && q * d = q * (d - 1Z) + q} = () in
          share q d; signs (0Z - q) (d - 1Z);
          let turn (q : number) (d : number) : {o : unit | (0Z - q) * (d - 1Z) = 0Z - q * (d - 1Z)} = () in turn q d);
  (q, m)

(* {1 The rows south of a height} *)

(* The first row whose centre is south of [y]. *)
let[@def] row_of (g : grid) (y : number) =
  let h : number = g.half_height in (g.north - y - h) / (2Z * h) + 1Z

let (row_of_is @ total) (g : grid) (y : number) (r : int) :
    {u : unit | (y > centre_y g r) === (of_int r >= row_of g y)} =
  row_of_def g y; centre_y_def g r;
  let d = twice g.half_height in let h : number = g.half_height in
  let expand (r : number) (h : number) : {o : unit | (2Z * r + 1Z) * h = (2Z * h) * r + h} = () in
  expand (of_int r) h; above d (g.north - y - h) (of_int r)

(* {1 The columns west of a point} *)

(* The number of the first column whose centre is not west of [x]. *)
let[@def] column_of (g : grid) (x : number) =
  let w : number = g.half_width in (x - g.west - w - 1Z) / (2Z * w) + 1Z

let (column_of_is @ total) (g : grid) (x : number) (c : int) :
    {u : unit | (centre_x g c < x) === (of_int c < column_of g x)} =
  column_of_def g x; centre_x_def g c;
  let d = twice g.half_width in let w : number = g.half_width in
  let expand (r : number) (h : number) : {o : unit | (2Z * r + 1Z) * h = (2Z * h) * r + h} = () in
  expand (of_int c) w; below d (x - g.west - w) (of_int c)

(* The first column whose centre is not west of the place where the edge from [low] up to
   [high] passes the height [y]. *)
let[@def] crossing (g : grid) (low : point) (high : point) (y : number) =
  let w : number = g.half_width in let e = high.y - low.y in
  ((y - low.y) * (high.x - low.x) - (g.west + w - low.x) * e - 1Z) / (2Z * w * e) + 1Z

let (crossing_is @ total) (g : grid) (low : point) (high : {p : point | low.y < p.y}) (y : number) (c : int) :
    {u : unit | east_of low high (centre_x g c) y === (of_int c < crossing g low high y)} =
  crossing_def g low high y; centre_x_def g c; east_of_def low high (centre_x g c) y;
  let e : positive = high.y - low.y in
  let w2 = twice g.half_width in let d = positive_product w2 e in
  let w : number = g.half_width in let e : number = e in
  let t = (y - low.y) * (high.x - low.x) in
  let expand (c : number) (w : number) (o : number) (e : number) :
      {u : unit | (o + (2Z * c + 1Z) * w) * e = (2Z * w * e) * c + (o + w) * e} = () in
  expand (of_int c) w (g.west - low.x) e;
  below d (t - (g.west + w - low.x) * e) (of_int c)

(* {1 Machine integers} *)

(* No row or column beyond a million million is ever used. *)
let[@def] clamp (n : number) : int =
  match to_int_opt n with
  | Some k -> if Stdlib.( < ) k (-1_000_000_000_000) then -1_000_000_000_000
    else if Stdlib.( < ) 1_000_000_000_000 k then 1_000_000_000_000 else k
  | None -> if n < 0Z then -1_000_000_000_000 else 1_000_000_000_000

let (clamp_is @ total) (n : number) (k : {k : int | of_int k >= -1_000_000_000_000Z && of_int k < 1_000_000_000_000Z}) :
    {u : unit | (of_int k < n) === (of_int k < of_int (clamp n))
      && of_int (clamp n) >= -1_000_000_000_000Z && of_int (clamp n) <= 1_000_000_000_000Z
      && (n < -1_000_000_000_000Z || n > 1_000_000_000_000Z || of_int (clamp n) = n)} =
  clamp_def n; let _known = to_int_opt n in ()
