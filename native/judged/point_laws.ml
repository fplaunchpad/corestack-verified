(* The side of a cell and the point of a pixel a second time, as distances on the ground and not as quotients. *)
open Place
open Input_spec
open Input
open Rule_spec
open Cells
open Read_laws

(* A square with the side [n] pixels has at most [area] square metres, of which a hectare has 10,000. *)
let[@def] fits_in (n : int) (area : Bigint.t) = Bigint.( <= ) (Bigint.mul (Bigint.of_int (25 * n)) (Bigint.of_int (25 * n))) area
(* The side is the largest one that a cell of so many hectares can have. *)
let (side_told @ total) (b : accepted) : {u : unit | let g = side b in let area = Bigint.mul 10_000Z (Says.hectares b) in 4 <= g && g <= 4_000 && fits_in g area && not (fits_in (g + 1) area)} =
  accepted_is b; accepted_laid b; heads b; side_is b; let g = side b in let area = Bigint.mul 10_000Z (Says.hectares b) in
  fits_in_def g area; fits_in_def (g + 1) area; let r = root (Bigint.of_int (10_000 * hectares b)) 100_000 in
  squares (25 * g) r; squares (r + 1) (25 * (g + 1)); square_def (25 * g); square_def (25 * (g + 1))

(* From the point [a] to the centre of row [i], in half pixels: below 0 when the centre is north of the point. The same for columns, from west to east. *)
let[@def] from_point (g : int) (i : int) (a : Bigint.t) : Bigint.t = Bigint.sub (Bigint.of_int (2 * i + 1)) (Bigint.mul (Bigint.of_int (2 * g)) a)
let[@def] distance (g : int) (i : int) (a : Bigint.t) : Bigint.t = let v = from_point g i a in if Bigint.( < ) v 0Z then Bigint.neg v else v
(* The row belongs to the point: at most half a side north of it, or less than half a side south of it. *)
let[@def] belongs_to (g : int) (i : int) (a : int) = let v = from_point g i (Bigint.of_int a) in Bigint.( <= ) (Bigint.of_int (-g)) v && Bigint.( < ) v (Bigint.of_int g)

let (belongs_is @ total) (g : wide) (i : along) (a : int) : {u : unit | belongs_to g i a = (nearest g i = a)} =
  nearest_is g i; belongs_to_def g i a; let n = nearest g i in from_point_def g i (Bigint.of_int a);
  let w = Bigint.of_int (2 * g) in
  if a < n then Exact.grows 1Z (Bigint.sub (Bigint.of_int n) (Bigint.of_int a)) w else if n < a then Exact.grows 1Z (Bigint.sub (Bigint.of_int a) (Bigint.of_int n)) w else ()

(* No other point is nearer, and one that is equally near is north of it, or west. *)
let (nearest_told @ total) (g : wide) (i : along) (a : {a : int | belongs_to g i a}) (o : {o : Bigint.t | o <> Bigint.of_int a}) :
    {u : unit | 0 <= a && Bigint.( <= ) (distance g i (Bigint.of_int a)) (distance g i o) && (Bigint.( < ) (distance g i (Bigint.of_int a)) (distance g i o) || Bigint.( < ) o (Bigint.of_int a))} =
  belongs_is g i a; nearest_is g i; belongs_to_def g i a; let n = Bigint.of_int a in from_point_def g i n; from_point_def g i o; distance_def g i n; distance_def g i o;
  let w = Bigint.of_int (2 * g) in
  if Bigint.( < ) o n then Exact.grows 1Z (Bigint.sub n o) w else Exact.grows 1Z (Bigint.sub o n) w
