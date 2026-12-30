(* The two indices in the middle: the sizes and the squares have one order, so the definition and the second statement find the same two. *)
open Bigint
open Frac_spec
open Means_spec
open Plain_means
open Order_laws

let (product @ total) (a : {a : t | 0Z < a}) (b : {b : t | 0Z < b}) : {u : unit | 0Z < a * b} = ()
(* Squares of numbers from 0 on are in the order of the numbers. *)
let (squares_apart @ total) (x : {x : t | 0Z <= x}) (y : {y : t | x < y}) : {u : unit | x * x < y * y} = let _ : {u : unit | y * y = x * x + (y - x) * (y + x)} = () in product (y - x) (y + x)
let (squares_order @ total) (x : {x : t | 0Z <= x}) (y : {y : t | 0Z <= y}) : {u : unit | (x < y) === (x * x < y * y) && (x = y) === (x * x = y * y)} = if x < y then squares_apart x y else if y < x then squares_apart y x else ()
let (four_turned @ total) (a : t) (b : t) : {u : unit | (a * b) * (a * b) = (a * a) * (b * b)} = ()
let (up_product @ total) (a : {a : t | 0Z <= a}) (b : {b : t | 0Z <= b}) : {u : unit | 0Z <= a * b} = ()
let[@def] is_size (v : frac) : bool = 0Z <= v.top && 0Z < v.low
let (before_squared @ total) (x : {x : frac | is_size x}) (y : {y : frac | is_size y}) : {u : unit | before (squared x) (squared y) === before x y} =
  is_size_def x; is_size_def y; squared_def x; squared_def y; before_def x y; before_def (squared x) (squared y); up_product x.top y.low; up_product y.top x.low;
  four_turned x.top y.low; four_turned y.top x.low; squares_order (x.top * y.low) (y.top * x.low); squares_order x.low y.low
let (one_square @ total) (x : {x : frac | is_size x}) (y : {y : frac | is_size y}) : {u : unit | (squared x === squared y) === (x === y)} =
  is_size_def x; is_size_def y; squared_def x; squared_def y; squares_order x.top y.top; squares_order x.low y.low

(* {1 The lists} *)

let[@def] rec all_sizes (l : frac list) : bool = match l with [] -> true | v :: r -> is_size v && all_sizes r
let rec (put_squared @ total) (v : {v : frac | is_size v}) (l : {l : frac list | all_sizes l}) : {u : unit | squares (put_in v l) === put_in (squared v) (squares l) && all_sizes (put_in v l)} =
  put_in_def v l; squares_def l; squares_def (put_in v l); put_in_def (squared v) (squares l); all_sizes_def l; all_sizes_def (put_in v l); all_sizes_def []; squares_def [];
  match l with [] -> () | w :: r -> before_squared w v; put_squared v r; all_sizes_def (v :: l); squares_def (v :: l)
let rec (order_squared @ total) (l : {l : frac list | all_sizes l}) : {u : unit | squares (in_order l) === in_order (squares l) && all_sizes (in_order l)} =
  in_order_def l; squares_def l; all_sizes_def l; in_order_def (squares l); match l with [] -> squares_def [] | v :: r -> order_squared r; put_squared v (in_order r)
let rec (number_squared @ total) (l : {l : frac list | all_sizes l}) (j : {j : t | 1Z <= j && j <= many l}) : {u : unit | squared (number l j) === number (squares l) j && is_size (number l j)} =
  number_def l j; squares_def l; number_def (squares l) j; many_def l; all_sizes_def l; match l with [] -> () | _ :: r -> if j <= 1Z then () else number_squared r (j - 1Z)
let rec (sizes_are @ total) (l : {l : frac list | all_up l}) : {u : unit | squares (sizes l) === squares l && all_sizes (sizes l) && all_up (sizes l) && many (sizes l) = many l && all_up (squares l) && many (squares l) = many l} =
  sizes_def l; let s = sizes l in squares_def l; squares_def s; all_sizes_def s; all_up_def l; all_up_def s; many_def l; many_def s; all_up_def (squares l); many_def (squares l);
  match l, s with v :: r, w :: _ -> sizes_are r; is_up_def v; is_up_def w; is_size_def w; squared_def v; squared_def w; product v.low v.low; is_up_def (squared v) | _ -> ()
(* What stands among the squares is the square of an index, and the first index with it has the size that is asked for. *)
let rec (found @ total) (w : {w : frac | is_size w}) (l : {l : frac list | all_up l && holds (squared w) (squares l)}) : {u : unit | with_square (squared w) l === w} =
  let g = squared w in with_square_def g l; squares_def l; holds_def g (squares l); all_up_def l;
  match l with [] -> () | v :: r -> squared_def v; if v.top * v.top = g.top && v.low * v.low = g.low then begin is_up_def v; unsigned_def v; let u = unsigned v in is_size_def u; squared_def u; one_square u w end else found w r
let (place_is @ total) (l : {l : frac list | all_up l}) (j : {j : t | 1Z <= j && j <= many l}) : {u : unit | place_of_square l j === number (in_order (sizes l)) j} =
  let s = sizes l in let q = squares l in sizes_are l; order_squared s; order_told s; number_squared (in_order s) j; let w = number (in_order s) j in Middle_laws.at_place_is q j; place_is_rank q j; place_of_square_def l j; found w l
let (two_are @ total) (l : {l : frac list | all_up l && not (l === [])}) :
    {u : unit | let k = Plain_middle.size_of l in let v = two_middle l in v.lower === place_of_square l ((k + 1Z) / 2Z) && v.upper === place_of_square l (k / 2Z + 1Z)} =
  many_up l; Middle_laws.counts_are (whole 0Z) l; let k = many l in Middle_laws.halves k; two_middle_def l; sizes_are l; two_in_def (in_order (sizes l)) k; place_is l ((k + 1Z) / 2Z); place_is l (k / 2Z + 1Z)
