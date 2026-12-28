(* What the rule says to follow from it: a larger width never takes a point away. *)
open Bigint
open Land_spec
open Half_planes
open Meaning_laws
open Gap_spec

(* In a square with the side [s] that has the point [p] there is one with the side [r] that has it, when r is at most s. *)
let (smaller @ total) (r : up_0) (s : {s : t | r <= s}) (w : corner_at) (p : {p : corner | in_square s w (whole p)}) : {v : corner_at | in_square r v (whole p) && v.n = w.n
      && w.a <= v.a && v.a + r * v.n <= w.a + s * w.n && w.b <= v.b && v.b + r * v.n <= w.b + s * w.n} =
  let n = w.n in let x = n * p.x - r * n in let y = n * p.y - r * n in
  let v = { a = (if w.a < x then x else w.a); b = (if w.b < y then y else w.b); n } in
  ghost_ (in_square_def s w (whole p); in_square_def r v (whole p); Point_laws.scaled n r s; Point_laws.product n r); v
let (within @ total) (r : t) (s : t) (v : corner_at) (w : {w : corner_at | v.n = w.n && w.a <= v.a && v.a + r * v.n <= w.a + s * w.n && w.b <= v.b && v.b + r * v.n <= w.b + s * w.n}) (z : {z : point | in_square r v z}) :
    {o : unit | in_square s w z} =
  in_square_def r v z; in_square_def s w z; let m = z.m in
  Point_laws.scaled m w.a v.a; Point_laws.scaled m w.b v.b; Point_laws.scaled m (v.a + r * v.n) (w.a + s * w.n); Point_laws.scaled m (v.b + r * v.n) (w.b + s * w.n)
let (wider @ total) (t : up_0) (u : {u : t | t <= u}) (l : shed list) (p : {p : corner | kind_of t l p <> 0Z}) : {o : unit | kind_of u l p = kind_of t l p} =
  kind_of_def t l p; kind_of_def u l p;
  if on_land l p.x p.y then () else match free_square u l p with
    | None -> ()
    | Some w ->
      it_has_the_point u l p; let v = smaller (2Z * t) (2Z * u) w p in let z = none_is_free t l p v in within (2Z * t) (2Z * u) v w z; it_is_free u l p z
