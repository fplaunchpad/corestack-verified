(* What a right answer for the bodies of a map is. Definition. *)
open Walk_spec
open Maps_spec

(* The first [n] pixels: a wet pixel has its own place, any other -1. *)
let[@def] rec marked (g : maps) (m : int iarray) (n : int) : bool @ ghost =
  ghost_ (if 0 < n then at m (n - 1) = (if is_wet g (n - 1) then n - 1 else -1) && marked g m (n - 1) else true)
[@@decreases let n : int = n in if 0 < n then n else 0]

(* The first [n] pixels have the number of their body. *)
let[@def] rec numbered (g : maps) (first : int iarray) (a : int iarray) (n : int) =
  if 0 < n then at a (n - 1) = number g first (n - 1) && numbered g first a (n - 1) else true
[@@decreases let n : int = n in if 0 < n then n else 0]

(* The bodies from number [b] on. *)
let[@def] rec listed (g : maps) (a : int iarray) (b : int) (l : body list) (all : int) =
  match l with [] -> b = all | r :: rest -> b < all && body_is g a b r && listed g a (b + 1) rest all

(* [map], [first] and [steps] are there for the proof alone. *)
type bodies = { numbers : int iarray; bodies : body list; map : int iarray @@ ghost; first : int iarray @@ ghost; steps : Bigint.t @@ ghost }
type answer = Refused of reason | Found of bodies

let[@def] found_right (g : maps) (b : bodies) : bool @ ghost =
  ghost_ (
    let n = Iarray.length b.map in
    n <= 2_500_000_000 && 0 < g.cols && g.cols <= 50_000
    && Bigint.equal (Bigint.of_int n) (Reach.pixels g) && marked g b.map n && Forest.is_first b.map g.join g.cols b.steps b.first
    && Iarray.length b.numbers = n && numbered g b.first b.numbers n && listed g b.numbers 0 b.bodies (before g b.first n))
let[@def] right (g : maps) (r : answer) : bool @ ghost =
  ghost_ (match refused g, r with
    | Some why, Refused said -> why === said
    | None, Found b -> found_right g b
    | _ -> false)
