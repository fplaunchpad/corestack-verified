(* An array with the numbers of a list, written place by place in a total function. *)
open Borrow_iarray
open Cropland_laws

let (item_at @ total) (a : int iarray) (i : int) :
    {u : unit | Values.item a i = (match Vox_iarray.at a i with Some v -> v | None -> 0)} =
  Values.item_def a i; if 0 <= i && i < Iarray.length a then Vox_iarray.at_get a i else Vox_iarray.at_outside a i

(* A number written before place [k] leaves what is known of the places from [k] on. *)
let rec (kept @ total) (a : int iarray) (l : int list) (k : {k : int | Cells_spec.holds a l k})
    (j : {j : int | 0 <= j && j < k && j < Iarray.length a}) (v : int) : {u : unit | Cells_spec.holds (Vox_iarray.updated a j v) l k} =
  let b = Vox_iarray.updated a j v in
  Cells_spec.holds_def a l k; Cells_spec.holds_def b l k; Vox_iarray.updated_length a j v;
  match l with [] -> () | _ :: rest -> Vox_iarray.updated_read a j v k; item_at a k; item_at b k; kept a rest (k + 1) j v

(* Writes the list from place [k] on, from its end to its beginning. *)
let rec (write @ total) : (l : int list) -> (k : {k : int | 0 <= k}) -> (n : {n : int | n <= 1_000_000_000 && reaches l k n}) ->
    (a : {a : int Owned_array.t | Iarray.length (Owned_array.contents a) = n}) @ unique ->
    {b : int Owned_array.t | Iarray.length (Owned_array.contents b) = n && Cells_spec.holds (Owned_array.contents b) l k} @ unique =
  fun l k n a ->
  ghost_ (reaches_def l k n);
  match l with
  | [] -> let c = ghost_ (Owned_array.contents (borrow_ a)) in ghost_ (Cells_spec.holds_def c l k); a
  | v :: rest ->
    let b = write rest (k + 1) n a in
    let c = ghost_ (Owned_array.contents (borrow_ b)) in
    ghost_ (let d = Vox_iarray.updated c k v in
      kept c rest (k + 1) k v; Vox_iarray.updated_length c k v; Vox_iarray.updated_read c k v k; item_at d k;
      Cells_spec.holds_def d l k);
    Owned_array.set b k v

(* [space] gives the length. It is copied, and none of its numbers is left. *)
let (array_of @ total) (l : int list) (space : {s : int iarray | Iarray.length s <= 1_000_000_000
    && reaches l 0 (Iarray.length s)}) : {a : int iarray | Cells_spec.holds a l 0} =
  Owned_array.into_iarray (write l 0 (Iarray.length space) (Owned_array.of_iarray space))
