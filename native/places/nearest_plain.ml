(* Section 8 of the rule a second time: the distance of each facility is rounded first, and the smallest is taken then. [l] are the facilities and [k] is
   a class. What [Sphere_spec.beyond] and [Sphere_spec.short] say of real distances is in lean/Asked.lean. *)
open Form_spec
open Shapes_plain

(* The square of the straight line between two positions on the sphere. *)
let[@def] straight (p : corner) (q : corner) : Bigint.t =
  let x (c : corner) : Bigint.t = Sphere_spec.across (big c.x) (big c.y) in let y (c : corner) : Bigint.t = Sphere_spec.along (big c.x) (big c.y) in let z (c : corner) : Bigint.t = Sphere_spec.up (big c.y) in
  let square (v : Bigint.t) (w : Bigint.t) : Bigint.t = Bigint.mul (Bigint.sub v w) (Bigint.sub v w) in
  Bigint.add (square (x p) (x q)) (Bigint.add (square (y p) (y q)) (square (z p) (z q)))
let[@def] farthest (u : unit) : Bigint.t = 20_015_114Z
(* The first number of metres from [m] on where the distance is not more than a half above it. *)
let[@def] rec metres_from (g : Bigint.t) (m : Bigint.t) : Bigint.t =
  if Bigint.( <= ) (farthest ()) m then farthest () else if Sphere_spec.beyond g m then metres_from g (Bigint.add m 1Z) else m
[@@decreases if Bigint.( < ) m (farthest ()) then Bigint.sub (farthest ()) m else 0Z]
let[@def] metres (g : Bigint.t) : Bigint.t = metres_from g 0Z
(* It can be that the distance is a half above [m]. *)
let[@def] in_doubt (g : Bigint.t) (m : Bigint.t) : bool = not (Bigint.equal m (farthest ())) && not (Sphere_spec.short g m)

let[@def] in_class (k : int) (h : line) : corner option = match h.place with At p -> if has k h then Some p else None | _ -> None
let[@def] rec smallest (p : corner) (k : int) (l : line list) : Bigint.t option =
  match l with
  | [] -> None
  | h :: later ->
    let r = smallest p k later in
    (match in_class k h with None -> r | Some q -> let m = metres (straight p q) in (match r with None -> Some m | Some n -> if Bigint.( < ) n m then r else Some m))
let[@def] rec some_doubt (p : corner) (k : int) (l : line list) (m : Bigint.t) : bool =
  match l with [] -> false | h :: later -> some_doubt p k later m || (match in_class k h with None -> false | Some q -> let g = straight p q in Bigint.equal (metres g) m && in_doubt g m)
(* The first line at [m] metres, counted on from [i], and how many there are. *)
let[@def] rec first_at (p : corner) (k : int) (l : line list) (m : Bigint.t) (i : int) : int =
  match l with [] -> 0 | h :: later -> if (match in_class k h with None -> false | Some q -> Bigint.equal (metres (straight p q)) m) then i else first_at p k later m (i + 1)
let[@def] rec how_many_at (p : corner) (k : int) (l : line list) (m : Bigint.t) : Bigint.t =
  match l with [] -> 0Z | h :: later -> Bigint.add (how_many_at p k later m) (if (match in_class k h with None -> false | Some q -> Bigint.equal (metres (straight p q)) m) then 1Z else 0Z)

let[@def] four (state : Bigint.t) (line : Bigint.t) (m : Bigint.t option) (tie : Bigint.t) (r : cell list) : bool =
  match r with
  | [] -> false
  | a :: more -> says a state && (match more with [] -> false | b :: more -> says b line && (match more with [] -> false | c :: more -> (match m with None -> is_missing c | Some m -> says c m)
      && (match more with [] -> false | d :: more -> says d tie && (match more with [] -> true | _ -> false))))
let[@def] row_says (f : place) (k : int) (l : line list) (r : cell list) : bool =
  match f with
  | At p ->
    (match smallest p k l with
     | None -> four 2Z 0Z None 0Z r
     | Some m -> if some_doubt p k l m then four 4Z 0Z None 0Z r else four 1Z (big (first_at p k l m 1)) (Some m) (if Bigint.( < ) 1Z (how_many_at p k l m) then 1Z else 0Z) r)
  | _ -> four 3Z 0Z None 0Z r
(* A place has a line for each class from [k] up to [last]. What is left of the answer behind them. *)
let[@def] rec classes_say (f : place) (k : int) (last : int) (l : line list) (a : cell list list) : cell list list option =
  if 1 <= k && k <= last then (match a with [] -> None | r :: rest -> if row_says f k l r then classes_say f (k + 1) last l rest else None) else Some a
[@@decreases let k : int = k in let last : int = last in if 1 <= k && k <= last then last - k + 1 else 0]
let[@def] rec answers (last : int) (l : line list) (m : line list) (a : cell list list) : bool =
  match m with [] -> (match a with [] -> true | _ -> false) | h :: later -> (match classes_say h.place 1 last l a with None -> false | Some rest -> answers last l later rest)
