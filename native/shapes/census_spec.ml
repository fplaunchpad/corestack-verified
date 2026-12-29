(* Section 6 of the rule: the census record of a water body. Definition. *)
open Bigint
open Shape_spec
open Text_order

type noarea = Zero | Only
type keep = Closest | First
type water = { land_ : outline; size_ : t; own : letters option list }
type point = { px : t; py : t; pkx : t; pky : t; psize : t option; fields : letters option list }
type census = { reach : t; noarea : noarea; keep : keep; columns : letters list; census_columns : letters list; waters : water list; points : point list }

let[@def] near (reach : t) (o : outline) (p : point) : bool = belongs o p.px p.py || one_near p.pkx p.pky reach 1Z (all_edges o) p.px p.py

(* {1 The best}  A key is a rank and a difference, and missing for what is no candidate. The lowest rank is best, then the smallest difference, then the
   first place. Places are counted from 1, and 0 is none. *)

type key = { rank : t; far : t }
let[@def] better (p : key) (q : key) : bool = p.rank < q.rank || (p.rank = q.rank && p.far < q.far)
type best = { at_ : t; key : key option }
let[@def] rec best_of (i : t) (l : key option list) : best =
  match l with
  | [] -> { at_ = 0Z; key = None }
  | k :: rest -> let b = best_of (i + 1Z) rest in (match k, b.key with None, _ -> b | Some _, None -> { at_ = i; key = k } | Some p, Some q -> if better q p then b else { at_ = i; key = k })

let[@def] gap (a : t) (b : t) : t = if a < b then b - a else a - b
(* {1 A point chooses a body} *)
let[@def] rec near_keys (reach : t) (size : t) (l : water list) (p : point) : key option list =
  match l with [] -> [] | w :: rest -> (if near reach w.land_ p then Some { rank = 0Z; far = gap w.size_ size } else None) :: near_keys reach size rest p
let[@def] rec candidates (l : key option list) : t = match l with [] -> 0Z | None :: rest -> candidates rest | Some _ :: rest -> 1Z + candidates rest
let[@def] choice (c : census) (p : point) : t =
  match p.psize with
  | Some s -> (best_of 1Z (near_keys c.reach s c.waters p)).at_
  | None -> let l = near_keys c.reach 0Z c.waters p in (match c.noarea with Zero -> (best_of 1Z l).at_ | Only -> if candidates l = 1Z then (best_of 1Z l).at_ else 0Z)
let[@def] rec choices (c : census) (l : point list) : t list = match l with [] -> [] | p :: rest -> choice c p :: choices c rest

(* {1 A body keeps a point} *)
let[@def] keep_key (c : census) (size : t) (p : point) : key =
  match c.keep with
  | First -> { rank = 0Z; far = 0Z }
  | Closest -> (match p.psize with Some s -> { rank = 0Z; far = gap size s } | None -> (match c.noarea with Zero -> { rank = 0Z; far = gap size 0Z } | Only -> { rank = 1Z; far = 0Z }))
let[@def] rec keep_keys (c : census) (size : t) (b : t) (l : point list) (chosen : t list) : key option list =
  match l, chosen with p :: rest, k :: later -> (if k = b then Some (keep_key c size p) else None) :: keep_keys c size b rest later | _ -> []
let[@def] rec kept (c : census) (b : t) (l : water list) (chosen : t list) : t list =
  match l with [] -> [] | w :: rest -> (best_of 1Z (keep_keys c w.size_ b c.points chosen)).at_ :: kept c (b + 1Z) rest chosen

(* {1 Columns} *)
let[@def] uid (u : unit) : letters = [ 117Z; 105Z; 100Z ]
let[@def] rec has_name (l : letters list) (n : letters) : bool = match l with [] -> false | m :: rest -> same_text m n || has_name rest n
let[@def] rec new_columns (own : letters list) (l : letters list) : letters list =
  match l with [] -> [] | n :: rest -> if has_name own n || same_text n (uid ()) then new_columns own rest else n :: new_columns own rest
let[@def] rec names_and (a : letters list) (b : letters list) : letters list = match a with [] -> b | n :: rest -> n :: names_and rest b
let[@def] all_columns (c : census) : letters list = names_and c.columns (new_columns c.columns c.census_columns)
(* The value in the column [n], missing when there is none. *)
let[@def] rec value_of (names : letters list) (values : letters option list) (n : letters) : letters option =
  match names, values with m :: names_rest, v :: values_rest -> if same_text m n then v else value_of names_rest values_rest n | _ -> None
let[@def] rec point_no (l : point list) (i : t) : point option = match l with [] -> None | p :: rest -> if i = 1Z then Some p else point_no rest (i - 1Z)
let[@def] value_in (c : census) (w : water) (p : point option) (n : letters) : letters option =
  let own = value_of c.columns w.own n in
  match p with
  | None -> own
  | Some p -> if same_text n (uid ()) then own else (match value_of c.census_columns p.fields n with None -> own | Some v -> Some v)
let[@def] rec values_in (c : census) (w : water) (p : point option) (l : letters list) : letters option list = match l with [] -> [] | n :: rest -> value_in c w p n :: values_in c w p rest
let[@def] rec all_values (c : census) (l : water list) (keeps : t list) : letters option list list =
  match l, keeps with w :: rest, k :: later -> values_in c w (point_no c.points k) (all_columns c) :: all_values c rest later | _ -> []
