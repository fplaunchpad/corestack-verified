(* The sums of a group, put together from sums for each class. A pixel stands in one of 257 places: its class, or 256 when it has none. *)
open Group_spec

let[@def] nothing (u : unit) : tally = { m = 0Z; s = 0Z; k = 0Z; ks = 0Z; q = 0Z }
let[@def] plus (t : tally) (u : tally) : tally = { m = Bigint.add t.m u.m; s = Bigint.add t.s u.s; k = Bigint.add t.k u.k; ks = Bigint.add t.ks u.ks; q = Bigint.add t.q u.q }
(* One pixel more. *)
let[@def] added (p : pixel) (t : tally) : tally =
  match p.value with
  | None -> { t with m = Bigint.add 1Z t.m; s = Bigint.add p.weight t.s }
  | Some v -> { m = Bigint.add 1Z t.m; s = Bigint.add p.weight t.s; k = Bigint.add 1Z t.k; ks = Bigint.add p.weight t.ks; q = Bigint.add (Bigint.mul p.weight v) t.q }
let[@def] place_of (p : pixel) : int = match p.kind with None -> 256 | Some c -> if 0 <= c && c <= 255 then c else 256
(* The sums over the pixels that stand in one of the places [cs]. *)
let[@def] rec gather (cs : int list) (l : pixel list) : tally = match l with [] -> nothing () | p :: later -> if among (place_of p) cs then added p (gather cs later) else gather cs later

let (tally_none @ total) (g : group) : {u : unit | tally_of g [] === nothing ()} =
  tally_of_def g []; members_def g []; knowns_def []; size_def []; weights_def []; products_def []; nothing_def ()
let (tally_more @ total) (g : group) (p : pixel) (l : pixel list) : {u : unit | tally_of g (p :: l) === (if is_member g p then added p (tally_of g l) else tally_of g l)} =
  let own = members g l in tally_of_def g (p :: l); tally_of_def g l; members_def g (p :: l); added_def p (tally_of g l);
  if is_member g p then begin knowns_def (p :: own); size_def (p :: own); weights_def (p :: own); let seen = knowns own in size_def (p :: seen); weights_def (p :: seen); products_def (p :: seen); product_def p end else ()

(* {1 The places of a group} *)

let[@def] rec all_in (cs : int list) (top : int) : bool = match cs with [] -> true | c :: later -> 0 <= c && c <= top && all_in later top
let rec (in_range @ total) (c : int) (top : int) (cs : {cs : int list | all_in cs top}) : {u : unit | not (among c cs) || (0 <= c && c <= top)} =
  all_in_def cs top; among_def c cs; match cs with [] -> () | _ :: later -> in_range c top later
(* From [n] down to 0. *)
let[@def] rec down (n : int) : int list = if 0 <= n && n <= 256 then n :: down (n - 1) else []
[@@decreases let n : int = n in if 0 <= n then n + 1 else 0]
let rec (in_down @ total) (c : int) (n : {n : int | -1 <= n && n <= 256}) : {u : unit | among c (down n) = (0 <= c && c <= n) && all_in (down n) 256} =
  down_def n; among_def c (down n); all_in_def (down n) 256; if 0 <= n then in_down c (n - 1) else ()
[@@decreases let n : int = n in if 0 <= n then n + 1 else 0]
(* Each entry once. *)
let[@def] rec once (l : int list) : int list = match l with [] -> [] | c :: later -> let r = once later in if among c r then r else c :: r
let[@def] rec apart (l : int list) : bool = match l with [] -> true | c :: later -> not (among c later) && apart later
let rec (once_told @ total) (v : int) (top : int) (l : int list) : {u : unit | among v (once l) = among v l && apart (once l) && (not (all_in l top) || all_in (once l) top)} =
  once_def l; apart_def (once l); among_def v l; among_def v (once l); all_in_def l top; all_in_def (once l) top; match l with [] -> () | _ :: later -> once_told v top later
let rec (down_apart @ total) (n : {n : int | -1 <= n && n <= 256}) : {u : unit | apart (down n)} =
  down_def n; apart_def (down n); if 0 <= n then begin down_apart (n - 1); in_down n (n - 1) end else ()
[@@decreases let n : int = n in if 0 <= n then n + 1 else 0]

let[@def] places (g : group) : int list = match g with All -> down 256 | Listed l -> once l
(* The classes of a list are from 0 to 255. *)
let[@def] is_group (g : group) : bool = match g with All -> true | Listed l -> all_in l 255
let (place_told @ total) (g : {g : group | is_group g}) (p : pixel) : {u : unit | among (place_of p) (places g) = is_member g p} =
  is_group_def g; places_def g; is_member_def g p; place_of_def p;
  match g with
  | All -> in_down (place_of p) 256
  | Listed l -> once_told (place_of p) 255 l; in_range (place_of p) 255 l; (match p.kind with None -> () | Some c -> in_range c 255 l)
let (places_fair @ total) (g : {g : group | is_group g}) : {u : unit | apart (places g) && all_in (places g) 256} =
  is_group_def g; places_def g;
  match g with All -> in_down 0 256; down_apart 256 | Listed l -> once_told 0 255 l; let rec (wider @ total) (cs : {cs : int list | all_in cs 255}) : {u : unit | all_in cs 256} = all_in_def cs 255; all_in_def cs 256; (match cs with [] -> () | _ :: later -> wider later) in wider (once l)
let rec (gathered @ total) (g : {g : group | is_group g}) (l : pixel list) : {u : unit | tally_of g l === gather (places g) l} =
  gather_def (places g) l; match l with [] -> tally_none g | p :: later -> tally_more g p later; place_told g p; gathered g later

(* {1 One place more} *)

let (added_left @ total) (p : pixel) (t : tally) (u : tally) : {v : unit | plus (added p t) u === added p (plus t u) && plus t (added p u) === added p (plus t u)} =
  added_def p t; added_def p u; added_def p (plus t u); plus_def t u; plus_def (added p t) u; plus_def t (added p u)
let (plus_nothing @ total) (t : tally) : {u : unit | plus (nothing ()) t === t && plus t (nothing ()) === t} = nothing_def (); plus_def (nothing ()) t; plus_def t (nothing ())
let rec (gather_none @ total) (l : pixel list) : {u : unit | gather [] l === nothing ()} = gather_def [] l; match l with [] -> () | p :: later -> among_def (place_of p) []; gather_none later
let rec (one_place_more @ total) (c : int) (cs : {cs : int list | not (among c cs)}) (l : pixel list) : {u : unit | gather (c :: cs) l === plus (gather [ c ] l) (gather cs l)} =
  gather_def (c :: cs) l; gather_def [ c ] l; gather_def cs l;
  match l with
  | [] -> plus_nothing (nothing ())
  | p :: later -> let d = place_of p in among_def d (c :: cs); among_def d [ c ]; among_def d []; one_place_more c cs later; added_left p (gather [ c ] later) (gather cs later)
