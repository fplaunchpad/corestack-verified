(* The code for the nearest facilities. Each point goes with its three numbers in units of 10^-9, of which 1 is some 6 mm on the ground. By these most
   facilities are seen to be too far, without a number that has no bound. *)
open Bigint
open Form_spec
open Shape_spec
open Nearest_spec
open Sphere_code
module I = Stdlib

let (step_of @ total) (m : t) : {s : t | s = Sphere_spec.step m} = ghost_ (Sphere_spec.step_def m); let v = Sphere_spec.turn m in 2Z * (Sphere_spec.one () - cosine_from v (square_of v))
(* From here on the distance is more than [m] and a half metres. *)
let (limit_of @ total) (m : t) : {s : t | s = Sphere_spec.step m * Sphere_spec.one () + Sphere_spec.doubt ()} = step_of m * Sphere_spec.one () + Sphere_spec.doubt ()
let (beyond_of @ total) (g : t) (m : t) : {r : bool | I.( = ) r (Sphere_spec.beyond g m)} = ghost_ (Sphere_spec.beyond_def g m); limit_of m <= g
let (is_metres_of @ total) (g : t) (m : t) : {r : bool | I.( = ) r (is_metres g m)} =
  ghost_ (is_metres_def g m); 0Z <= m && m <= Sphere_spec.last_metre () && (m = 0Z || beyond_of g (m - 1Z)) && (m = Sphere_spec.last_metre () || not (beyond_of g m))
let rec (search_of @ total) (g : t) (low : t) (high : t) : {m : t | m = search g low high} =
  ghost_ (search_def g low high); if high <= low then low else let m = (low + high) / 2Z in if beyond_of g m then search_of g (m + 1Z) high else search_of g low m
[@@decreases if low < high then high - low else 0Z]
let (metres_of @ total) (g : t) : {m : t | m = metres g} = ghost_ (metres_def g); let m = Guess_spec.metres g in if is_metres_of g m then m else search_of g 0Z (Sphere_spec.last_metre ())

(* {1 Points with small numbers} *)

let[@def] cell_size (u : unit) : t = 1_000_000_000_000_000_000_000_000_000Z
(* [k] is the place of [v] in units of 10^-9. *)
let[@def] stands (k : int) (v : t) : bool = I.( <= ) (-10_000_000_000) k && I.( <= ) k 10_000_000_000 && of_int k * cell_size () <= v && v < of_int k * cell_size () + cell_size ()
type near = { on : spot; x : int; y : int; z : int; good : bool }
let[@def] is_near (n : near) : bool = not n.good || (stands n.x n.on.a && stands n.y n.on.b && stands n.z n.on.c)
let (small_of @ total) (v : t) : int = match to_int_opt (v / cell_size ()) with Some n -> n | None -> 0
let (stands_of @ total) (k : int) (v : t) : {r : bool | I.( = ) r (stands k v)} =
  ghost_ (stands_def k v); I.( <= ) (-10_000_000_000) k && I.( <= ) k 10_000_000_000 && (let low = of_int k * cell_size () in low <= v && v < low + cell_size ())
let (near_of @ total) (p : corner) : {n : near | is_near n && n.on === spot p} =
  ghost_ (spot_def p); let s = spot_of (big p.x) (big p.y) in let on = { a = s.across_; b = s.along_; c = s.up_ } in
  let x = small_of on.a in let y = small_of on.b in let z = small_of on.c in let good = stands_of x on.a && stands_of y on.b && stands_of z on.c in
  let n = { on; x; y; z; good } in ghost_ (is_near_def n); n

(* A point that is more than [r] units away in one direction has a gap of at least [limit]. *)
let[@def] reaches (r : int) (limit : t) : bool = I.( <= ) 0 r && (I.( <= ) 30_000_000_000 r || limit <= (of_int r * cell_size ()) * (of_int r * cell_size ()))
let (reach_of @ total) (limit : t) : {r : int | reaches r limit} =
  let r = I.( + ) (Guess_spec.line limit) 2 in let e = of_int r * cell_size () in
  if I.( <= ) 0 r && limit <= e * e then begin ghost_ (reaches_def r limit); r end else begin ghost_ (reaches_def 30_000_000_000 limit); 30_000_000_000 end
let (squares @ total) (d : t) (s : {s : t | 0Z <= s && (s <= d || d <= 0Z - s)}) : {u : unit | s * s <= d * d && 0Z <= d * d} = ()
let (one_way @ total) (k : int) (v : {v : t | stands k v}) (j : int) (w : {w : t | stands j w}) (r : {r : int | I.( <= ) 0 r && I.( < ) r 30_000_000_000 && (I.( < ) r (I.( - ) k j) || I.( < ) r (I.( - ) j k))}) :
    {u : unit | let s = of_int r * cell_size () in s * s <= (v - w) * (v - w)} =
  stands_def k v; stands_def j w; cell_size_def (); squares (v - w) (of_int r * cell_size ())
let[@inline] (is_far @ total) (p : {n : near | is_near n}) (q : {n : near | is_near n}) (r : int) (limit : {l : t | reaches r l} @ ghost) : {f : bool | not f || limit <= gap p.on q.on} =
  let dx = I.( - ) p.x q.x in let dy = I.( - ) p.y q.y in let dz = I.( - ) p.z q.z in
  let f = p.good && q.good && (I.( < ) r dx || I.( < ) r (I.( - ) 0 dx) || I.( < ) r dy || I.( < ) r (I.( - ) 0 dy) || I.( < ) r dz || I.( < ) r (I.( - ) 0 dz)) in
  ghost_ (
    is_near_def p; is_near_def q; reaches_def r limit; gap_def p.on q.on; Sphere_spec.gap_def p.on.a p.on.b p.on.c q.on.a q.on.b q.on.c;
    squares (p.on.a - q.on.a) 0Z; squares (p.on.b - q.on.b) 0Z; squares (p.on.c - q.on.c) 0Z;
    if f then begin
      stands_def p.x p.on.a; stands_def p.y p.on.b; stands_def p.z p.on.c; stands_def q.x q.on.a; stands_def q.y q.on.b; stands_def q.z q.on.c;
      if I.( < ) r dx || I.( < ) r (I.( - ) 0 dx) then one_way p.x p.on.a q.x q.on.a r else if I.( < ) r dy || I.( < ) r (I.( - ) 0 dy) then one_way p.y p.on.b q.y q.on.b r else one_way p.z p.on.c q.z q.on.c r end
    else ());
  f
let (gap_of @ total) (p : spot) (q : spot) : {g : t | g = gap p q} =
  ghost_ (gap_def p q; Sphere_spec.gap_def p.a p.b p.c q.a q.b q.c); let a = p.a - q.a in let b = p.b - q.b in let c = p.c - q.c in a * a + b * b + c * c

(* {1 The facilities of a class} *)

type held = { line_ : int; at : near }
let[@def] rec all_held (h : held list) (l : facility list) : bool @ ghost = ghost_ (
  match h with [] -> (match l with [] -> true | _ -> false) | k :: h -> (match l with [] -> false | f :: l -> f.line === k.line_ && f.on === k.at.on && is_near k.at && all_held h l))
(* All facilities with a position, each with its class. *)
type classed = { class_ : int; one_ : held }
let[@def] rec all_classed (h : classed list) (i : int) (l : line list) : bool @ ghost = ghost_ (
  match l with
  | [] -> (match h with [] -> true | _ -> false)
  | k :: later ->
    (match k.place, k.number with
     | At p, Some n -> (match h with [] -> false | c :: rest -> I.( = ) c.class_ n && I.( = ) c.one_.line_ i && c.one_.at.on === spot p && is_near c.one_.at && all_classed rest (I.( + ) i 1) later)
     | _ -> all_classed h (I.( + ) i 1) later))
let rec (classed_of @ total) (i : int) (l : line list) : {h : classed list | all_classed h i l} =
  match l with
  | [] -> ghost_ (all_classed_def [] i l); []
  | k :: later ->
    let rest = classed_of (I.( + ) i 1) later in
    (match k.place with
     | At p -> (match k.number with Some n -> let h = { class_ = n; one_ = { line_ = i; at = near_of p } } :: rest in ghost_ (all_classed_def h i l); h | None -> ghost_ (all_classed_def rest i l); rest)
     | _ -> ghost_ (all_classed_def rest i l); rest)
let[@def] rec picked (k : int) (h : classed list) : held list = match h with [] -> [] | c :: later -> if I.( = ) c.class_ k then c.one_ :: picked k later else picked k later
let rec (pick_told @ total) (k : int) (h : classed list) (i : int) (l : {l : line list | all_classed h i l}) : {u : unit | all_held (picked k h) (of_class k i l)} =
  all_classed_def h i l; of_class_def k i l; picked_def k h; all_held_def (picked k h) (of_class k i l);
  match l with
  | [] -> ()
  | g :: later ->
    (match g.place with
     | At p -> (match g.number with Some n -> (match h with [] -> () | c :: rest -> pick_told k rest (I.( + ) i 1) later) | None -> pick_told k h (I.( + ) i 1) later)
     | _ -> pick_told k h (I.( + ) i 1) later)
let[@def] rec every_held (h : held list list) (l : facility list list) : bool @ ghost = ghost_ (
  match h with [] -> (match l with [] -> true | _ -> false) | k :: h -> (match l with [] -> false | f :: l -> all_held k f && every_held h l))
let rec (classes_of @ total) (k : int) (last : int) (h : classed list) (l : {l : line list | all_classed h 1 l} @ ghost) : {r : held list list | every_held r (classes k last l)} =
  ghost_ (classes_def k last l);
  if I.( <= ) 1 k && I.( <= ) k last then begin
    let one = picked k h in ghost_ (pick_told k h 1 l); let r = one :: classes_of (I.( + ) k 1) last h (ghost_ l) in ghost_ (every_held_def r (classes k last l)); r end
  else begin ghost_ (every_held_def [] []); [] end
[@@decreases let k : int = k in let last : int = last in if I.( <= ) 1 k && I.( <= ) k last then I.( + ) (I.( - ) last k) 1 else 0]

(* {1 The nearest} *)

let[@def] lower (a : t) (b : t option) : t = match b with None -> a | Some g -> if g < a then g else a
let rec (least_of @ total) (p : {n : near | is_near n}) (best : t) (r : {r : int | reaches r best}) (h : held list) (l : {l : facility list | all_held h l} @ ghost) : {g : t | g = lower best (least p.on l)} =
  ghost_ (all_held_def h l; least_def p.on l; lower_def best (least p.on l));
  match h with
  | [] -> best
  | k :: later ->
    let more = ghost_ (match l with [] -> [] | _ :: more -> more) in
    ghost_ (lower_def best (least p.on more));
    if is_far p k.at r (ghost_ best) then least_of p best r later (ghost_ (match l with [] -> [] | _ :: more -> more))
    else begin
      let g = gap_of p.on k.at.on in ghost_ (lower_def g (least p.on more));
      if g < best then least_of p g (reach_of g) later (ghost_ (match l with [] -> [] | _ :: more -> more)) else least_of p best r later (ghost_ (match l with [] -> [] | _ :: more -> more)) end

(* The facilities that can be at [m] metres, and whether each surely is. [s] is where the distance is more than [m] and a half metres. *)
type those = { lines : facility list; sure : bool }
let rec (those_of @ total) (p : {n : near | is_near n}) (m : t) (last : {b : bool | I.( = ) b (m = Sphere_spec.last_metre ())}) (s : {s : t | s = Sphere_spec.step m * Sphere_spec.one () + Sphere_spec.doubt ()}) (r : {r : int | reaches r s})
    (h : held list) (l : {l : facility list | all_held h l} @ ghost) : {a : those | a.lines === at_metres p.on m l && I.( = ) a.sure (all_sure p.on m a.lines)} =
  ghost_ (all_held_def h l; at_metres_def p.on m l; all_sure_def p.on m []);
  match h with
  | [] -> { lines = []; sure = true }
  | k :: later ->
    ghost_ (match l with [] -> () | f :: _ -> can_be_def (gap p.on f.on) m; Sphere_spec.beyond_def (gap p.on f.on) m);
    if not last && is_far p k.at r (ghost_ s) then those_of p m last s r later (ghost_ (match l with [] -> [] | _ :: more -> more))
    else begin
      let g = gap_of p.on k.at.on in let a = those_of p m last s r later (ghost_ (match l with [] -> [] | _ :: more -> more)) in
      if last || g < s then begin
        let f = { line = k.line_; on = k.at.on } in let lines = f :: a.lines in
        ghost_ (all_sure_def p.on m lines; is_sure_def g m; Sphere_spec.short_def g m);
        { lines; sure = a.sure && (last || g + 2Z * Sphere_spec.doubt () <= s) } end
      else a end
let (nearest_of_ @ total) (p : {n : near | is_near n}) (h : held list) (l : {l : facility list | all_held h l} @ ghost) : {c : cell list | c === nearest_of p.on l} =
  ghost_ (nearest_of_def p.on l; all_held_def h l; least_def p.on l);
  match h with
  | [] -> cells 2Z 0Z M 0Z
  | k :: later ->
    let first = gap_of p.on k.at.on in
    let g = least_of p first (reach_of first) later (ghost_ (match l with [] -> [] | _ :: more -> more)) in
    ghost_ (match l with [] -> () | _ :: more -> lower_def first (least p.on more));
    let m = metres_of g in let s = limit_of m in
    let a = those_of p m (m = Sphere_spec.last_metre ()) s (reach_of s) h (ghost_ l) in
    if a.sure then (match a.lines with [] -> cells 2Z 0Z M 0Z | f :: more -> cells 1Z (big f.line) (N m) (match more with [] -> 0Z | _ -> 1Z)) else cells 4Z 0Z M 0Z

let rec (for_spot_of @ total) (p : {n : near | is_near n}) (h : held list list) (l : {l : facility list list | every_held h l} @ ghost) (rest : cell list list) : {c : cell list list | c === for_spot p.on l rest} =
  ghost_ (every_held_def h l; for_spot_def p.on l rest);
  match h with [] -> rest | k :: later ->
    let c = nearest_of_ p k (ghost_ (match l with [] -> [] | f :: _ -> f)) in c :: for_spot_of p later (ghost_ (match l with [] -> [] | _ :: more -> more)) rest
let rec (for_none_of @ total) (h : held list list) (l : {l : facility list list | every_held h l} @ ghost) (rest : cell list list) : {c : cell list list | c === for_none l rest} =
  ghost_ (every_held_def h l; for_none_def l rest); match h with [] -> rest | _ :: later -> cells 3Z 0Z M 0Z :: for_none_of later (ghost_ (match l with [] -> [] | _ :: more -> more)) rest
let rec (places_of @ total) (m : line list) (h : held list list) (l : {l : facility list list | every_held h l} @ ghost) : {c : cell list list | c === places m l} =
  ghost_ (places_def m l);
  match m with [] -> [] | k :: later -> let rest = places_of later h (ghost_ l) in (match k.place with At p -> for_spot_of (near_of p) h (ghost_ l) rest | _ -> for_none_of h (ghost_ l) rest)
let (answer_of @ total) (q : question) : {r : cell list list | r === answer q} =
  ghost_ (answer_def q); let h = classed_of 1 q.two in places_of q.one (classes_of 1 q.a h (ghost_ q.two)) (ghost_ (classes 1 q.a q.two))
