(* Section 2: what the share of an edge is. Every place strictly between two cuts is in the outline or none is (share_shown), and any other way to
   cut the edge with this property gives the same sum (share_only). *)
open Bigint
open Fraction_spec
open Region_spec
open Stream_spec
open Real_laws

(* {1 A place is in the outline by the signs of lines} *)

(* The number of a line at n / d, times d. *)
let[@def] sign_of (l : line) (s : fraction) : t = let d : t = s.d in l.base * d + l.slope * s.n
let[@def] number_at (l : line) (s : R.t) : R.t @ ghost = ghost_ (R.add (real l.base) (R.mul (real l.slope) s))
let (sign_is @ total) (l : line) (s : fraction) : {u : unit | (sign_of l s < 0Z) === R.lt (number_at l (value s)) (real 0Z) && (0Z < sign_of l s) === R.lt (real 0Z) (number_at l (value s))} @ ghost = ghost_ (
  let x = value s in let d : t = s.d in sign_of_def l s; number_at_def l x; value_is s; times_is l.base d; times_is l.slope s.n;
  let y = number_at l x in let _ : {u : unit | R.mul y (real d) === real (sign_of l s)} = (let _ : {u : unit | R.mul (R.mul (real l.slope) x) (real d) === R.mul (real l.slope) (R.mul x (real d))} = () in ()) in
  less_times y (real 0Z) (real d); less_times (real 0Z) y (real d))

let[@def transparent] by_signs (a : t) (b : t) (c : t) : bool = if a < 0Z then not (b < 0Z) && 0Z < c else b < 0Z && c < 0Z
let (sides_equal @ total) (x : t) (y : t) (k : t) (a : point) (b : point) : {u : unit | (x - a.x * k) * (b.y - a.y) - (y - a.y * k) * (b.x - a.x) = - ((x - b.x * k) * (a.y - b.y) - (y - b.y * k) * (a.x - b.x))} = ()
(* The place, with the numbers of one direction: when o is p - a, (p k + n u - a k) w is o w k + u w n. *)
let (one_way @ total) (o : t) (k : t) (n : t) (u : t) (w : t) : {x : unit | (o * k + n * u) * w = o * w * k + u * w * n} = ()
let (both_ways @ total) (a : t) (b : t) (c : t) (d : t) (k : t) (n : t) : {x : unit | (a - b) * k + (c - d) * n = (a * k + c * n) - (b * k + d * n)} = ()
let (all_ways @ total) (ox : t) (oy : t) (ux : t) (uy : t) (dx : t) (dy : t) (k : t) (n : t) : {u : unit | (ox * dy - oy * dx) * k + (ux * dy - uy * dx) * n = (ox * k + n * ux) * dy - (oy * k + n * uy) * dx} =
  one_way ox k n ux dy; one_way oy k n uy dx; both_ways (ox * dy) (oy * dx) (ux * dy) (uy * dx) k n
let (from_corner @ total) (p : point) (q : point) (a : point) (s : fraction) : {u : unit | let o = way a p in let w = way p q in let k : t = s.d in let z = at_share p q s in z.sx - a.x * k = o.x * k + s.n * w.x && z.sy - a.y * k = o.y * k + s.n * w.y} =
  way_def a p; at_share_def p q s; let k : t = s.d in let _ : {u : unit | (p.x - a.x) * k = p.x * k - a.x * k && (p.y - a.y) * k = p.y * k - a.y * k} = () in ()
let (turn_is @ total) (z : spot) (e : edge) : {u : unit | let v = way e.a e.b in let k : t = z.size in turn e.a e.b z = (z.sx - e.a.x * k) * v.y - (z.sy - e.a.y * k) * v.x} = turn_def e.a e.b z; way_def e.a e.b
let (turn_back @ total) (a : point) (b : point) (z : spot) : {u : unit | turn b a z = - (turn a b z)} = turn_def a b z; turn_def b a z; let k : t = z.size in sides_equal z.sx z.sy k a b
let (side_sign @ total) (p : point) (q : point) (e : edge) (s : fraction) : {u : unit | sign_of (side p q e) s = turn e.a e.b (at_share p q s)} =
  let z = at_share p q s in let o = way e.a p in let w = way p q in let v = way e.a e.b in
  side_def p q e; sign_of_def (side p q e) s; at_share_def p q s; turn_is z e; from_corner p q e.a s; all_ways o.x o.y w.x w.y v.x v.y s.d s.n
let (level_sign @ total) (p : point) (q : point) (c : point) (s : fraction) : {u : unit | (sign_of (level p q c) s < 0Z) === is_north c (at_share p q s)} =
  let k : t = s.d in level_def p q c; sign_of_def (level p q c) s; at_share_def p q s; is_north_def c (at_share p q s);
  let _ : {u : unit | (p.y - c.y) * k = p.y * k - c.y * k} = () in ()
let (counts_is @ total) (p : point) (q : point) (e : edge) (s : fraction) : {u : unit | counts e (at_share p q s) === by_signs (sign_of (level p q e.a) s) (sign_of (level p q e.b) s) (sign_of (side p q e) s)} =
  let z = at_share p q s in at_share_def p q s;
  counts_def e z; level_sign p q e.a s; level_sign p q e.b s; side_sign p q e s; is_east_def e.a e.b z; is_east_def e.b e.a z; turn_back e.a e.b z

(* {1 Between two cuts} *)

(* The line is not cut strictly between [u] and [v]. *)
let[@def] is_quiet (l : line) (u : fraction) (v : fraction) : bool = match cut_of l with Nowhere -> true | At c -> not (less u c && less c v)
let[@def transparent] is_inner (u : fraction) (s : fraction) (v : fraction) : bool = less u s && less s v
let (same_sign @ total) (l : line) (u : fraction) (v : {v : fraction | is_quiet l u v}) (s : {s : fraction | is_inner u s v}) (r : {s : fraction | is_inner u s v}) :
    {u : unit | (sign_of l s < 0Z) === (sign_of l r < 0Z) && (0Z < sign_of l s) === (0Z < sign_of l r)} @ ghost = ghost_ (
  is_quiet_def l u v; cut_of_def l; sign_is l s; sign_is l r; less_is u s; less_is s v; less_is u r; less_is r v; number_at_def l (value s); number_at_def l (value r);
  let b = real l.base in let k = real l.slope in let x = value s in let y = value r in
  match cut_of l with
  | Nowhere -> let _ : {u : unit | l.slope = 0Z} = () in let _ : {u : unit | R.mul k x === real 0Z && R.mul k y === real 0Z} = () in ()
  | At c ->
    let z = value c in value_is c; less_is u c; less_is c v;
    let _ : {u : unit | R.mul k z === R.neg b} = () in
    let _ : {u : unit | number_at l x === R.mul k (R.sub x z) && number_at l y === R.mul k (R.sub y z)} = () in
    (* The cut is not between the two places. *)
    let _ : {u : unit | (R.lt x z && R.lt y z) || (R.lt z x && R.lt z y)} = () in
    let sign (w : R.t) : {u : unit | (not (0Z < l.slope) || ((R.lt (R.mul k w) (real 0Z)) === R.lt w (real 0Z) && (R.lt (real 0Z) (R.mul k w)) === R.lt (real 0Z) w))
        && (not (l.slope < 0Z) || ((R.lt (R.mul k w) (real 0Z)) === R.lt (real 0Z) w && (R.lt (real 0Z) (R.mul k w)) === R.lt w (real 0Z)))} = () in
    sign (R.sub x z); sign (R.sub y z))

(* {1 All lines quiet: the outline does not change} *)

let[@def] rec all_quiet (l : line list) (u : fraction) (v : fraction) : bool = match l with [] -> true | k :: rest -> is_quiet k u v && all_quiet rest u v
let rec (lines_onto @ total) (p : point) (q : point) (l : edge list) (onto : line list) (u : fraction) (v : fraction) : {x : unit | all_quiet (lines_of p q l onto) u v === (all_quiet (lines_of p q l []) u v && all_quiet onto u v)} =
  lines_of_def p q l onto; lines_of_def p q l []; all_quiet_def [] u v;
  match l with
  | [] -> ()
  | e :: rest ->
    let a = level p q e.a in let b = level p q e.b in let c = side p q e in lines_onto p q rest onto u v;
    let three (m : line list) : {x : unit | all_quiet (a :: b :: c :: m) u v === (is_quiet a u v && is_quiet b u v && is_quiet c u v && all_quiet m u v)} = all_quiet_def (a :: b :: c :: m) u v; all_quiet_def (b :: c :: m) u v; all_quiet_def (c :: m) u v in
    three (lines_of p q rest onto); three (lines_of p q rest [])
let rec (edges_same @ total) (p : point) (q : point) (l : edge list) (u : fraction) (v : {v : fraction | all_quiet (lines_of p q l []) u v}) (s : {s : fraction | is_inner u s v}) (r : {s : fraction | is_inner u s v}) :
    {x : unit | odd_edges l (at_share p q s) === odd_edges l (at_share p q r)} @ ghost = ghost_ (
  lines_of_def p q l []; odd_edges_def l (at_share p q s); odd_edges_def l (at_share p q r);
  match l with
  | [] -> ()
  | e :: rest ->
    let a = level p q e.a in let b = level p q e.b in let c = side p q e in let m = lines_of p q rest [] in
    all_quiet_def (a :: b :: c :: m) u v; all_quiet_def (b :: c :: m) u v; all_quiet_def (c :: m) u v;
    same_sign a u v s r; same_sign b u v s r; same_sign c u v s r; counts_is p q e s; counts_is p q e r; edges_same p q rest u v s r)
let rec (parts_same @ total) (p : point) (q : point) (l : edge list list) (u : fraction) (v : {v : fraction | all_quiet (all_lines p q l) u v}) (s : {s : fraction | is_inner u s v}) (r : {s : fraction | is_inner u s v}) :
    {x : unit | in_some l (at_share p q s) === in_some l (at_share p q r)} @ ghost = ghost_ (
  all_lines_def p q l; in_some_def l (at_share p q s); in_some_def l (at_share p q r);
  match l with [] -> () | es :: rest -> lines_onto p q es (all_lines p q rest) u v; edges_same p q es u v s r; parts_same p q rest u v s r)

(* {1 Pieces}  A way to cut the edge: each piece goes from the end of the one before it, the first from 0, up to [upto], and is in the outline or
   not. *)

type piece = { upto : fraction; is_in : bool }
(* The length of the pieces that are in, when the first one begins at [from]. *)
let[@def] rec total (l : piece list) (from : R.t) : R.t @ ghost = ghost_ (match l with [] -> real 0Z | k :: rest -> R.add (if k.is_in then R.sub (value k.upto) from else real 0Z) (total rest (value k.upto)))
(* They follow each other and end at [stop]. *)
let[@def] rec follow (l : piece list) (from : R.t) (stop : R.t) : bool @ ghost = ghost_ (match l with [] -> from === stop | k :: rest -> R.lt from (value k.upto) && follow rest (value k.upto) stop)
(* What the piece says in which a place lies. At a cut nothing is said. *)
type said = Nothing | Says of bool
let[@def] rec said_at (l : piece list) (s : fraction) : said = match l with [] -> Nothing | k :: rest -> if less s k.upto then Says k.is_in else if less k.upto s then said_at rest s else Nothing
let[@def transparent] agrees (w : said) (b : bool) : bool = match w with Nothing -> true | Says c -> not (differ c b)

let rec (follow_up @ total) (a : piece list) (u : R.t) (c : {c : R.t | follow a u c}) : {x : unit | R.le u c} @ ghost = ghost_ (follow_def a u c; match a with [] -> () | k :: rest -> follow_up rest (value k.upto) c)
let[@def] rec join (a : piece list) (b : piece list) : piece list = match a with [] -> b | k :: rest -> k :: join rest b
let rec (join_follow @ total) (a : piece list) (b : piece list) (u : R.t) (c : {c : R.t | follow a u c}) (v : {v : R.t | follow b c v}) : {x : unit | follow (join a b) u v && total (join a b) u === R.add (total a u) (total b c) && R.le u c} @ ghost = ghost_ (
  follow_def a u c; join_def a b; total_def a u; follow_def (join a b) u v; total_def (join a b) u; match a with [] -> () | k :: rest -> join_follow rest b (value k.upto) c v)
let rec (join_said @ total) (a : piece list) (b : piece list) (u : fraction) (c : {c : fraction | follow a (value u) (value c)}) (s : fraction) :
    {x : unit | said_at (join a b) s === (if less s c && less u s then said_at a s else if less c s then said_at b s else said_at (join a b) s)} @ ghost = ghost_ (
  follow_def a (value u) (value c); join_def a b; said_at_def a s; said_at_def (join a b) s; less_is s c; less_is c s; less_is u s;
  match a with
  | [] -> ()
  | k :: rest -> less_is s k.upto; less_is k.upto s; join_said rest b k.upto c s; follow_up rest (value k.upto) (value c))

let rec (cut_there @ total) (a : piece list) (b : piece list) (u : fraction) (c : {c : fraction | follow a (value u) (value c) && less u c}) (s : {s : fraction | value s === value c}) : {x : unit | said_at (join a b) s === Nothing} @ ghost = ghost_ (
  follow_def a (value u) (value c); join_def a b; said_at_def (join a b) s; less_is u c;
  match a with
  | [] -> ()
  | k :: rest -> less_is s k.upto; less_is k.upto s; less_is k.upto c; follow_up rest (value k.upto) (value c); if less k.upto c then cut_there rest b k.upto c s else ())

(* The pieces that [inside] adds up. *)
let[@def] rec pieces (r : edge list list) (p : point) (q : point) (from : fraction) (upto : fraction) (ls : line list) : piece list =
  match ls with
  | [] -> [ { upto; is_in = in_some r (at_share p q (middle from upto)) } ]
  | l :: rest -> match cut_of l with At c when less from c && less c upto -> join (pieces r p q from c rest) (pieces r p q c upto rest) | _ -> pieces r p q from upto rest
let rec (pieces_follow @ total) (r : edge list list) (p : point) (q : point) (from : fraction) (upto : {u : fraction | less from u}) (ls : line list) :
    {x : unit | let l = pieces r p q from upto ls in follow l (value from) (value upto) && total l (value from) === value (inside r p q from upto ls)} @ ghost = ghost_ (
  pieces_def r p q from upto ls; inside_def r p q from upto ls; less_is from upto;
  match ls with
  | [] ->
    let k = { upto; is_in = in_some r (at_share p q (middle from upto)) } in follow_def [ k ] (value from) (value upto); follow_def [] (value upto) (value upto); total_def [ k ] (value from); total_def [] (value upto); minus_is upto from; whole_is 0Z
  | l :: rest ->
    match cut_of l with
    | At c when less from c && less c upto ->
      pieces_follow r p q from c rest; pieces_follow r p q c upto rest; join_follow (pieces r p q from c rest) (pieces r p q c upto rest) (value from) (value c) (value upto); plus_is (inside r p q from c rest) (inside r p q c upto rest)
    | _ -> pieces_follow r p q from upto rest)

(* The lines in front of [ls] in [all] are quiet. *)
let[@def] rec quiet_to (all : line list) (ls : line list) (u : fraction) (v : fraction) : bool @ ghost = ghost_ (all === ls || (match all with [] -> false | k :: rest -> is_quiet k u v && quiet_to rest ls u v))
let (quiet_less @ total) (l : line) (u : fraction) (v : {v : fraction | is_quiet l u v}) (a : {a : fraction | R.le (value u) (value a)}) (b : {b : fraction | R.le (value b) (value v)}) : {x : unit | is_quiet l a b} @ ghost = ghost_ (
  is_quiet_def l u v; is_quiet_def l a b; match cut_of l with Nowhere -> () | At c -> less_is u c; less_is c v; less_is a c; less_is c b)
let rec (quiet_more @ total) (all : line list) (l : line) (rest : line list) (u : fraction) (v : {v : fraction | quiet_to all (l :: rest) u v}) (a : {a : fraction | R.le (value u) (value a)}) (b : {b : fraction | R.le (value b) (value v) && is_quiet l a b}) :
    {x : unit | quiet_to all rest a b} @ ghost = ghost_ (
  quiet_to_def all (l :: rest) u v; quiet_to_def all rest a b; quiet_to_def rest rest a b;
  match all with [] -> () | k :: more -> if all === l :: rest then () else begin quiet_less k u v a b; quiet_more more l rest u v a b end)
let rec (quiet_all @ total) (all : line list) (u : fraction) (v : {v : fraction | quiet_to all [] u v}) : {x : unit | all_quiet all u v} @ ghost = ghost_ (
  quiet_to_def all [] u v; all_quiet_def all u v; match all with [] -> () | _ :: rest -> quiet_all rest u v)

(* Each piece says what is so at each place strictly in it. *)
let rec (pieces_right @ total) (r : edge list list) (p : point) (q : point) (from : fraction) (upto : {u : fraction | less from u}) (ls : {l : line list | quiet_to (all_lines p q r) l from upto}) (s : {s : fraction | is_inner from s upto}) :
    {x : unit | agrees (said_at (pieces r p q from upto ls) s) (in_some r (at_share p q s))} @ ghost = ghost_ (
  let all = all_lines p q r in
  pieces_def r p q from upto ls; less_is from upto; less_is from s; less_is s upto;
  match ls with
  | [] ->
    let m = middle from upto in let k = { upto; is_in = in_some r (at_share p q m) } in said_at_def [ k ] s; middle_is from upto; less_is from m; less_is m upto; quiet_all all from upto; parts_same p q r from upto s m
  | l :: rest ->
    is_quiet_def l from upto;
    match cut_of l with
    | At c when less from c && less c upto ->
      less_is from c; less_is c upto; less_is s c; less_is c s; is_quiet_def l from c; is_quiet_def l c upto; less_is c c;
      quiet_more all l rest from upto from c; quiet_more all l rest from upto c upto; pieces_follow r p q from c rest;
      let a = pieces r p q from c rest in let b = pieces r p q c upto rest in
      join_said a b from c s;
      if less s c then pieces_right r p q from c rest s else if less c s then pieces_right r p q c upto rest s else cut_there a b from c s
    | _ -> quiet_more all l rest from upto from upto; pieces_right r p q from upto rest s)

(* {1 One sum}  Two ways to cut that never say different things of a place have the same length in the outline. *)

let[@def transparent] no_clash (a : said) (b : said) : bool = match a, b with Says c, Says d -> not (differ c d) | _ -> true
let[@def] rec count_ (l : piece list) : t = match l with [] -> 0Z | _ :: rest -> 1Z + count_ rest
let rec (count_sign @ total) (l : piece list) : {x : unit | 0Z <= count_ l} = count__def l; match l with [] -> () | _ :: rest -> count_sign rest
let rec (one_total @ total) (a : piece list) (b : piece list) (u : fraction) (v : {v : fraction | follow a (value u) (value v) && follow b (value u) (value v)})
    (same : ((s : {s : fraction | is_inner u s v}) -> {x : unit | no_clash (said_at a s) (said_at b s)} @ ghost) @ total) : {x : unit | total a (value u) === total b (value u)} @ ghost = ghost_ (
  follow_def a (value u) (value v); follow_def b (value u) (value v); total_def a (value u); total_def b (value u); count__def a; count__def b;
  match a, b with
  | [], [] -> ()
  | [], j :: b' -> follow_up b' (value j.upto) (value v)
  | k :: a', [] -> follow_up a' (value k.upto) (value v)
  | k :: a', j :: b' ->
    follow_up a' (value k.upto) (value v); follow_up b' (value j.upto) (value v); count_sign a'; count_sign b';
    less_is k.upto j.upto; less_is j.upto k.upto;
    let m = if less j.upto k.upto then j.upto else k.upto in
    let s = middle u m in middle_is u m; less_is u s; less_is s v; less_is s k.upto; less_is s j.upto; said_at_def a s; said_at_def b s; same s;
    if less k.upto j.upto then begin
      follow_def b (value k.upto) (value v); total_def b (value k.upto);
      one_total a' b k.upto v (fun s -> less_is k.upto s; less_is s k.upto; less_is u s; said_at_def a s; same s) end
    else if less j.upto k.upto then begin
      follow_def a (value j.upto) (value v); total_def a (value j.upto);
      one_total a b' j.upto v (fun s -> less_is j.upto s; less_is s j.upto; less_is u s; said_at_def b s; same s) end
    else one_total a' b' k.upto v (fun s -> less_is k.upto s; less_is s k.upto; less_is j.upto s; less_is s j.upto; less_is u s; said_at_def a s; said_at_def b s; same s))
[@@decreases count_ a + count_ b]

(* {1 The share} *)

let[@def] zero (u : unit) : fraction = whole 0Z
let[@def] one (u : unit) : fraction = whole 1Z
(* How [share] cuts the edge. *)
let[@def] cutting (r : edge list list) (p : point) (q : point) : piece list = pieces r p q (zero ()) (one ()) (all_lines p q r)
let[@def] is_cutting (l : piece list) : bool @ ghost = ghost_ (follow l (real 0Z) (real 1Z))
let (ends_are @ total) (u : unit) : {x : unit | value (zero ()) === real 0Z && value (one ()) === real 1Z && less (zero ()) (one ())} @ ghost = ghost_ (zero_def (); one_def (); whole_is 0Z; whole_is 1Z; less_is (zero ()) (one ()))
let (share_pieces @ total) (r : edge list list) (p : point) (q : point) : {x : unit | is_cutting (cutting r p q) && total (cutting r p q) (real 0Z) === value (share r p q)} @ ghost = ghost_ (
  ends_are (); cutting_def r p q; share_def r p q; is_cutting_def (cutting r p q); zero_def (); one_def (); pieces_follow r p q (zero ()) (one ()) (all_lines p q r))
let (share_right @ total) (r : edge list list) (p : point) (q : point) (s : {s : fraction | is_inner (zero ()) s (one ())}) : {x : unit | agrees (said_at (cutting r p q) s) (in_some r (at_share p q s))} @ ghost = ghost_ (
  let l = all_lines p q r in ends_are (); cutting_def r p q; quiet_to_def l l (zero ()) (one ()); pieces_right r p q (zero ()) (one ()) l s)

(* The share is what is in the outline: here is a way to cut the edge from 0 to 1 whose pieces say of each place [s] strictly between two cuts what is
   so by section 1, and the pieces that are in have this length together. *)
let (share_shown @ total) (r : region) (p : point) (q : point) :
    {l : piece list | is_cutting l && total l (real 0Z) === value (share (edges_of r) p q)} = ghost_ (share_pieces (edges_of r) p q); cutting (edges_of r) p q
let (share_says @ total) (r : region) (p : point) (q : point) (s : {s : fraction | is_inner (zero ()) s (one ())}) : {x : unit | agrees (said_at (cutting (edges_of r) p q) s) (in_region r (at_share p q s))} @ ghost = ghost_ (
  share_right (edges_of r) p q s; Region_laws.region_is r (at_share p q s))
(* And no other number is: any way to cut that says what is so gives this length. *)
let (cut_alike @ total) (r : edge list list) (p : point) (q : point) (l : {l : piece list | is_cutting l})
    (right : ((s : {s : fraction | is_inner (zero ()) s (one ())}) -> {x : unit | agrees (said_at l s) (in_some r (at_share p q s))} @ ghost) @ total) : {x : unit | total l (real 0Z) === value (share r p q)} @ ghost = ghost_ (
  share_pieces r p q; ends_are (); is_cutting_def l; is_cutting_def (cutting r p q);
  one_total l (cutting r p q) (zero ()) (one ()) (fun s -> right s; share_right r p q s))
let (share_only @ total) (r : region) (p : point) (q : point) (l : {l : piece list | is_cutting l})
    (right : ((s : {s : fraction | is_inner (zero ()) s (one ())}) -> {x : unit | agrees (said_at l s) (in_region r (at_share p q s))} @ ghost) @ total) : {x : unit | total l (real 0Z) === value (share (edges_of r) p q)} @ ghost = ghost_ (
  cut_alike (edges_of r) p q l (fun s -> right s; Region_laws.region_is r (at_share p q s)))
