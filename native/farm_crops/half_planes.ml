(* A point of the plane that is on the right side of some lines, exactly: one is found, or there is none. Numbers are whole and without a bound, and the
   point is a fraction. The second coordinate is taken out first: each line that bounds it from below is joined with each that bounds it from above, and
   what is left are bounds for the first coordinate. *)
open Bigint
open Point_laws

(* The point (a / n, b / n), for n above 0. *)
type spot = { a : t; b : t; n : t }
(* The points with p a + q b + r n above 0, or, when it is not [strict], also those with 0. *)
type line = { p : t; q : t; r : t; strict : bool }
let[@def transparent] above (strict : bool) (v : t) : bool = if strict then 0Z < v else 0Z <= v
let[@def] holds (l : line) (w : spot) : bool = above l.strict (l.p * w.a + l.q * w.b + l.r * w.n)
let[@def] rec all_hold (l : line list) (w : spot) : bool = match l with [] -> true | h :: rest -> holds h w && all_hold rest w

(* {1 One coordinate} *)

(* A point x / m of the line of numbers, and a bound for it: u x + v m is above 0, or at least 0. *)
type mark = { x : t; m : t }
type bar = { u : t; v : t; firm : bool }
let[@def] lets (c : bar) (z : mark) : bool = above c.firm (c.u * z.x + c.v * z.m)
type range = { low : bar option; high : bar option; none : bool }
let[@def] in_range (g : range) (z : mark) : bool =
  not g.none && (match g.low with None -> true | Some c -> lets c z) && (match g.high with None -> true | Some c -> lets c z)
(* The one of two bounds from the same side that leaves less. The limit of c is -v / u. *)
let[@def transparent] is_tighter (c : bar) (d : bar) : bool = let k = c.v * d.u in let l = d.v * c.u in if k = l then c.firm else if 0Z < c.u then k < l else l < k
let[@def] tighter (c : bar) (d : bar) : bar = if is_tighter c d then c else d
let[@def] narrowed (g : range) (c : bar) : range =
  if 0Z < c.u then { g with low = (match g.low with None -> Some c | Some d -> Some (tighter c d)) }
  else if c.u < 0Z then { g with high = (match g.high with None -> Some c | Some d -> Some (tighter c d)) }
  else if above c.firm c.v then g else { g with none = true }
let[@def] sided (g : range) : bool = (match g.low with None -> true | Some c -> 0Z < c.u) && (match g.high with None -> true | Some c -> c.u < 0Z)

let (tighter_is @ total) (c : bar) (d : bar) (z : {z : mark | 0Z < z.m && 0Z < c.u * d.u}) : {o : unit | lets (tighter c d) z === (lets c z && lets d z)} =
  tighter_def c d; lets_def c z; lets_def d z;
  let k = c.v * d.u in let l = d.v * c.u in let y = c.u * z.x + c.v * z.m in let w = d.u * z.x + d.v * z.m in
  let _ : {o : unit | d.u * y - c.u * w = (k - l) * z.m} = () in
  product (k - l) z.m; product c.u d.u; product d.u y; product c.u w

let (narrowed_is @ total) (g : {g : range | sided g}) (c : bar) (z : {z : mark | 0Z < z.m}) : {o : unit | in_range (narrowed g c) z === (in_range g z && lets c z)} =
  sided_def g; narrowed_def g c; in_range_def g z; in_range_def (narrowed g c) z; lets_def c z; product c.v z.m;
  if 0Z < c.u then (match g.low with None -> () | Some d -> product c.u d.u; tighter_is c d z)
  else if c.u < 0Z then (match g.high with None -> () | Some d -> product c.u d.u; tighter_is c d z) else ()
let (narrowed_sided @ total) (g : {g : range | sided g}) (c : bar) : {o : unit | sided (narrowed g c)} =
  sided_def g; narrowed_def g c; sided_def (narrowed g c); (match g.low with None -> () | Some d -> tighter_def c d); (match g.high with None -> () | Some d -> tighter_def c d)

(* A place in the range: a whole one when the one below the middle is there, and else the middle. *)
let[@def] middle (c : bar) (d : bar) : mark =
  let up = d.v * c.u + c.v * d.u in let under = 0Z - 2Z * (c.u * d.u) in
  let whole = { x = up / under; m = 1Z } in if lets c whole && lets d whole then whole else { x = up; m = under }
let[@def] pick (g : range) : mark option =
  if g.none then None
  else match g.low, g.high with
    | None, None -> Some { x = 0Z; m = 1Z }
    | Some c, None -> Some { x = 1Z - c.v; m = c.u }
    | None, Some d -> Some { x = d.v - 1Z; m = 0Z - d.u }
    | Some c, Some d -> if above (c.firm || d.firm) (d.v * c.u - c.v * d.u) then Some (middle c d) else None
let (middle_is @ total) (c : bar) (d : {d : bar | 0Z < c.u && d.u < 0Z && above (c.firm || d.firm) (d.v * c.u - c.v * d.u)}) : {o : unit | let z = middle c d in 0Z < z.m && lets c z && lets d z} =
  middle_def c d; let z = { x = d.v * c.u + c.v * d.u; m = 0Z - 2Z * (c.u * d.u) } in lets_def c z; lets_def d z;
  let gap = d.v * c.u - c.v * d.u in product c.u d.u; product c.u gap; product d.u gap;
  let _ : {o : unit | c.u * z.x + c.v * z.m = c.u * gap && d.u * z.x + d.v * z.m = 0Z - d.u * gap} = () in ()
let (picked @ total) (g : {g : range | sided g}) : {o : unit | match pick g with None -> true | Some z -> 0Z < z.m && in_range g z} =
  sided_def g; pick_def g;
  match pick g with
  | None -> ()
  | Some z ->
    in_range_def g z;
    (match g.low, g.high with
     | None, None -> ()
     | Some c, None -> lets_def c z; let _ : {o : unit | c.u * (1Z - c.v) + c.v * c.u = c.u} = () in ()
     | None, Some d -> lets_def d z; let _ : {o : unit | d.u * (d.v - 1Z) + d.v * (0Z - d.u) = 0Z - d.u} = () in ()
     | Some c, Some d -> middle_is c d)
(* No range leaves a place out: when none is found, no place is in it. *)
let (none_picked @ total) (g : {g : range | sided g && (match pick g with None -> true | Some _ -> false)}) (z : {z : mark | 0Z < z.m}) : {o : unit | not (in_range g z)} =
  sided_def g; pick_def g; in_range_def g z;
  match g.low, g.high with
  | Some c, Some d ->
    lets_def c z; lets_def d z; let y = c.u * z.x + c.v * z.m in let w = d.u * z.x + d.v * z.m in let gap = d.v * c.u - c.v * d.u in
    let _ : {o : unit | c.u * w - d.u * y = gap * z.m} = () in product c.u w; product d.u y; product gap z.m
  | _ -> ()

(* {1 Two coordinates} *)

(* The bound for the second coordinate when the first is x / m, and the bound for the first when the second is left out. *)
let[@def] across (l : line) (z : mark) : bar = { u = l.q * z.m; v = l.p * z.x + l.r * z.m; firm = l.strict }
let[@def] flat (l : line) : bar = { u = l.p; v = l.r; firm = l.strict }
(* [l] bounds the second coordinate from below, and [h] from above. *)
let[@def] both (l : line) (h : line) : bar =
  { u = l.q * h.p - h.q * l.p; v = l.q * h.r - h.q * l.r; firm = l.strict || h.strict }
let[@def] rec with_highs (g : range) (l : line) (all : line list) : range =
  match all with [] -> g | h :: rest -> with_highs (if h.q < 0Z then narrowed g (both l h) else g) l rest
let[@def] rec with_all (g : range) (l : line list) (all : line list) : range =
  match l with
  | [] -> g
  | h :: rest -> with_all (if 0Z < h.q then with_highs g h all else if h.q < 0Z then g else narrowed g (flat h)) rest all
let[@def] rec range_across (g : range) (l : line list) (z : mark) : range = match l with [] -> g | h :: rest -> range_across (narrowed g (across h z)) rest z
let[@def] all_places (u : unit) : range = { low = None; high = None; none = false }
let[@def] solve (l : line list) : spot option =
  match pick (with_all (all_places ()) l l) with
  | None -> None
  | Some z ->
    (match pick (range_across (all_places ()) l z) with
     | None -> None
     | Some y -> Some { a = z.x * y.m; b = y.x * z.m; n = z.m * y.m })

(* {1 The point that is found is on the right side of all lines} *)

let (across_is @ total) (h : line) (z : mark) (y : mark) : {o : unit | lets (across h z) y === holds h { a = z.x * y.m; b = y.x * z.m; n = z.m * y.m }} =
  across_def h z; lets_def (across h z) y; holds_def h { a = z.x * y.m; b = y.x * z.m; n = z.m * y.m };
  let _ : {o : unit | (h.q * z.m) * y.x + (h.p * z.x + h.r * z.m) * y.m = h.p * (z.x * y.m) + h.q * (y.x * z.m) + h.r * (z.m * y.m)} = () in ()
let rec (across_all @ total) (g : {g : range | sided g}) (l : line list) (z : mark) (y : {y : mark | 0Z < y.m}) :
    {o : unit | sided (range_across g l z) && in_range (range_across g l z) y === (in_range g y && all_hold l { a = z.x * y.m; b = y.x * z.m; n = z.m * y.m })} =
  range_across_def g l z; all_hold_def l { a = z.x * y.m; b = y.x * z.m; n = z.m * y.m };
  match l with [] -> () | h :: rest -> narrowed_sided g (across h z); narrowed_is g (across h z) y; across_is h z y; across_all (narrowed g (across h z)) rest z y
let rec (across_sided @ total) (g : {g : range | sided g}) (l : line list) (z : mark) : {o : unit | sided (range_across g l z)} =
  range_across_def g l z; match l with [] -> () | h :: rest -> narrowed_sided g (across h z); across_sided (narrowed g (across h z)) rest z
let rec (highs_sided @ total) (g : {g : range | sided g}) (l : line) (all : line list) : {o : unit | sided (with_highs g l all)} =
  with_highs_def g l all; match all with [] -> () | h :: rest -> if h.q < 0Z then begin narrowed_sided g (both l h); highs_sided (narrowed g (both l h)) l rest end else highs_sided g l rest
let rec (all_sided @ total) (g : {g : range | sided g}) (l : line list) (all : line list) : {o : unit | sided (with_all g l all)} =
  with_all_def g l all;
  match l with [] -> () | h :: rest ->
    if 0Z < h.q then begin highs_sided g h all; all_sided (with_highs g h all) rest all end
    else if h.q < 0Z then all_sided g rest all else begin narrowed_sided g (flat h); all_sided (narrowed g (flat h)) rest all end
let (start_is @ total) (z : mark) : {o : unit | sided (all_places ()) && in_range (all_places ()) z} = all_places_def (); sided_def (all_places ()); in_range_def (all_places ()) z

let (solved @ total) (l : line list) : {o : unit | match solve l with None -> true | Some w -> 0Z < w.n && all_hold l w} =
  solve_def l; let g = with_all (all_places ()) l l in start_is { x = 0Z; m = 1Z }; all_sided (all_places ()) l l; picked g;
  match pick g with None -> () | Some z ->
    let f = range_across (all_places ()) l z in across_sided (all_places ()) l z; picked f;
    (match pick f with None -> () | Some y -> start_is y; across_all (all_places ()) l z y; product z.m y.m)

(* {1 When none is found there is none} *)

(* Both lines let a point through: then what is left without the second coordinate does so too. *)
let (both_let @ total) (l : {l : line | 0Z < l.q}) (h : {h : line | h.q < 0Z}) (w : {w : spot | holds l w && holds h w}) : {o : unit | lets (both l h) { x = w.a; m = w.n }} =
  both_def l h; lets_def (both l h) { x = w.a; m = w.n }; holds_def l w; holds_def h w;
  let y = l.p * w.a + l.q * w.b + l.r * w.n in let k = h.p * w.a + h.q * w.b + h.r * w.n in
  let _ : {o : unit | (l.q * h.p - h.q * l.p) * w.a + (l.q * h.r - h.q * l.r) * w.n = l.q * k - h.q * y} = () in product l.q k; product h.q y
let rec (highs_let @ total) (g : {g : range | sided g}) (l : {l : line | 0Z < l.q}) (all : line list) (w : {w : spot | 0Z < w.n && holds l w && all_hold all w && in_range g { x = w.a; m = w.n }}) :
    {o : unit | in_range (with_highs g l all) { x = w.a; m = w.n }} =
  with_highs_def g l all; all_hold_def all w;
  match all with [] -> () | h :: rest ->
    if h.q < 0Z then begin both_let l h w; narrowed_sided g (both l h); narrowed_is g (both l h) { x = w.a; m = w.n }; highs_let (narrowed g (both l h)) l rest w end else highs_let g l rest w
let rec (all_let @ total) (g : {g : range | sided g}) (l : line list) (all : line list) (w : {w : spot | 0Z < w.n && all_hold l w && all_hold all w && in_range g { x = w.a; m = w.n }}) :
    {o : unit | in_range (with_all g l all) { x = w.a; m = w.n }} =
  with_all_def g l all; all_hold_def l w;
  match l with [] -> () | h :: rest ->
    if 0Z < h.q then begin highs_sided g h all; highs_let g h all w; all_let (with_highs g h all) rest all w end
    else if h.q < 0Z then all_let g rest all w
    else begin flat_def h; lets_def (flat h) { x = w.a; m = w.n }; holds_def h w; narrowed_sided g (flat h); narrowed_is g (flat h) { x = w.a; m = w.n }; all_let (narrowed g (flat h)) rest all w end

(* [h] is one of the lines. *)
let[@def] rec one_of (l : line list) (h : line) : bool @ ghost = ghost_ (match l with [] -> false | k :: rest -> k === h || one_of rest h)
(* What the range for the first coordinate has taken in. *)
let rec (highs_say @ total) (g : {g : range | sided g}) (l : line) (all : line list) (z : {z : mark | 0Z < z.m && in_range (with_highs g l all) z}) (h : line) :
    {o : unit | in_range g z && (not (one_of all h && h.q < 0Z) || lets (both l h) z)} =
  with_highs_def g l all; one_of_def all h;
  match all with [] -> () | k :: rest ->
    if k.q < 0Z then begin narrowed_sided g (both l k); highs_say (narrowed g (both l k)) l rest z h; narrowed_is g (both l k) z end else highs_say g l rest z h
let rec (all_say @ total) (g : {g : range | sided g}) (l : line list) (all : line list) (z : {z : mark | 0Z < z.m && in_range (with_all g l all) z}) (k : line) (h : line) :
    {o : unit | in_range g z && (not (one_of l k && 0Z < k.q && one_of all h && h.q < 0Z) || lets (both k h) z) && (not (one_of l k && k.q = 0Z) || lets (flat k) z)} =
  with_all_def g l all; one_of_def l k;
  match l with [] -> () | f :: rest ->
    if 0Z < f.q then begin highs_sided g f all; all_say (with_highs g f all) rest all z k h; highs_say g f all z h end
    else if f.q < 0Z then all_say g rest all z k h
    else begin narrowed_sided g (flat f); all_say (narrowed g (flat f)) rest all z k h; narrowed_is g (flat f) z end

(* Where the bounds of the second coordinate come from. *)
type source = { of_low : line option; of_high : line option }
let[@def] comes_from (g : range) (l : line list) (z : mark) (s : source) : bool @ ghost = ghost_ (
  not g.none && (match g.low, s.of_low with None, None -> true | Some c, Some h -> one_of l h && 0Z < h.q && c === across h z | _ -> false)
  && (match g.high, s.of_high with None, None -> true | Some c, Some h -> one_of l h && h.q < 0Z && c === across h z | _ -> false))
let rec (sources @ total) (g : range) (l : line list) (all : line list) (z : {z : mark | 0Z < z.m}) (s : {s : source | comes_from g all z s})
    (inside : ((h : line) -> {o : unit | not (one_of l h) || (one_of all h && (h.q <> 0Z || lets (flat h) z))}) @ total) : {r : source | comes_from (range_across g l z) all z r} =
  range_across_def g l z;
  match l with [] -> s | h :: rest ->
    let c = across h z in across_def h z; inside h; one_of_def l h; flat_def h; lets_def (flat h) z; product h.q z.m;
    let g2 = narrowed g c in narrowed_def g c; comes_from_def g all z s;
    (match g.low with None -> () | Some d -> tighter_def c d); (match g.high with None -> () | Some d -> tighter_def c d);
    let s2 = if 0Z < h.q then { s with of_low = (match g.low with None -> Some h | Some d -> if is_tighter c d then Some h else s.of_low) }
      else if h.q < 0Z then { s with of_high = (match g.high with None -> Some h | Some d -> if is_tighter c d then Some h else s.of_high) } else s in
    comes_from_def g2 all z s2;
    sources g2 rest all z s2 (fun k -> one_of_def l k; inside k)
let (gap_is @ total) (l : line) (h : line) (z : {z : mark | 0Z < z.m && lets (both l h) z}) : {o : unit | let c = across l z in let d = across h z in above (c.firm || d.firm) (d.v * c.u - c.v * d.u)} =
  across_def l z; across_def h z; both_def l h; lets_def (both l h) z;
  let y = (l.q * h.p - h.q * l.p) * z.x + (l.q * h.r - h.q * l.r) * z.m in product z.m y;
  let _ : {o : unit | (h.p * z.x + h.r * z.m) * (l.q * z.m) - (l.p * z.x + l.r * z.m) * (h.q * z.m) = z.m * y} = () in ()
let (second_there @ total) (l : line list) (z : {z : mark | 0Z < z.m && in_range (with_all (all_places ()) l l) z}) : {o : unit | match pick (range_across (all_places ()) l z) with None -> false | Some _ -> true} =
  let g = all_places () in all_places_def (); start_is z; let s = { of_low = None; of_high = None } in comes_from_def g l z s;
  let r = sources g l l z s (fun h -> all_say g l l z h h) in let f = range_across g l z in comes_from_def f l z r; pick_def f;
  match r.of_low, r.of_high with Some k, Some h -> all_say g l l z k h; gap_is k h z | _ -> ()
let (none_solved @ total) (l : {l : line list | match solve l with None -> true | Some _ -> false}) (w : {w : spot | 0Z < w.n}) : {o : unit | not (all_hold l w)} =
  solve_def l; let g = with_all (all_places ()) l l in let z = { x = w.a; m = w.n } in start_is z; all_sided (all_places ()) l l; picked g;
  match pick g with
  | None -> none_picked g z; if all_hold l w then all_let (all_places ()) l l w else ()
  | Some y -> second_there l y
