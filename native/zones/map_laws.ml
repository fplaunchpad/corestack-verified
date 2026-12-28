(* Laws of the maps: which pixels are wet, that the order of the years does not matter, and the figures of a body in other words. *)
open Walk_spec
open Maps_spec
open Bodies_spec
open Body_laws

(* {1 One answer}  It depends on the wet pixels, and on nothing else of the maps. *)

(* The same grid, areas and arguments. *)
let[@def] alike (g : maps) (h : maps) : bool @ ghost =
  ghost_ (Bigint.equal g.unit_of h.unit_of && Bigint.equal g.x0 h.x0 && Bigint.equal g.y0 h.y0 && Bigint.equal g.dx h.dx && Bigint.equal g.dy h.dy
    && g.rows = h.rows && g.cols = h.cols && g.areas === h.areas && g.join === h.join && Bigint.equal g.least h.least)

let rec (total_alike @ total) (g : maps) (h : {h : maps | alike g h}) (what : what) (a : int iarray) (b : int) (n : int) : {u : unit | Bigint.equal (total g what a b n) (total h what a b n)} =
  ghost_ (total_def g what a b n; total_def h what a b n; alike_def g h;
  if 0 < n then begin total_alike g h what a b (n - 1); value_def g what (n - 1); value_def h what (n - 1) end else ())
[@@decreases let n : int = n in if 0 < n then n else 0]
let rec (ends_alike @ total) (g : maps) (h : {h : maps | alike g h}) (axis : axis) (a : int iarray) (b : int) (n : int) :
    {u : unit | lowest g axis a b n = lowest h axis a b n && highest g axis a b n = highest h axis a b n} =
  ghost_ (lowest_def g axis a b n; lowest_def h axis a b n; highest_def g axis a b n; highest_def h axis a b n; alike_def g h;
  if 0 < n then begin ends_alike g h axis a b (n - 1); place_def g axis (n - 1); place_def h axis (n - 1) end else ())
[@@decreases let n : int = n in if 0 < n then n else 0]
let rec (before_alike @ total) (g : maps) (h : {h : maps | alike g h}) (first : int iarray) (p : int) : {u : unit | before g first p = before h first p && stays g first p = stays h first p} =
  ghost_ (before_def g first p; before_def h first p; stays_def g first p; stays_def h first p; total_alike g h Number first p (Iarray.length first); alike_def g h;
  if 0 < p then before_alike g h first (p - 1) else ())
[@@decreases let p : int = p in if 0 < p then p else 0]

let (one_body @ total) (g : maps) (h : {h : maps | alike g h}) (a : int iarray) (b : int) (r : {r : body | body_is g a b r}) (s : {s : body | body_is h a b s}) : {u : unit | r === s} =
  ghost_ (let n = Iarray.length a in alike_def g h; body_is_def g a b r; body_is_def h a b s;
    total_alike g h Number a b n; total_alike g h Areas a b n; total_alike g h East a b n; total_alike g h North a b n; ends_alike g h Down a b n; ends_alike g h Right a b n;
    Figure.wider_def g g.dx (lowest g Right a b n) (highest g Right a b n); Figure.wider_def g g.dy (lowest g Down a b n) (highest g Down a b n);
    Figure.wider_def h h.dx (lowest h Right a b n) (highest h Right a b n); Figure.wider_def h h.dy (lowest h Down a b n) (highest h Down a b n);
    let k = total g Number a b n in let e = total g East a b n in let s = total g North a b n in
    Figure.mean_def g e k; Figure.mean_def h e k; Figure.mean_def g s k; Figure.mean_def h s k)
let rec (one_list @ total) (g : maps) (h : {h : maps | alike g h}) (a : int iarray) (b : int) (l : body list) (all : {n : int | listed g a b l n}) (k : {k : body list | listed h a b k all}) :
    {u : unit | l === k} =
  ghost_ (listed_def g a b l all; listed_def h a b k all;
  match l, k with
  | r :: rest, s :: later -> one_body g h a b r s; one_list g h a (b + 1) rest all later
  | _ -> ())

let (same_answer @ total) (g : maps) (h : {h : maps | alike g h}) (b : {b : bodies | accepted g b}) (c : {c : bodies | accepted h c})
    (same : ((i : int) -> {u : unit | is_wet g i = is_wet h i}) @ total) : {u : unit | b.numbers === c.numbers && b.bodies === c.bodies} =
  ghost_ (open_ g b; open_ h c; found_right_def g b; found_right_def h c; alike_def g h; Reach.pixels_def g; Reach.pixels_def h; let n = Iarray.length b.map in
    Forest.first_is b.map g.join g.cols b.steps b.first 0; Forest.first_is c.map h.join h.cols c.steps c.first 0;
    let (inside @ total) (a : int iarray) (d : {d : int iarray | Iarray.length a = Iarray.length d}) (equal : ((i : int) -> {u : unit | at a i = at d i}) @ total) : {u : unit | a === d} =
      Vox_iarray.extensional a d (fun i -> equal i; at_def a i; at_def d i; Vox_iarray.at_outside a i; Vox_iarray.at_outside d i;
        if 0 <= i && i < Iarray.length a then begin Vox_iarray.at_get a i; Vox_iarray.at_get d i end else ()) in
    inside b.first c.first (fun i ->
      Forest.one_answer b.map c.map g.join g.cols b.steps c.steps b.first c.first (fun i -> wets g b i; wets h c i; same i) i);
    inside b.numbers c.numbers (fun i -> number_is g b i; number_is h c i; number_def g b.first i; number_def h c.first i; before_alike g h b.first (at b.first i));
    before_alike g h b.first n;
    one_list g h b.numbers 0 b.bodies (before g b.first n) c.bodies)

(* {1 The order of the years}  Two years that are next to each other change places. Every order comes from such changes. *)

let[@def] rec exchanged (l : string list) (k : string list) : bool @ ghost =
  ghost_ (match l, k with
    | a :: l, b :: k -> (a === b && exchanged l k) || (match l, k with b' :: l, a' :: k -> a === a' && b === b' && l === k | _ -> false)
    | _ -> false)
let rec (exchanged_wet @ total) (l : string list) (k : {k : string list | exchanged l k}) (i : int) : {u : unit | water_once l i = water_once k i && known_always l i = known_always k i} =
  ghost_ (exchanged_def l k; water_once_def l i; water_once_def k i; known_always_def l i; known_always_def k i;
  match l, k with
  | a :: l, b :: k ->
    water_once_def l i; water_once_def k i; known_always_def l i; known_always_def k i;
    if exchanged l k then exchanged_wet l k i else ()
  | _ -> ())
let (order_of_years @ total) (g : {g : maps | g.years === All}) (h : {h : maps | alike g h && h.years === All && h.gap === g.gap && h.inside === g.inside && exchanged g.codes h.codes})
    (b : {b : bodies | accepted g b}) (c : {c : bodies | accepted h c}) : {u : unit | b.numbers === c.numbers && b.bodies === c.bodies} =
  ghost_ (same_answer g h b c (fun i -> is_wet_def g i; is_wet_def h i; used_def g; used_def h; exchanged_wet g.codes h.codes i))

(* {1 Wet pixels in other words} *)

(* The map of year [y], from 0 on, and whether that year is used. *)
let[@def] rec code_in (codes : string list) (y : Bigint.t) (i : int) : int @ ghost =
  ghost_ (match codes with [] -> 0 | s :: rest -> if Bigint.equal y 0Z then byte s i else code_in rest (Bigint.sub y 1Z) i)
let[@def] rec has_year (codes : string list) (y : Bigint.t) = match codes with [] -> false | _ :: rest -> Bigint.equal y 0Z || (Bigint.( < ) 0Z y && has_year rest (Bigint.sub y 1Z))
let[@def] counts (g : maps) (y : Bigint.t) = has_year g.codes y && (match g.years with All -> true | But_last -> has_year g.codes (Bigint.add y 1Z) || Bigint.equal y 0Z)

let rec (cut @ total) (codes : string list) (y : Bigint.t) (i : int) :
    {u : unit | has_year (without_last codes) y = (Bigint.( <= ) 0Z y && has_year codes (Bigint.add y 1Z)) && (not (has_year (without_last codes) y) || (has_year codes y && code_in (without_last codes) y i = code_in codes y i))} =
  ghost_ (without_last_def codes; has_year_def codes y; has_year_def codes (Bigint.add y 1Z); has_year_def (without_last codes) y; code_in_def codes y i; code_in_def (without_last codes) y i;
  match codes with [] -> () | [ s ] -> has_year_def [] y; has_year_def [] (Bigint.sub y 1Z) | _ :: rest -> has_year_def rest y; cut rest (Bigint.sub y 1Z) i)
let (used_years @ total) (g : maps) (y : Bigint.t) (i : int) :
    {u : unit | has_year (used g) y = counts g y && (not (counts g y) || code_in (used g) y i = code_in g.codes y i)} =
  ghost_ (used_def g; counts_def g y; cut g.codes y i; has_year_def g.codes y; has_year_def g.codes (Bigint.add y 1Z);
    match g.codes with [] -> has_year_def [] (Bigint.sub y 1Z) | [ _ ] -> has_year_def [] y; has_year_def [] (Bigint.sub y 1Z) | _ :: rest -> has_year_def rest y; has_year_def rest (Bigint.sub y 1Z))

let[@def] wet_code (c : int) = 1 < c && c < 5
let[@def] missing (c : int) = c < 1 || 13 < c

let rec (water_in @ total) (codes : string list) (y : {y : Bigint.t | has_year codes y}) (i : int) :
    {u : unit | (not (wet_code (code_in codes y i)) || water_once codes i) && (not (missing (code_in codes y i)) || not (known_always codes i))} =
  ghost_ (has_year_def codes y; code_in_def codes y i; water_once_def codes i; known_always_def codes i; let c = code_in codes y i in wet_code_def c; missing_def c; is_water_def c; is_known_def c;
  match codes with [] -> () | _ :: rest -> if Bigint.equal y 0Z then () else water_in rest (Bigint.sub y 1Z) i)
(* A used year with water makes a pixel inside wet, unless a used year is missing and [Strict] is asked for. A pixel outside is dry. *)
let (wet_when @ total) (g : maps) (i : {i : int | byte g.inside i <> 0}) (y : {y : Bigint.t | counts g y && wet_code (code_in g.codes y i)}) :
    {u : unit | is_wet g i || g.gap === Strict} =
  ghost_ (used_years g y i; water_in (used g) y i; is_wet_def g i)
let (dry_when @ total) (g : maps) (i : int) (y : Bigint.t) :
    {u : unit | (byte g.inside i <> 0 || not (is_wet g i)) && (g.gap === Ignore || not (counts g y) || not (missing (code_in g.codes y i)) || not (is_wet g i))} =
  ghost_ (used_years g y i; is_wet_def g i; if counts g y then water_in (used g) y i else ())
(* If no used year has water at a pixel, it is dry. If one is wet for [Ignore] and no used year is missing, it is wet for [Strict]. *)
let (years_not_below @ total) (codes : string list) (y : {y : Bigint.t | has_year codes y}) : {u : unit | Bigint.( <= ) 0Z y} = ghost_ (has_year_def codes y)
let rec (never @ total) (codes : string list) (i : int) (none : ((y : {y : Bigint.t | has_year codes y}) -> {u : unit | not (wet_code (code_in codes y i))}) @ total) :
    {u : unit | not (water_once codes i)} =
  ghost_ (water_once_def codes i; match codes with
  | [] -> ()
  | s :: rest ->
    has_year_def codes 0Z; code_in_def codes 0Z i; wet_code_def (byte s i); is_water_def (byte s i); none 0Z;
    never rest i (fun y -> years_not_below rest y; has_year_def codes (Bigint.add y 1Z); code_in_def codes (Bigint.add y 1Z) i; none (Bigint.add y 1Z)))
let rec (always_known @ total) (codes : string list) (i : int) (all : ((y : {y : Bigint.t | has_year codes y}) -> {u : unit | not (missing (code_in codes y i))}) @ total) :
    {u : unit | known_always codes i} =
  ghost_ (known_always_def codes i; match codes with
  | [] -> ()
  | s :: rest ->
    has_year_def codes 0Z; code_in_def codes 0Z i; missing_def (byte s i); is_known_def (byte s i); all 0Z;
    always_known rest i (fun y -> years_not_below rest y; has_year_def codes (Bigint.add y 1Z); code_in_def codes (Bigint.add y 1Z) i; all (Bigint.add y 1Z)))
let (dry_without_water @ total) (g : maps) (i : int) (none : ((y : {y : Bigint.t | counts g y}) -> {u : unit | not (wet_code (code_in g.codes y i))}) @ total) : {u : unit | not (is_wet g i)} =
  ghost_ (is_wet_def g i; never (used g) i (fun y -> used_years g y i; none y))
let (wet_when_known @ total) (g : maps) (i : {i : int | byte g.inside i <> 0}) (y : {y : Bigint.t | counts g y && wet_code (code_in g.codes y i)})
    (all : ((y : {y : Bigint.t | counts g y}) -> {u : unit | not (missing (code_in g.codes y i))}) @ total) : {u : unit | is_wet g i} =
  ghost_ (used_years g y i; water_in (used g) y i; is_wet_def g i; always_known (used g) i (fun y -> used_years g y i; all y))

(* {1 Neighbours in other words}  By the squares of the steps down and to the right: together 1 for a side, 1 or 2 with the corners.
   [r], [c] and [q], [d] are the rows and columns of the two pixels. *)
module Steps = struct
  open Bigint
  let[@def] squares (r : int) (c : int) (q : int) (d : int) = (of_int r - of_int q) * (of_int r - of_int q) + (of_int c - of_int d) * (of_int c - of_int d)
  let (small @ total) (v : t) : {u : unit | 0Z <= v * v && Stdlib.( = ) (v * v = 0Z) (v = 0Z) && Stdlib.( = ) (v * v <= 2Z) (-1Z <= v && v <= 1Z) && Stdlib.( = ) (v * v = 1Z) (v = 1Z || v = -1Z)} =
    ghost_ (if v < -1Z then (let _ : {u : unit | 4Z <= v * v} = () in ()) else if 1Z < v then (let _ : {u : unit | 4Z <= v * v} = () in ()) else ())
end
let (neighbours @ total) (w : Forest.width) (a : Forest.index) (b : Forest.index) (r : {r : int | 0 <= r && r < 2_500_000_000}) (c : {c : int | 0 <= c && c < w && Forest.B.placed w r c a})
    (q : {q : int | 0 <= q && q < 2_500_000_000}) (d : {d : int | 0 <= d && d < w && Forest.B.placed w q d b}) :
    {u : unit | near Side w a b = Bigint.equal (Steps.squares r c q d) 1Z && near Corner w a b = (Bigint.equal (Steps.squares r c q d) 1Z || Bigint.equal (Steps.squares r c q d) 2Z)} =
  ghost_ (Forest.place_of w a r c; Forest.place_of w b q d; near_def Side w a b; near_def Corner w a b; Steps.squares_def r c q d;
    Steps.small (Bigint.sub (Bigint.of_int r) (Bigint.of_int q)); Steps.small (Bigint.sub (Bigint.of_int c) (Bigint.of_int d)))
