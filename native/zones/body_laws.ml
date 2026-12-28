(* Laws of the bodies: what the rule says, in other words, of any right answer.

   [Forest.is_first], [number] and the other parts of the definition do not occur in what is stated. A law speaks of the input
   [g] and of the answer. *)
open Walk_spec
open Maps_spec
open Bodies_spec

(* {1 The words of the rule once more, on the input} *)

(* One can walk from pixel [a] over the pixels of the list to [b]. All are wet, and each is a neighbour of the one before. *)
let[@def] rec walk (g : maps) (a : int) (over : int list) (b : int) : bool @ ghost =
  ghost_ (match over with [] -> a = b && is_wet g a | c :: rest -> is_wet g a && near g.join g.cols a c && walk g c rest b)

let[@def] accepted (g : maps) (b : bodies) : bool @ ghost = ghost_ (right g (Found b))

let (open_ @ total) (g : maps) (b : {b : bodies | accepted g b}) :
    {u : unit | found_right g b && refused g === None && Reach.least_right g && fits g && areas_right g.areas g.rows && Reach.steps_right g && Reach.in_range g} =
  ghost_ (accepted_def g b; right_def g (Found b); refused_def g)

(* The map of the proof has the wet pixels of the input. *)
let (wets @ total) (g : maps) (b : {b : bodies | accepted g b}) (i : int) :
    {u : unit | wet b.map i = is_wet g i && (not (is_wet g i) || (0 <= i && i < Iarray.length b.map)) && Iarray.length b.map = size g.inside} =
  ghost_ (open_ g b; found_right_def g b; fits_def g; wet_def b.map i; at_def b.map i; is_wet_def g i; byte_def g.inside i; size_def g.inside;
  Vox_iarray.at_outside (Vox_string_view.contents g.inside) i;
  if 0 <= i && i < Iarray.length b.map then Bodies.marked_at g b.map (Iarray.length b.map) i else ())

let rec (to_map @ total) (g : maps) (b : {b : bodies | accepted g b}) (a : int) (l : int list) (c : {c : int | walk g a l c}) : {u : unit | is_walk b.map g.join g.cols a l c} =
  ghost_ (walk_def g a l c; is_walk_def b.map g.join g.cols a l c; wets g b a;
  match l with [] -> () | d :: r -> to_map g b d r c)
let rec (of_map @ total) (g : maps) (b : {b : bodies | accepted g b}) (a : int) (l : int list) (c : {c : int | is_walk b.map g.join g.cols a l c}) : {u : unit | walk g a l c} =
  ghost_ (walk_def g a l c; is_walk_def b.map g.join g.cols a l c; wets g b a;
  match l with [] -> () | d :: r -> of_map g b d r c)

(* {1 Two pixels have one number exactly when there is a walk} *)

let (number_is @ total) (g : maps) (b : {b : bodies | accepted g b}) (i : int) :
    {u : unit | at b.numbers i = (if 0 <= i && i < Iarray.length b.map then number g b.first i else -1)
      && (at b.numbers i < 0 || (is_wet g i && stays g b.first (at b.first i)))
      && (at b.numbers i = -1 || 0 <= at b.numbers i)} =
  ghost_ (open_ g b; found_right_def g b; at_def b.numbers i; number_def g b.first i; wets g b i; Forest.first_is b.map g.join g.cols b.steps b.first i; stays_def g b.first (at b.first i);
  Bodies.before_small g b.first (at b.first i);
  if 0 <= i && i < Iarray.length b.map then Bodies.numbered_at g b.first b.numbers (Iarray.length b.map) i else ())

let (walk_one_number @ total) (g : maps) (b : {b : bodies | accepted g b}) (a : int) (l : int list) (c : {c : int | walk g a l c}) :
    {u : unit | at b.numbers a = at b.numbers c && is_wet g a && is_wet g c} =
  ghost_ (open_ g b; found_right_def g b; to_map g b a l c; Forest.same_when_walk b.map g.join g.cols b.steps b.first a l c;
  number_is g b a; number_is g b c; number_def g b.first a; number_def g b.first c; wets g b a; wets g b c)

let rec (before_grows @ total) (g : maps) (first : int iarray) (p : {p : int | stays g first p}) (q : {q : int | p < q}) :
    {u : unit | before g first p < before g first q} =
  ghost_ (before_def g first q; stays_def g first p; Bodies.before_small g first (q - 1); if p = q - 1 then () else before_grows g first p (q - 1))
[@@decreases let q : int = q in if 0 < q then q else 0]

let (same_first @ total) (g : maps) (b : {b : bodies | accepted g b}) (a : {a : int | 0 <= at b.numbers a}) (c : {c : int | at b.numbers a = at b.numbers c}) :
    {u : unit | at b.first a = at b.first c} =
  ghost_ (number_is g b a; number_is g b c; number_def g b.first a; number_def g b.first c;
  let p = at b.first a in let q = at b.first c in
  if p < q then before_grows g b.first p q else if q < p then before_grows g b.first q p else ())

let (one_number_walk @ total) (g : maps) (b : {b : bodies | accepted g b}) (a : {a : int | 0 <= at b.numbers a}) (c : {c : int | at b.numbers a = at b.numbers c}) :
    {l : int list | walk g a l c} @ ghost =
  ghost_ (same_first g b a c; number_is g b a; number_is g b c; wets g b a; wets g b c; open_ g b; found_right_def g b;
    let l = Forest.walk_when_same b.map g.join g.cols b.steps b.first a c in of_map g b a l c; l)

(* {1 A pixel without a number}  It is dry, or there are fewer than [least] pixels that one can walk to. *)

let (numbered_is_wet @ total) (g : maps) (b : {b : bodies | accepted g b}) (a : {a : int | 0 <= at b.numbers a}) : {u : unit | is_wet g a && 0 <= a && a < size g.inside} =
  ghost_ (number_is g b a; wets g b a)

(* Different pixels below [n], the largest first, each at the end of a walk from [a]. *)
type trip = { over : int list; to_ : int }
let[@def] rec trips (g : maps) (a : int) (n : int) (l : trip list) : bool @ ghost =
  ghost_ (match l with [] -> true | t :: rest -> 0 <= t.to_ && t.to_ < n && walk g a t.over t.to_ && trips g a t.to_ rest)
let[@def] rec many (l : trip list) : Bigint.t = match l with [] -> 0Z | _ :: rest -> Bigint.add 1Z (many rest)

let rec (total_grows @ total) (g : maps) (a : int iarray) (b : int) (n : int) (m : {m : int | n <= m}) : {u : unit | Bigint.( <= ) (total g Number a b n) (total g Number a b m)} =
  ghost_ (total_def g Number a b m; if n = m || m <= 0 then total_def g Number a b n else begin value_def g Number (m - 1); total_grows g a b n (m - 1) end)
[@@decreases let m : int = m in if 0 < m then m else 0]

let (one_first @ total) (g : maps) (b : {b : bodies | accepted g b}) (a : int) (l : int list) (c : {c : int | walk g a l c}) : {u : unit | at b.first a = at b.first c} =
  ghost_ (to_map g b a l c; open_ g b; found_right_def g b; Forest.same_when_walk b.map g.join g.cols b.steps b.first a l c)
let rec (trips_few @ total) (g : maps) (b : {b : bodies | accepted g b}) (a : int) (n : {n : int | n <= size g.inside}) (l : {l : trip list | trips g a n l}) :
    {u : unit | Bigint.( <= ) (many l) (total g Number b.first (at b.first a) n)} =
  ghost_ (trips_def g a n l; many_def l; let p = at b.first a in
  match l with
  | [] -> total_def g Number b.first p 0; total_grows g b.first p 0 (if 0 < n then n else 0); total_def g Number b.first p n
  | t :: rest ->
    let i = t.to_ in trips_few g b a i rest; one_first g b a t.over i; total_def g Number b.first p (i + 1); value_def g Number i; total_grows g b.first p (i + 1) n)

let (before_small_ @ total) (g : maps) (b : bodies) (p : int) : {u : unit | 0 <= before g b.first p} = ghost_ (Bodies.before_small g b.first p)
let (left_out_is_small @ total) (g : maps) (b : {b : bodies | accepted g b}) (a : {a : int | is_wet g a && at b.numbers a < 0}) (l : {l : trip list | trips g a (size g.inside) l}) :
    {u : unit | Bigint.( < ) (many l) g.least} =
  ghost_ (trips_few g b a (size g.inside) l; number_is g b a; wets g b a; wets g b 0; open_ g b; found_right_def g b; number_def g b.first a;
    let p = at b.first a in Forest.first_is b.map g.join g.cols b.steps b.first a; stays_def g b.first p; before_small_ g b p;
    Forest.first_is b.map g.join g.cols b.steps b.first 0)

(* The other way round: from a pixel with a number one can walk to at least [least] different pixels. *)
let (trips_wider @ total) (g : maps) (a : int) (n : int) (m : {m : int | n <= m}) (l : {l : trip list | trips g a n l}) : {u : unit | trips g a m l} =
  ghost_ (trips_def g a n l; trips_def g a m l)
let rec (same_total @ total) (g : maps) (b : {b : bodies | accepted g b}) (a : {a : int | 0 <= at b.numbers a}) (n : {n : int | n <= size g.inside}) (what : what) :
    {u : unit | Bigint.equal (total g what b.numbers (at b.numbers a) n) (total g what b.first (at b.first a) n)} =
  ghost_ (total_def g what b.numbers (at b.numbers a) n; total_def g what b.first (at b.first a) n;
  if 0 < n then begin
    let i = n - 1 in same_total g b a i what;
    if at b.numbers i = at b.numbers a then same_first g b a i
    else begin number_is g b a; number_is g b i; number_def g b.first a; number_def g b.first i; wets g b i end end
  else ())
[@@decreases let n : int = n in if 0 < n then n else 0]
let rec (all_trips @ total) (g : maps) (b : {b : bodies | accepted g b}) (a : {a : int | 0 <= at b.numbers a}) (n : {n : int | n <= size g.inside}) :
    {l : trip list | trips g a n l && Bigint.equal (many l) (total g Number b.numbers (at b.numbers a) n)} @ ghost =
  ghost_ (total_def g Number b.numbers (at b.numbers a) n;
  if n <= 0 then begin trips_def g a n []; many_def []; [] end
  else begin
    let i = n - 1 in let l = all_trips g b a i in value_def g Number i;
    if at b.numbers i = at b.numbers a then begin
      let over = one_number_walk g b a i in let r = { over; to_ = i } :: l in trips_def g a n r; many_def r; r end
    else begin trips_wider g a i n l; l end end)
[@@decreases let n : int = n in if 0 < n then n else 0]

let (kept_is_large @ total) (g : maps) (b : {b : bodies | accepted g b}) (a : {a : int | 0 <= at b.numbers a}) :
    {l : trip list | trips g a (size g.inside) l && Bigint.( <= ) g.least (many l)} @ ghost =
  ghost_ (number_is g b a; same_total g b a (size g.inside) Number; stays_def g b.first (at b.first a); wets g b a; open_ g b; found_right_def g b;
    Forest.first_is b.map g.join g.cols b.steps b.first a; all_trips g b a (size g.inside))

(* {1 The order}  The body with the lower number has a pixel before all pixels of the other. *)

let (first_pixel @ total) (g : maps) (b : {b : bodies | accepted g b}) (a : {a : int | 0 <= at b.numbers a}) : {p : int | at b.numbers p = at b.numbers a && p = at b.first a} @ ghost =
  ghost_ (let p = at b.first a in number_is g b a; wets g b a; open_ g b; found_right_def g b; Forest.first_is b.map g.join g.cols b.steps b.first a;
    number_is g b p; number_def g b.first a; number_def g b.first p; wets g b p; p)
let (in_order @ total) (g : maps) (b : {b : bodies | accepted g b}) (a : {a : int | 0 <= at b.numbers a}) (c : {c : int | at b.numbers a < at b.numbers c}) :
    {p : int | at b.numbers p = at b.numbers a && p < c} @ ghost =
  ghost_ (let p = first_pixel g b a in let q = first_pixel g b c in
    number_is g b a; number_is g b c; number_def g b.first a; number_def g b.first c; wets g b c; open_ g b; found_right_def g b; Forest.first_is b.map g.join g.cols b.steps b.first c;
    (if q < p then before_grows g b.first q p else ()); p)

(* {1 No number is passed over}  The list has a body for each number from 0 on, and each number has a pixel. *)

let[@def] rec long (l : body list) : int = match l with [] -> 0 | _ :: rest -> let k = long rest in if k < 4_000_000_000_000_000_000 then k + 1 else k
let rec (listed_long @ total) (g : maps) (a : int iarray) (b : {b : int | 0 <= b}) (l : body list) (all : {all : int | all <= 2_500_000_000 && listed g a b l all}) : {u : unit | long l = all - b} =
  ghost_ (listed_def g a b l all; long_def l; match l with [] -> () | _ :: rest -> listed_long g a (b + 1) rest all)
let rec (has_pixel @ total) (g : maps) (first : int iarray) (n : int) (k : {k : int | 0 <= k && k < before g first n}) : {p : int | 0 <= p && p < n && stays g first p && before g first p = k} @ ghost =
  ghost_ (before_def g first n; if stays g first (n - 1) && before g first (n - 1) = k then n - 1 else has_pixel g first (n - 1) k)
[@@decreases let n : int = n in if 0 < n then n else 0]
let (numbers_used @ total) (g : maps) (b : {b : bodies | accepted g b}) (k : {k : int | 0 <= k && k < long b.bodies}) : {p : int | at b.numbers p = k} @ ghost =
  ghost_ (open_ g b; found_right_def g b; let n = Iarray.length b.first in wets g b 0; Forest.first_is b.map g.join g.cols b.steps b.first 0; Bodies.before_small g b.first n;
    listed_long g b.numbers 0 b.bodies (before g b.first n); let p = has_pixel g b.first n k in stays_def g b.first p; number_def g b.first p; number_is g b p; p)
let (no_more_numbers @ total) (g : maps) (b : {b : bodies | accepted g b}) (i : int) : {u : unit | at b.numbers i < long b.bodies} =
  ghost_ (open_ g b; found_right_def g b; let n = Iarray.length b.first in wets g b i; Forest.first_is b.map g.join g.cols b.steps b.first i; Bodies.before_small g b.first n;
    listed_long g b.numbers 0 b.bodies (before g b.first n); number_is g b i; number_def g b.first i; let p = at b.first i in stays_def g b.first p; long_def b.bodies;
    if 0 <= at b.numbers i then before_grows g b.first p n else ())
