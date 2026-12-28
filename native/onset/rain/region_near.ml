(* The nearest cell with a code. For each cell of a row the nearest one in its own column is known, from one walk to the south and one to the
   north. The nearest of all is then the best of these, one for each column. *)
open Common_spec
open Region_spec

(* {1 Which of two places comes first}  The nearer one, then the one further north, then the one further west. *)

let[@def] before (r : int) (c : int) (a : int) (b : int) (p : int) (q : int) =
  let d = distance r c a b in let e = distance r c p q in
  Bigint.( < ) d e || (Bigint.equal d e && (a < p || (a = p && b <= q)))

type index = {n : int | -1_000 <= n && n <= 1_000}

let (squares @ total) (x : {x : int | -2_000 <= x && x <= 2_000}) (y : {y : int | -2_000 <= y && y <= 2_000}) :
    {u : unit | let a = if x < 0 then - x else x in let b = if y < 0 then - y else y in
      (a >= b || Bigint.( < ) (square x) (square y)) && (a <> b || Bigint.equal (square x) (square y)) && Bigint.( <= ) 0Z (square x) && Bigint.( <= ) (square x) 4_000_000Z} =
  square_def x; square_def y;
  let a = if x < 0 then - x else x in let b = if y < 0 then - y else y in
  let less (p : {p : Bigint.t | Bigint.( <= ) 0Z p}) (q : {q : Bigint.t | Bigint.( < ) p q}) : {u : unit | Bigint.( < ) (Bigint.mul p p) (Bigint.mul q q)} = () in
  let sign (p : Bigint.t) : {u : unit | Bigint.equal (Bigint.mul (Bigint.neg p) (Bigint.neg p)) (Bigint.mul p p) && Bigint.( <= ) 0Z (Bigint.mul p p)} = () in
  let most (p : {p : Bigint.t | Bigint.( <= ) 0Z p && Bigint.( <= ) p 2_000Z}) : {u : unit | Bigint.( <= ) (Bigint.mul p p) 4_000_000Z} = () in
  sign (Bigint.of_int x); sign (Bigint.of_int y); most (Bigint.of_int a);
  if a < b then less (Bigint.of_int a) (Bigint.of_int b) else ()

(* {1 The definition gives the first place} *)

type part = {m : map | 1 <= m.j.down && m.j.down <= 1_000 && 1 <= m.j.across && m.j.across <= 1_000}

let[@def] in_part (m : map) (a : int) (b : int) = 0 <= a && a < m.j.down && 0 <= b && b < m.j.across
(* What is found is a cell with a code, and it was looked at before the cell (a, b). *)
let[@def] found (m : map) (r : int) (c : int) (a : int) (b : int) (n : near) =
  match n with Nowhere -> true | At n -> in_part m n.nr n.nc && own m n.nr n.nc <> 0 && Bigint.equal n.d (distance r c n.nr n.nc) && (n.nr < a || (n.nr = a && n.nc < b))
(* It is not behind (p, q) when that was looked at. *)
let[@def] least (m : map) (r : int) (c : int) (a : int) (b : int) (p : int) (q : int) (n : near) =
  own m p q = 0 || not (p < a || (p = a && q < b)) || (match n with Nowhere -> false | At n -> before r c n.nr n.nc p q)

let (take_right @ total) (m : part) (r : int) (c : int) (a : {a : int | 0 <= a && a < m.j.down}) (b : {b : int | 0 <= b && b < m.j.across}) (p : int) (q : int)
    (n : {n : near | found m r c a b n && least m r c a b p q n}) : {u : unit | let k = take m r c a b n in found m r c a (b + 1) k && least m r c a (b + 1) p q k} =
  let k = take m r c a b n in
  take_def m r c a b n; found_def m r c a b n; found_def m r c a (b + 1) k; least_def m r c a b p q n; least_def m r c a (b + 1) p q k; in_part_def m a b; before_def r c a b p q; before_def r c a b a b;
  match n with Nowhere -> () | At n -> before_def r c n.nr n.nc p q; before_def r c n.nr n.nc a b

let rec (along_right @ total) (m : part) (r : int) (c : int) (a : {a : int | 0 <= a && a < m.j.down}) (b : {b : int | 0 <= b && b <= m.j.across}) (p : int) (q : int)
    (n : {n : near | found m r c a b n && least m r c a b p q n}) : {u : unit | let k = along m r c a b n in found m r c a m.j.across k && least m r c a m.j.across p q k} =
  along_def m r c a b n; if b < m.j.across then begin take_right m r c a b p q n; along_right m r c a (b + 1) p q (take m r c a b n) end else ()
[@@decreases let b : int = b in let n : int = m.j.across in n - b]

let rec (nearest_right @ total) (m : part) (r : int) (c : int) (a : {a : int | 0 <= a && a <= m.j.down}) (p : int) (q : {q : int | 0 <= q && q < m.j.across})
    (n : {n : near | found m r c a 0 n && least m r c a 0 p q n}) : {u : unit | let k = nearest m r c a n in found m r c m.j.down 0 k && least m r c m.j.down 0 p q k} =
  nearest_def m r c a n;
  if a < m.j.down then begin
    along_right m r c a 0 p q n; let k = along m r c a 0 n in
    found_def m r c a m.j.across k; found_def m r c (a + 1) 0 k; least_def m r c a m.j.across p q k; least_def m r c (a + 1) 0 p q k;
    (match k with Nowhere -> () | At k -> in_part_def m k.nr k.nc);
    nearest_right m r c (a + 1) p q k end
  else ()
[@@decreases let a : int = a in let n : int = m.j.down in n - a]

(* The one place that is a cell with a code and not behind any other one. *)
let (is_nearest @ total) (m : part) (r : int) (c : int) (a : int) (b : {b : int | in_part m a b && own m a b <> 0})
    (all : ((p : int) -> (q : int) -> {u : unit | not (in_part m p q) || own m p q = 0 || before r c a b p q}) @ total) :
    {u : unit | match nearest m r c 0 Nowhere with Nowhere -> false | At n -> n.nr = a && n.nc = b} =
  in_part_def m a b; found_def m r c 0 0 Nowhere; least_def m r c 0 0 a b Nowhere;
  nearest_right m r c 0 a b Nowhere;
  let k = nearest m r c 0 Nowhere in
  found_def m r c m.j.down 0 k; least_def m r c m.j.down 0 a b k;
  match k with Nowhere -> () | At n -> all n.nr n.nc; before_def r c a b n.nr n.nc; before_def r c n.nr n.nc a b

(* {1 The nearest in a column} *)

(* A row of a cell with a code, and that code. *)
type seen = { at : int; its : int }

(* No cell of column [b] from row [a] up to and without [n] has a code. *)
let[@def] rec free (m : map) (b : int) (a : int) (n : int) = if 0 <= a && a < n then own m a b = 0 && free m b (a + 1) n else true
[@@decreases let a : int = a in let n : int = n in if 0 <= a && a < n then n - a else 0]
let rec (free_at @ total) (m : map) (b : int) (a : {a : int | 0 <= a}) (n : {n : int | free m b a n}) (k : {k : int | a <= k && k < n}) : {u : unit | own m k b = 0} =
  free_def m b a n; if k = a then () else free_at m b (a + 1) n k
[@@decreases let a : int = a in let k : int = k in k - a]
let rec (free_more @ total) (m : map) (b : int) (a : {a : int | 0 <= a}) (n : {n : int | a <= n && free m b a n && own m n b = 0}) : {u : unit | free m b a (n + 1)} =
  free_def m b a n; free_def m b a (n + 1); free_def m b (n + 1) (n + 1); if a < n then free_more m b (a + 1) n else ()
[@@decreases let a : int = a in let n : int = n in n - a]

(* The last cell with a code down to row [r], with row -1 for none, and the first one from row [r] on, with the row behind the last for none. *)
let[@def] is_above (m : map) (r : int) (b : int) (v : seen) = -1 <= v.at && v.at <= r && (v.at = -1 || (own m v.at b = v.its && v.its <> 0)) && free m b (v.at + 1) (r + 1)
let[@def] is_below (m : map) (r : int) (b : int) (v : seen) = r <= v.at && v.at <= m.j.down && (v.at = m.j.down || (own m v.at b = v.its && v.its <> 0)) && free m b r v.at

(* The same for all columns from [b] on. *)
let[@def] rec aboves (m : map) (r : int) (b : int) (l : seen list) = match l with [] -> m.j.across <= b | v :: later -> b < m.j.across && is_above m r b v && aboves m r (b + 1) later
let[@def] rec belows (m : map) (r : int) (b : int) (l : seen list) = match l with [] -> m.j.across <= b | v :: later -> b < m.j.across && is_below m r b v && belows m r (b + 1) later
let[@def] rec owns (m : map) (r : int) (b : int) (l : int list) = match l with [] -> m.j.across <= b | v :: later -> b < m.j.across && v = own m r b && owns m r (b + 1) later

let rec (all_none @ total) (m : map @ ghost) (above : bool) (n : {n : int | n = m.j.across && 0 <= n && 0 <= m.j.down && m.j.down <= 1_000}) (down : {d : int | d = m.j.down}) (b : {b : int | 0 <= b && b <= n}) :
    {l : seen list | if above then aboves m (-1) b l else belows m down b l} =
  if b = n then begin let l : seen list = [] in ghost_ (aboves_def m (-1) b l; belows_def m down b l); l end
  else begin
    let v = { at = (if above then -1 else down); its = 0 } in
    let l = v :: all_none m above n down (b + 1) in
    ghost_ (aboves_def m (-1) b l; belows_def m down b l; is_above_def m (-1) b v; is_below_def m down b v; free_def m b 0 0; free_def m b down down); l end
[@@decreases let b : int = b in let n : int = n in n - b]

let rec (go_south @ total) (m : map @ ghost) (r : {r : int | 0 <= r && r <= 1_000}) (b : int @ ghost) (o : {o : int list | owns m r b o}) (l : {l : seen list | aboves m (r - 1) b l}) :
    {l : seen list | aboves m r b l} =
  ghost_ (owns_def m r b o; aboves_def m (r - 1) b l);
  match o, l with
  | k :: o, v :: l ->
    let w = if k = 0 then v else { at = r; its = k } in
    let more = w :: go_south m (r + 1 - 1) (ghost_ (b + 1)) o l in
    ghost_ (aboves_def m r b more; is_above_def m (r - 1) b v; is_above_def m r b w; (if k = 0 then free_more m b (v.at + 1) r else free_def m b (r + 1) (r + 1))); more
  | _ -> let l : seen list = [] in ghost_ (aboves_def m r b l); l

let rec (go_north @ total) (m : map @ ghost) (r : {r : int | 0 <= r && r < m.j.down}) (b : int @ ghost) (o : {o : int list | owns m r b o}) (l : {l : seen list | belows m (r + 1) b l}) :
    {l : seen list | belows m r b l} =
  ghost_ (owns_def m r b o; belows_def m (r + 1) b l);
  match o, l with
  | k :: o, v :: l ->
    let w = if k = 0 then v else { at = r; its = k } in
    let more = w :: go_north m r (ghost_ (b + 1)) o l in
    ghost_ (belows_def m r b more; is_below_def m (r + 1) b v; is_below_def m r b w; free_def m b r v.at; free_def m b r r); more
  | _ -> let l : seen list = [] in ghost_ (belows_def m r b l); l

(* {1 The best of all columns}  [its] is 0 before anything is found. *)

type best = { dist : int; row_ : int; col_ : int; its_ : int }

(* The nearer of the two in a column, and the northern one when they are equally near. *)
let[@def] nearer (r : int) (down : int) (up : seen) (low : seen) : seen =
  if up.at = -1 then low else if low.at = down then up else if r - up.at <= low.at - r then up else low

let[@def] closest_step (r : int) (c : int) (down : int) (b : int) (up : seen) (low : seen) (k : best) : best =
  let v = nearer r down up low in
  if v.at = down then k
  else
    let d = (r - v.at) * (r - v.at) + (c - b) * (c - b) in
    if k.its_ = 0 || d < k.dist || (d = k.dist && v.at < k.row_) then { dist = d; row_ = v.at; col_ = b; its_ = v.its } else k

let[@def] rec closest (r : int) (c : int) (down : int) (b : int) (up : seen list) (low : seen list) (k : best) : best =
  match up, low with u :: up, l :: low -> closest r c down (b + 1) up low (closest_step r c down b u l k) | _ -> k

let[@def] good (m : map) (r : int) (c : int) (b : int) (k : best) =
  k.its_ = 0 || (in_part m k.row_ k.col_ && own m k.row_ k.col_ = k.its_ && Bigint.equal (Bigint.of_int k.dist) (distance r c k.row_ k.col_) && k.col_ < b)
let[@def] first_so_far (m : map) (r : int) (c : int) (b : int) (p : int) (q : int) (k : best) =
  not (in_part m p q) || own m p q = 0 || b <= q || (k.its_ <> 0 && before r c k.row_ k.col_ p q)

let (exact_distance @ total) (r : index) (c : index) (a : index) (b : index) : {u : unit | Bigint.equal (Bigint.of_int ((r - a) * (r - a) + (c - b) * (c - b))) (distance r c a b)} =
  distance_def r c a b; square_def (r - a); square_def (c - b);
  let turn (x : {x : int | -2_000 <= x && x <= 2_000}) : {u : unit | Bigint.of_int (x * x) = Bigint.mul (Bigint.of_int x) (Bigint.of_int x) && 0 <= x * x && x * x <= 4_000_000} =
    squares x x; square_def x;
    if 0 <= x then Place.exact x x else begin let y = - x in Place.exact y y; let _ : {u : unit | x * x = y * y} = Signs.same x in () end in
  turn (r - a); turn (c - b)

let (nearer_right @ total) (m : part) (r : {r : int | 0 <= r && r < m.j.down}) (b : {b : int | 0 <= b && b < m.j.across}) (up : {v : seen | is_above m r b v}) (low : {v : seen | is_below m r b v}) (p : int) :
    {u : unit | let v = nearer r m.j.down up low in
      (v.at = m.j.down || (0 <= v.at && v.at < m.j.down && own m v.at b = v.its && v.its <> 0))
      && (p < 0 || m.j.down <= p || own m p b = 0
        || (v.at <> m.j.down && (let x = (if r < v.at then v.at - r else r - v.at) in let y = (if r < p then p - r else r - p) in x < y || (x = y && v.at <= p))))} =
  nearer_def r m.j.down up low; is_above_def m r b up; is_below_def m r b low;
  if 0 <= p && p < m.j.down && own m p b <> 0 then begin
    (if up.at < p && p <= r then free_at m b (up.at + 1) (r + 1) p else ());
    (if r <= p && p < low.at then free_at m b r low.at p else ()) end
  else ()

let (step_right @ total) (m : part) (r : {r : int | 0 <= r && r < m.j.down}) (c : {c : int | 0 <= c && c < m.j.across}) (b : {b : int | 0 <= b && b < m.j.across})
    (up : {v : seen | is_above m r b v}) (low : {v : seen | is_below m r b v}) (p : int) (q : int) (k : {k : best | good m r c b k && first_so_far m r c b p q k}) :
    {u : unit | let s = closest_step r c m.j.down b up low k in good m r c (b + 1) s && first_so_far m r c (b + 1) p q s} =
  let s = closest_step r c m.j.down b up low k in let v = nearer r m.j.down up low in
  closest_step_def r c m.j.down b up low k; nearer_right m r b up low p;
  good_def m r c b k; good_def m r c (b + 1) s; first_so_far_def m r c b p q k; first_so_far_def m r c (b + 1) p q s; in_part_def m p q; in_part_def m k.row_ k.col_;
  if v.at = m.j.down then ()
  else begin
    in_part_def m v.at b; exact_distance r c v.at b;
    before_def r c v.at b k.row_ k.col_; before_def r c v.at b p q; before_def r c k.row_ k.col_ p q; before_def r c k.row_ k.col_ v.at b;
    if in_part m p q then begin
      distance_def r c v.at b; distance_def r c p q; squares (r - v.at) (r - p); squares (c - b) (c - q) end else ()
  end

let rec (closest_right @ total) (m : part) (r : {r : int | 0 <= r && r < m.j.down}) (c : {c : int | 0 <= c && c < m.j.across}) (b : {b : int | 0 <= b && b <= m.j.across})
    (up : {l : seen list | aboves m r b l}) (low : {l : seen list | belows m r b l}) (p : int) (q : int) (k : {k : best | good m r c b k && first_so_far m r c b p q k}) :
    {u : unit | let s = closest r c m.j.down b up low k in good m r c m.j.across s && first_so_far m r c m.j.across p q s} =
  closest_def r c m.j.down b up low k; aboves_def m r b up; belows_def m r b low;
  match up, low with
  | u :: up, l :: low -> step_right m r c b u l p q k; closest_right m r c (b + 1) up low p q (closest_step r c m.j.down b u l k)
  | _ -> ()

let[@def] nothing (_ : unit) : best = { dist = 0; row_ = 0; col_ = 0; its_ = 0 }

(* The code of the nearest cell. *)
let (nearest_code @ total) (m : part @ ghost) (r : {r : int | 0 <= r && r < m.j.down}) (c : {c : int | 0 <= c && c < m.j.across}) (down : {d : int | d = m.j.down})
    (up : {l : seen list | aboves m r 0 l}) (low : {l : seen list | belows m r 0 l}) : {k : int | k = (match nearest m r c 0 Nowhere with Nowhere -> 0 | At n -> own m n.nr n.nc)} =
  let k = closest r c down 0 up low { dist = 0; row_ = 0; col_ = 0; its_ = 0 } in
  ghost_ (
    nothing_def (); let none = nothing () in
    let all (p : int) (q : int) : {u : unit | good m r c m.j.across k && first_so_far m r c m.j.across p q k} =
      good_def m r c 0 none; first_so_far_def m r c 0 p q none; in_part_def m p q; closest_right m r c 0 up low p q none in
    all 0 0; good_def m r c m.j.across k;
    if k.its_ = 0 then begin
      (* Then no cell has a code, not even the one that the definition finds. *)
      let n = nearest m r c 0 Nowhere in
      found_def m r c 0 0 Nowhere; least_def m r c 0 0 0 0 Nowhere; nearest_right m r c 0 0 0 Nowhere; found_def m r c m.j.down 0 n;
      match n with Nowhere -> () | At n -> all n.nr n.nc; first_so_far_def m r c m.j.across n.nr n.nc k; in_part_def m n.nr n.nc end
    else is_nearest m r c k.row_ k.col_ (fun p q -> all p q; first_so_far_def m r c m.j.across p q k; in_part_def m p q));
  k.its_
