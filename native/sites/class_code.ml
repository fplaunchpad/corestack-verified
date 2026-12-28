(* The code for the most frequent class: the known pixels as a list of codes with their weights, which is split at the middle of the range of its codes
   until each part has one code. *)
open Number_spec
open Pixel_spec
open Pixel_code
module View = Vox_string_view

type vote = { v : int; w : int }
let[@def] rec weigh (l : vote list) (c : int) : Bigint.t = match l with [] -> 0Z | x :: later -> Bigint.add (if x.v = c then Bigint.of_int x.w else 0Z) (weigh later c)
let[@def] rec between (l : vote list) (lo : int) (hi : int) : bool = match l with [] -> true | x :: later -> lo <= x.v && x.v <= hi && between later lo hi
let[@def] rec heavy (l : vote list) : bool = match l with [] -> true | x :: later -> 1 <= x.w && heavy later

(* {1 One code against another} *)

(* [c] with the sum [t] wins against the code [d]. *)
let[@def] beats (t : Bigint.t) (c : int) (u : Bigint.t) (d : int) : bool = Bigint.( < ) u t || (Bigint.equal u t && c <= d)
(* It wins against every code from [lo] to [hi]. *)
let[@def] rec none_better (l : vote list) (t : Bigint.t) (c : int) (lo : int) (hi : int) : bool =
  if -1_000_000 <= lo && lo <= hi && hi <= 1_000_000 then beats t c (weigh l hi) hi && none_better l t c lo (hi - 1) else true
[@@decreases let lo : int = lo in let hi : int = hi in if -1_000_000 <= lo && lo <= hi && hi <= 1_000_000 then hi + 1_000_001 else 0]
let rec (one_of @ total) (l : vote list) (t : Bigint.t) (c : int) (lo : {v : int | -1_000_000 <= v}) (hi : {v : int | v <= 1_000_000 && none_better l t c lo v}) (d : {d : int | lo <= d && d <= hi}) :
    {u : unit | beats t c (weigh l d) d} =
  none_better_def l t c lo hi; if d = hi then () else one_of l t c lo (hi - 1) d
[@@decreases let d : int = d in let hi : int = hi in if d <= hi && -1_000_000 <= d && hi <= 1_000_000 then hi - d else 0]

(* {1 Halves} *)

let[@def] rec low_part (l : vote list) (mid : int) (onto : vote list) : vote list = match l with [] -> onto | x :: later -> low_part later mid (if x.v <= mid then x :: onto else onto)
let[@def] rec high_part (l : vote list) (mid : int) (onto : vote list) : vote list = match l with [] -> onto | x :: later -> high_part later mid (if x.v <= mid then onto else x :: onto)
type halves = { low : vote list; high : vote list }
let rec (split @ total) (l : vote list) (mid : int) (low : vote list) (high : vote list) : {h : halves | h.low === low_part l mid low && h.high === high_part l mid high} =
  ghost_ (low_part_def l mid low; high_part_def l mid high);
  match l with [] -> { low; high } | x :: later -> if x.v <= mid then split later mid (x :: low) high else split later mid low (x :: high)
let rec (parts_weigh @ total) (l : vote list) (mid : int) (a : vote list) (b : vote list) (c : int) :
    {u : unit | weigh (low_part l mid a) c = Bigint.add (weigh a c) (if c <= mid then weigh l c else 0Z) && weigh (high_part l mid b) c = Bigint.add (weigh b c) (if c <= mid then 0Z else weigh l c)} =
  low_part_def l mid a; high_part_def l mid b; weigh_def l c;
  match l with [] -> () | x :: later -> weigh_def (x :: a) c; weigh_def (x :: b) c; if x.v <= mid then parts_weigh later mid (x :: a) b c else parts_weigh later mid a (x :: b) c
let rec (parts_between @ total) (l : vote list) (mid : int) (a : vote list) (b : vote list) (lo : int) (hi : {h : int | lo <= mid && mid < h && between l lo h && between a lo mid && between b (mid + 1) h}) :
    {u : unit | between (low_part l mid a) lo mid && between (high_part l mid b) (mid + 1) hi} =
  low_part_def l mid a; high_part_def l mid b; between_def l lo hi;
  match l with [] -> () | x :: later -> between_def (x :: a) lo mid; between_def (x :: b) (mid + 1) hi; if x.v <= mid then parts_between later mid (x :: a) b lo hi else parts_between later mid a (x :: b) lo hi

(* What wins in a half, or loses to [c] with [t], says the same of the whole list for the codes of that half. *)
let rec (low_wins @ total) (l : vote list) (mid : {m : int | -1_000_000 <= m && m <= 1_000_000}) (t : Bigint.t) (c : int) (u : Bigint.t) (d : {d : int | beats t c u d}) (lo : {v : int | -1_000_000 <= v})
    (k : {k : int | k <= mid && none_better (low_part l mid []) u d lo k}) : {r : unit | none_better l t c lo k} =
  none_better_def l t c lo k; none_better_def (low_part l mid []) u d lo k;
  if lo <= k then begin parts_weigh l mid [] [] k; weigh_def [] k; beats_def t c u d; beats_def u d (weigh l k) k; beats_def t c (weigh l k) k; low_wins l mid t c u d lo (k - 1) end else ()
[@@decreases let k : int = k in let lo : int = lo in if lo <= k && -1_000_000 <= lo && k <= 1_000_000 then k - lo + 1 else 0]
let rec (high_wins @ total) (l : vote list) (mid : {m : int | -1_000_000 <= m && m <= 1_000_000}) (t : Bigint.t) (c : int) (u : Bigint.t) (d : {d : int | beats t c u d}) (lo : {v : int | v <= mid && none_better l t c v mid})
    (k : {k : int | mid <= k && k <= 1_000_000 && none_better (high_part l mid []) u d (mid + 1) k}) : {r : unit | none_better l t c lo k} =
  none_better_def l t c lo k; none_better_def (high_part l mid []) u d (mid + 1) k;
  if mid < k then begin parts_weigh l mid [] [] k; weigh_def [] k; beats_def t c u d; beats_def u d (weigh l k) k; beats_def t c (weigh l k) k; high_wins l mid t c u d lo (k - 1) end else ()
[@@decreases let k : int = k in let m : int = mid in if m <= k && -1_000_000 <= m && k <= 1_000_000 then k - m else 0]

(* {1 The winner of a list} *)

type best = { code : int; total : Bigint.t }
let[@def] is_best (l : vote list) (lo : int) (hi : int) (r : best) : bool = lo <= r.code && r.code <= hi && r.total = weigh l r.code && none_better l r.total r.code lo hi
let rec (empty_best @ total) (lo : {v : int | -1_000_000 <= v}) (hi : {v : int | v <= 1_000_000}) : {u : unit | none_better [] 0Z lo lo hi} =
  none_better_def [] 0Z lo lo hi; weigh_def [] hi; beats_def 0Z lo 0Z hi; if lo <= hi then empty_best lo (hi - 1) else ()
[@@decreases let k : int = hi in let lo : int = lo in if lo <= k && -1_000_000 <= lo && k <= 1_000_000 then k - lo + 1 else 0]
let rec (weight_all @ total) (l : vote list) (c : {c : int | between l c c} @ ghost) (all : Bigint.t @ ghost) (sofar : {t : Bigint.t | Bigint.add t (weigh l c) = all}) : {t : Bigint.t | t = all} =
  ghost_ (weigh_def l c; between_def l c c); match l with [] -> sofar | x :: later -> weight_all later (ghost_ c) (ghost_ all) (Bigint.add sofar (Bigint.of_int x.w))
let rec (best_of @ total) (l : vote list) (lo : {v : int | -1_000_000 <= v}) (hi : {v : int | lo <= v && v <= 1_000_000 && between l lo v}) : {r : best | is_best l lo hi r} =
  match l with
  | [] -> let r = { code = lo; total = 0Z } in ghost_ (is_best_def l lo hi r; weigh_def l lo; empty_best lo hi); r
  | _ ->
    if lo = hi then begin
      let total = weight_all l (ghost_ lo) (ghost_ (weigh l lo)) 0Z in let r = { code = lo; total } in
      ghost_ (is_best_def l lo hi r; none_better_def l total lo lo lo; none_better_def l total lo lo (lo - 1); beats_def total lo total lo); r end
    else begin
      let mid = lo + Int.Refined.div (hi - lo) 2 in
      ghost_ (between_def [] lo mid; between_def [] (mid + 1) hi; parts_between l mid [] [] lo hi);
      let h = split l mid [] [] in
      let a = best_of h.low lo mid in let b = best_of h.high (mid + 1) hi in
      ghost_ (is_best_def h.low lo mid a; is_best_def h.high (mid + 1) hi b);
      let r = if Bigint.( < ) a.total b.total then b else a in
      ghost_ (beats_def r.total r.code a.total a.code; beats_def r.total r.code b.total b.code; low_wins l mid r.total r.code a.total a.code lo mid; high_wins l mid r.total r.code b.total b.code lo hi;
        parts_weigh l mid [] [] r.code; weigh_def [] r.code; is_best_def l lo hi r); r end
[@@decreases let a : int = lo in let b : int = hi in if -1_000_000 <= a && a <= b && b <= 1_000_000 then b - a else 0]

(* {1 The pixels of a map} *)

let[@def] coded (m : map) : bool = 0 <= m.n && m.n <= 1_000_000_000 && -1_000_000 <= m.low && m.high <= 1_000_000
(* The known pixels from [i] on. *)
let[@def] rec votes (b : bytes) (m : map) (i : int) : vote list =
  if 0 <= i && i < m.n then (let v = seen b m i in let later = votes b m (i + 1) in if v = missing then later else { v; w = weight b m i } :: later) else []
[@@decreases let i : int = i in let n : int = m.n in if 0 <= i && i < n then n - i else 0]
let rec (votes_weigh @ total) (b : bytes) (m : map) (i : int) (c : {c : int | c <> missing}) : {u : unit | weigh (votes b m i) c = sum b m (Of_code c) i} =
  votes_def b m i; sum_def b m (Of_code c) i; weigh_def (votes b m i) c; if 0 <= i && i < m.n then begin term_of_def b m (Of_code c) i; votes_weigh b m (i + 1) c end else ()
[@@decreases let i : int = i in let n : int = m.n in if 0 <= i && i < n then n - i else 0]
let rec (votes_none @ total) (b : bytes) (m : map) (i : int) : {u : unit | Bigint.( <= ) 0Z (sum b m Pixels i) && (sum b m Pixels i = 0Z) = (match votes b m i with [] -> true | _ -> false)} =
  votes_def b m i; sum_def b m Pixels i; if 0 <= i && i < m.n then begin term_of_def b m Pixels i; votes_none b m (i + 1) end else ()
[@@decreases let i : int = i in let n : int = m.n in if 0 <= i && i < n then n - i else 0]

(* The list, the range of its codes, and whether all weights are 1 or more. *)
type heap = { l : vote list; lo : int; hi : int; good : bool }
let[@def] is_heap (b : bytes) (m : map) (i : int) (h : heap) : bool @ ghost = ghost_ (
  h.l === votes b m i && (not h.good || heavy h.l) && -1_000_000 <= h.lo && h.lo <= 1_000_000 && -1_000_000 <= h.hi && h.hi <= 1_000_000 && (match h.l with [] -> true | _ -> h.lo <= h.hi && between h.l h.lo h.hi))
let rec (wider @ total) (l : vote list) (lo : int) (hi : {h : int | between l lo h}) (a : {a : int | a <= lo}) (z : {z : int | hi <= z}) : {u : unit | between l a z} =
  between_def l lo hi; between_def l a z; match l with [] -> () | _ :: later -> wider later lo hi a z
let rec (gather @ total) (s : string) (m : {m : map | coded m}) (i : {i : int | 0 <= i && i <= m.n}) (h : {h : heap | is_heap (View.contents s) m i h}) : {h : heap | is_heap (View.contents s) m 0 h} =
  if i = 0 then h
  else begin
    let j = i - 1 in let v = seen_of s m j in let b = ghost_ (View.contents s) in
    ghost_ (is_heap_def b m i h; votes_def b m j; seen_def b m j; coded_def m);
    if v = missing then begin ghost_ (is_heap_def b m j h); gather s m j h end
    else begin
      let w = weight_of s m j in let none = match h.l with [] -> true | _ -> false in
      let lo = if none || v < h.lo then v else h.lo in let hi = if none || h.hi < v then v else h.hi in
      let g = { l = { v; w } :: h.l; lo; hi; good = h.good && 1 <= w } in
      ghost_ (is_heap_def b m j g; heavy_def g.l; between_def g.l lo hi; between_def h.l lo hi; if none then () else wider h.l h.lo h.hi lo hi);
      gather s m j g end end
[@@decreases let i : int = i in if 0 < i then i else 0]

(* The codes beyond the range have no weight, and what wins has some. *)
let rec (beyond @ total) (l : vote list) (lo : int) (hi : {h : int | between l lo h}) (c : {c : int | c < lo || hi < c}) : {u : unit | weigh l c = 0Z} =
  between_def l lo hi; weigh_def l c; match l with [] -> () | _ :: later -> beyond later lo hi c
let rec (light @ total) (l : {l : vote list | heavy l}) (c : int) : {u : unit | Bigint.( <= ) 0Z (weigh l c)} = heavy_def l; weigh_def l c; match l with [] -> () | _ :: later -> light later c
let (first_weighs @ total) (l : {l : vote list | heavy l}) : {u : unit | match l with [] -> true | x :: _ -> Bigint.( < ) 0Z (weigh l x.v)} =
  heavy_def l; match l with [] -> () | x :: later -> weigh_def l x.v; light later x.v

(* {1 The winner of the definition} *)

let rec (heaviest_wins @ total) (b : bytes) (m : map) (k : {k : int | -1_000_000 <= k && k <= 1_000_000}) (d : {d : int | -1_000_000 <= d && d <= k}) :
    {u : unit | let c = heaviest b m k in -1_000_000 <= c && c <= k && beats (sum b m (Of_code c) 0) c (sum b m (Of_code d) 0) d} =
  let c = heaviest b m k in heaviest_def b m k; beats_def (sum b m (Of_code c) 0) c (sum b m (Of_code d) 0) d;
  if -1_000_000 < k then begin
    let e = heaviest b m (k - 1) in heaviest_wins b m (k - 1) (-1_000_000);
    if d = k then () else begin heaviest_wins b m (k - 1) d; beats_def (sum b m (Of_code e) 0) e (sum b m (Of_code d) 0) d end end
  else ()
[@@decreases let k : int = k in if -1_000_000 < k && k <= 1_000_000 then k + 1_000_000 else 0]

let (winner_of @ total) (s : string) (m : {m : map | coded m}) : {c : int | c = winner (View.contents s) m} =
  let b = ghost_ (View.contents s) in
  let none = { l = []; lo = 0; hi = 0; good = true } in
  ghost_ (coded_def m; is_heap_def b m m.n none; votes_def b m m.n; heavy_def []; winner_def b m; known_def b m; votes_none b m 0);
  let h = gather s m m.n none in
  ghost_ (is_heap_def b m 0 h);
  match h.l with
  | [] -> missing
  | x :: _ ->
    let lo = if h.good then h.lo else -1_000_000 in let hi = if h.good then h.hi else 1_000_000 in
    ghost_ (wider h.l h.lo h.hi lo hi);
    let r = best_of h.l lo hi in
    ghost_ (
      is_best_def h.l lo hi r; let c = heaviest b m 1_000_000 in
      heaviest_wins b m 1_000_000 r.code; votes_weigh b m 0 r.code; votes_weigh b m 0 c; beats_def (sum b m (Of_code c) 0) c (sum b m (Of_code r.code) 0) r.code;
      if lo <= c && c <= hi then begin one_of h.l r.total r.code lo hi c; beats_def r.total r.code (weigh h.l c) c end
      else begin beyond h.l lo hi c; first_weighs h.l; between_def h.l lo hi; one_of h.l r.total r.code lo hi x.v; beats_def r.total r.code (weigh h.l x.v) x.v end);
    r.code
