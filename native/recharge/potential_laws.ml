(* Section 5: what potential_spec.ml gives out is right by potential_plain.ml, the program gives out just that, and the second statement allows
   one answer only. *)
open Bigint
open Text_spec
open Bytes_spec
open Bytes_laws
open Potential_spec
module B = Bytes_plain
module P = Potential_plain
module View = Vox_string_view

type near = {n : int | Stdlib.( <= ) 0 n && Stdlib.( <= ) n 1_000_000_000}

(* {1 The numbers of the file} *)

(* The count fits, as in a file that is not refused for its length. *)
let[@def] is_sized (b : characters) : bool = Stdlib.( <= ) 0 (count b) && Stdlib.( <= ) (count b) 1_000_000_000 && of_int (count b) = P.pixels b
let (pixel_is @ total) (b : characters) (i : near) :
    {u : unit | let p = of_int i in density b i = P.density b p && octet b (Stdlib.( + ) (spot i) 8) === P.region b p && is_byte (P.region b p) && in_area b i === (P.region b p === 1) && lineament b i === P.fracture b p && is_byte (P.fracture b p) && rock b i === P.rock b p && is_byte (P.rock b p)} =
  let p = of_int i in let k = spot i in spot_def i;
  word_is b k; byte_is b (Stdlib.( + ) k 8); byte_is b (Stdlib.( + ) k 9); byte_is b (Stdlib.( + ) k 10);
  density_def b i; in_area_def b i; lineament_def b i; rock_def b i; P.density_def b p; P.region_def b p; P.fracture_def b p; P.rock_def b p; P.mark_def b p 1Z; P.mark_def b p 2Z; P.mark_def b p 3Z
let (missing_is @ total) (v : t) : {u : unit | is_missing v === B.gone v && far v === P.far v} = is_missing_def v; far_def v

(* {1 Refusals} *)

let rec (marks_are @ total) (b : {b : characters | is_sized b}) (i : {i : near | Stdlib.( <= ) i (count b)}) : {u : unit | P.some_mark b (of_int i) === not (all_marks b i)} =
  is_sized_def b; P.some_mark_def b (of_int i); all_marks_def b i;
  if Stdlib.( < ) i (count b) then begin pixel_is b i; marks_right_def b i; marks_are b (Stdlib.( + ) i 1) end else ()
[@@decreases let i : int = i in Stdlib.( - ) 1_000_000_000 i]
let rec (nears_are @ total) (b : {b : characters | is_sized b}) (i : {i : near | Stdlib.( <= ) i (count b)}) : {u : unit | P.some_far b (of_int i) === not (all_near b i)} =
  is_sized_def b; P.some_far_def b (of_int i); all_near_def b i;
  if Stdlib.( < ) i (count b) then begin pixel_is b i; missing_is (density b i); nears_are b (Stdlib.( + ) i 1) end else ()
[@@decreases let i : int = i in Stdlib.( - ) 1_000_000_000 i]
let (sized @ total) (b : {b : characters | 0Z <= word b 24 && word b 24 <= 1_000_000_000Z}) : {u : unit | is_sized b} = is_sized_def b; count_def b; whole_def (word b 24); word_is b 24; P.pixels_def b
let (refused_told @ total) (b : characters) : {u : unit | let why = of_int (refusal b) in if why = 0Z then P.is_accepted b && is_sized b else P.is_refused b why} =
  let why = of_int (refusal b) in
  refusal_def b; is_own_def b; P.is_given_def b; P.is_accepted_def b; P.is_refused_def b why; P.before_def why; P.none_to_def b (P.before why); P.none_to_def b 54Z;
  P.wrong_def b 1Z; P.wrong_def b 51Z; P.wrong_def b 2Z; P.wrong_def b 52Z; P.wrong_def b 53Z; P.wrong_def b 54Z; B.length_def b;
  word_is b 0; word_is b 8; word_is b 16; word_is b 24; P.pixels_def b; missing_is (word b 8); missing_is (word b 16);
  if 0Z <= word b 24 && word b 24 <= 1_000_000_000Z then begin sized b; is_sized_def b; spot_def (count b); marks_are b 0; nears_are b 0 end else ()

(* {1 The limits} *)

let[@def] range_of (l : limits) : P.range = match l with Without -> P.Without | Between (lo, hi) -> P.Between (lo, hi)
let (counts_is @ total) (b : characters) (i : near) : {u : unit | sets b i === P.counts b (of_int i)} = pixel_is b i; sets_def b i; P.counts_def b (of_int i); missing_is (density b i)
(* The limits of the pixels in front of [i] hold for these, and are the limits of all when they hold for the others too. *)
let[@def transparent] inner (l : limits) (lo : t) (hi : t) : bool = match l with Without -> true | Between (a, z) -> lo <= a && z <= hi
let rec (own_in @ total) (b : {b : characters | is_sized b}) (i : {i : near | Stdlib.( <= ) i (count b)}) (lo : t) (hi : t) (u : {u : unit | inner (own_limits b i) lo hi && P.all_in b (of_int i) lo hi}) : {u : unit | P.all_in b 0Z lo hi} =
  if Stdlib.( = ) i 0 then () else begin
    let k = Stdlib.( - ) i 1 in is_sized_def b; own_limits_def b i; counts_is b k; pixel_is b k; P.all_in_def b (of_int k) lo hi; wider_def (density b k) (own_limits b k); own_in b k lo hi () end
[@@decreases let i : int = i in i]
let rec (own_none @ total) (b : {b : characters | is_sized b}) (i : {i : near | Stdlib.( <= ) i (count b)}) (u : {u : unit | own_limits b i === Without && P.none_counts b (of_int i)}) : {u : unit | P.none_counts b 0Z} =
  if Stdlib.( = ) i 0 then () else begin
    let k = Stdlib.( - ) i 1 in is_sized_def b; own_limits_def b i; counts_is b k; P.none_counts_def b (of_int k); wider_def (density b k) (own_limits b k); own_none b k () end
[@@decreases let i : int = i in i]
let rec (own_some @ total) (b : {b : characters | is_sized b}) (i : {i : near | Stdlib.( <= ) i (count b)}) (v : t) (u : {u : unit | P.some_is b (of_int i) v || (match own_limits b i with Without -> false | Between (lo, hi) -> v = lo || v = hi)}) : {u : unit | P.some_is b 0Z v} =
  if Stdlib.( = ) i 0 then own_limits_def b 0 else begin
    let k = Stdlib.( - ) i 1 in is_sized_def b; own_limits_def b i; counts_is b k; pixel_is b k; P.some_is_def b (of_int k) v; wider_def (density b k) (own_limits b k); own_some b k v () end
[@@decreases let i : int = i in i]
let rec (own_order @ total) (b : characters) (i : {i : int | Stdlib.( <= ) 0 i}) : {u : unit | match own_limits b i with Without -> true | Between (lo, hi) -> lo <= hi} =
  own_limits_def b i; if Stdlib.( = ) i 0 then () else begin let k = Stdlib.( - ) i 1 in wider_def (density b k) (own_limits b k); own_order b k end
[@@decreases let i : int = i in i]
let (limits_told @ total) (b : {b : characters | refusal b === 0}) : {u : unit | P.limits_right b (range_of (limits_of b)) && is_sized b && (match limits_of b with Without -> true | Between (lo, hi) -> lo <= hi)} =
  refused_told b; is_sized_def b; let n = count b in let l = limits_of b in limits_of_def b; refusal_def b; is_own_def b; P.is_given_def b; word_is b 0; word_is b 8; word_is b 16; range_of_def l; P.limits_right_def b (range_of l);
  own_order b n;
  if is_own b then begin
    match l with
    | Without -> P.none_counts_def b (of_int n); own_none b n ()
    | Between (lo, hi) -> P.all_in_def b (of_int n) lo hi; own_in b n lo hi (); own_some b n lo (); own_some b n hi () end
  else ()

(* {1 The potential} *)

let (score_is @ total) (lo : t) (hi : {hi : t | lo <= hi}) (d : t) (k : int) : {u : unit | P.has_score lo hi d k === (k === score lo hi d)} = score_def lo hi d; P.has_score_def lo hi d k
let (level_is @ total) (k : {k : int | Stdlib.( <= ) 1 k && Stdlib.( <= ) k 3}) (r : {r : int | Stdlib.( <= ) 1 r && Stdlib.( <= ) r 3}) : {u : unit | P.level k r === (let p = product k r in if Stdlib.( <= ) p 2 then 1 else if Stdlib.( <= ) p 4 then 2 else 3)} =
  P.level_def k r; product_def k r
let (pixel_told @ total) (b : {b : characters | refusal b === 0}) (i : {i : near | Stdlib.( < ) i (count b)}) : {u : unit | P.pixel_right b (range_of (limits_of b)) (of_int i) (potential b (limits_of b) i)} =
  let l = limits_of b in let p = of_int i in
  limits_told b; is_sized_def b; pixel_is b i; missing_is (density b i); potential_def b l i; P.pixel_right_def b (range_of l) p (potential b l i); range_of_def l; P.limits_right_def b (range_of l);
  refusal_def b; marks_are b 0; let rec (at @ total) (k : {k : near | Stdlib.( <= ) k i && all_marks b k}) : {u : unit | marks_right b i} = all_marks_def b k; if Stdlib.( = ) k i then () else at (Stdlib.( + ) k 1) [@@decreases let k : int = k in Stdlib.( - ) i k] in at 0; marks_right_def b i;
  match l with
  | Without -> P.none_counts_def b p; counts_is b i; sets_def b i;
    let rec (none_at @ total) (k : {k : t | 0Z <= k && k <= p && P.none_counts b k}) : {u : unit | not (P.counts b p)} = P.none_counts_def b k; if k = p then () else none_at (k + 1Z) [@@decreases p - k] in if P.is_given b then () else none_at 0Z
  | Between (lo, hi) ->
    let d = density b i in let r = rock b i in score_is lo hi d 1; score_is lo hi d 2; score_is lo hi d 3; score_def lo hi d;
    if Stdlib.( <= ) 1 r then level_is (score lo hi d) r else ()
let rec (all_told @ total) (b : {b : characters | refusal b === 0}) (i : {i : near | Stdlib.( <= ) i (count b)}) : {u : unit | P.all_right b (range_of (limits_of b)) (of_int i) (potentials b (limits_of b) i)} =
  let l = limits_of b in refused_told b; is_sized_def b; potentials_def b l i; P.all_right_def b (range_of l) (of_int i) (potentials b l i);
  if Stdlib.( < ) i (count b) then begin pixel_told b i; all_told b (Stdlib.( + ) i 1) end else ()
[@@decreases let i : int = i in Stdlib.( - ) 1_000_000_000 i]

let[@def] told_of (r : result) : P.told = match r with Refused why -> P.No why | Given (l, out) -> P.Yes (range_of l, out)
let (result_told @ total) (b : characters) : {u : unit | P.right b (told_of (result b))} =
  result_def b; told_of_def (result b); P.right_def b (told_of (result b)); refused_told b;
  if Stdlib.( <> ) (refusal b) 0 then () else begin limits_told b; is_sized_def b; all_told b 0 end

(* {1 The program}  It is asked for one pixel after the other until there is none, as run.ml does. *)

let rec (asked @ total) (s : Potential.accepted) (j : {j : Potential.job | Potential.is_job (View.contents s) j}) (q : {q : Potential.spot | Potential.is_spot (View.contents s) q.Potential.i} @ unique) :
    {r : text | r === potentials (View.contents s) (limits_of (View.contents s)) q.Potential.i} =
  ghost_ (Potential.is_job_def (View.contents s) j; Potential.is_whole_def (View.contents s) j.Potential.n);
  match Potential.next s j q with Potential.Done -> [] | Potential.One (v, later) -> let more = asked s j later in v :: more
[@@decreases Stdlib.( - ) 1_000_000_000 q.Potential.i]
(* What the program gives out, with the limits that it took. *)
let (everything @ total) (s : string) : {r : P.told | P.right (View.contents s) r && r === told_of (result (View.contents s))} =
  let b = ghost_ (View.contents s) in
  ghost_ (result_told b; result_def b; told_of_def (result b));
  match Potential.judge s with
  | Potential.Bad why -> P.No why
  | Potential.Good n ->
    let j = Potential.job_of s n in let f = j.Potential.limits in
    ghost_ (Potential.is_job_def b j; Potential.is_found_def f (limits_of b); range_of_def (limits_of b));
    P.Yes ((if f.Potential.any then P.Between (of_int f.Potential.lo, of_int f.Potential.hi) else P.Without), asked s j (Potential.origin s j))

(* {1 One answer} *)

let rec (in_at @ total) (b : B.file) (p : t) (lo : t) (hi : t) (v : {v : t | P.all_in b p lo hi && P.some_is b p v}) : {u : unit | lo <= v && v <= hi} =
  P.all_in_def b p lo hi; P.some_is_def b p v; if P.counts b p && P.density b p = v then () else if p < P.pixels b then in_at b (p + 1Z) lo hi v else ()
[@@decreases if p < P.pixels b then P.pixels b - p else 0Z]
let rec (none_in @ total) (b : B.file) (p : t) (v : {v : t | P.none_counts b p}) : {u : unit | not (P.some_is b p v)} =
  P.none_counts_def b p; P.some_is_def b p v; if p < P.pixels b then none_in b (p + 1Z) v else ()
[@@decreases if p < P.pixels b then P.pixels b - p else 0Z]
let (one_range @ total) (b : B.file) (r : {r : P.range | P.limits_right b r}) (q : {q : P.range | P.limits_right b q}) : {u : unit | r === q} =
  P.limits_right_def b r; P.limits_right_def b q;
  if P.is_given b then () else match r, q with
    | P.Between (lo, hi), P.Between (a, z) -> in_at b 0Z lo hi a; in_at b 0Z lo hi z; in_at b 0Z a z lo; in_at b 0Z a z hi
    | P.Between (lo, _), P.Without | P.Without, P.Between (lo, _) -> none_in b 0Z lo
    | P.Without, P.Without -> ()
let (one_pixel @ total) (b : B.file) (r : P.range) (p : t) (v : {v : int | P.pixel_right b r p v}) (w : {w : int | P.pixel_right b r p w}) : {u : unit | v === w} =
  P.pixel_right_def b r p v; P.pixel_right_def b r p w; match r with P.Without -> () | P.Between (lo, hi) -> let d = P.density b p in P.has_score_def lo hi d 1; P.has_score_def lo hi d 2; P.has_score_def lo hi d 3
let rec (one_list @ total) (b : B.file) (r : P.range) (p : t) (x : {x : int list | P.all_right b r p x}) (y : {y : int list | P.all_right b r p y}) : {u : unit | x === y} =
  P.all_right_def b r p x; P.all_right_def b r p y; match x, y with v :: x, w :: y -> one_pixel b r p v w; one_list b r (p + 1Z) x y | _ -> ()
let (only_one @ total) (b : B.file) (x : {x : P.told | P.right b x}) (y : {y : P.told | P.right b y}) : {u : unit | x === y} =
  P.right_def b x; P.right_def b y; P.is_accepted_def b; P.none_to_def b 54Z;
  let no (v : int) : {u : unit | P.is_refused b (of_int v) === (P.wrong b (of_int v) && P.none_to b (P.before (of_int v)))} = P.is_refused_def b (of_int v) in
  let why (v : {v : int | P.is_refused b (of_int v)}) : {u : unit | let w = of_int v in (w = 1Z || w = 51Z || w = 2Z || w = 52Z || w = 53Z || w = 54Z) && P.wrong b w
      && (w = 1Z || not (P.wrong b 1Z)) && (w = 1Z || w = 51Z || not (P.wrong b 51Z)) && (w = 1Z || w = 51Z || w = 2Z || not (P.wrong b 2Z))
      && (w = 1Z || w = 51Z || w = 2Z || w = 52Z || not (P.wrong b 52Z)) && (w = 1Z || w = 51Z || w = 2Z || w = 52Z || w = 53Z || not (P.wrong b 53Z))} =
    let w = of_int v in no v; P.wrong_def b w; P.before_def w; P.none_to_def b (P.before w) in
  match x, y with
  | P.No v, P.No w -> why v; why w
  | P.Yes (r, x), P.Yes (q, y) -> one_range b r q; one_list b r 0Z x y
  | P.No v, P.Yes _ | P.Yes _, P.No v -> why v
