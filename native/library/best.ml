(* The best place by a score, with a stated tie.

   Places are numbered from 0. A score is a function of the place, so it can be read from
   an array or computed. A place whose score is missing takes no part. *)
open Values

(* {1 Specification} *)

(* Of places with the same score, [First] takes the first one. [Smallest_key] takes the one
   with the smallest key, and of those with the same key the first. *)
type tie = First | Smallest_key

(* [largest]: the largest score is the best one. Otherwise the smallest is. *)
type rule = { largest : bool; tie : tie; range : range }

(* Place [i] is strictly better than place [k]. *)
let[@def] better (u : rule) (score : (int -> int) @ total) (key : (int -> int) @ total) (i : int) (k : int) =
  if score i = score k then
    (match u.tie with First -> i < k | Smallest_key -> key i < key k || (key i = key k && i < k))
  else if u.largest then score k < score i
  else score i < score k

(* The best of the first [n] places, or -1 when none has a score. *)
let[@def] rec best (u : rule) (score : (int -> int) @ total) (key : (int -> int) @ total) (n : int) =
  if 0 < n then
    let b : int = best u score key (n - 1) in
    if not (present u.range (score (n - 1))) then b
    else if b < 0 || better u score key (n - 1) b then n - 1
    else b
  else -1
[@@decreases let n : int = n in if 0 < n then n else 0]

(* {1 Laws} *)

type natural = {n : int | 0 <= n}

let rec (best_range @ total) (u : rule) (score : (int -> int) @ total) (key : (int -> int) @ total)
    (n : natural) :
    {t : unit | -1 <= best u score key n && best u score key n < n
      && (best u score key n < 0 || present u.range (score (best u score key n)))} =
  best_def u score key n;
  if n = 0 then () else best_range u score key (n - 1)
[@@decreases let n : int = n in n]

(* No place with a score is better than the best one. As two different places are never
   equally good, this fixes the answer. *)
let rec (none_better @ total) (u : rule) (score : (int -> int) @ total) (key : (int -> int) @ total)
    (n : natural) (i : {i : int | 0 <= i && i < n && present u.range (score i)}) :
    {t : unit | 0 <= best u score key n && not (better u score key i (best u score key n))} =
  best_def u score key n; best_range u score key (n - 1);
  let b : {b : int | b = best u score key (n - 1)} = best u score key (n - 1) in
  better_def u score key (n - 1) b; better_def u score key i b;
  better_def u score key i (n - 1);
  if i = n - 1 then better_def u score key i i
  else none_better u score key (n - 1) i
[@@decreases let n : int = n in n]

(* What the rule means for the best place [b] and any place [i] with a score: the score of [b]
   is at least as good, and when it is the same, [b] comes first or has the smaller key. *)
let (best_means @ total) (u : rule) (score : (int -> int) @ total) (key : (int -> int) @ total)
    (n : natural) (i : {i : int | 0 <= i && i < n && present u.range (score i)})
    (b : {b : int | b = best u score key n}) :
    {t : unit | (if u.largest then score i <= score b else score b <= score i)
      && (score i <> score b
        || (match u.tie with
          | First -> b <= i
          | Smallest_key -> key b < key i || (key b = key i && b <= i)))} =
  none_better u score key n i; better_def u score key i b

let (one_is_better @ total) (u : rule) (score : (int -> int) @ total) (key : (int -> int) @ total)
    (i : int) (k : {k : int | k <> i}) :
    {t : unit | better u score key i k <> better u score key k i} =
  better_def u score key i k; better_def u score key k i

(* Equal scores and keys give the same best place. *)
let rec (same_best @ total) (u : rule) (score : (int -> int) @ total) (key : (int -> int) @ total)
    (score' : (int -> int) @ total) (key' : (int -> int) @ total)
    (n : natural)
    (same : ((i : {i : int | 0 <= i && i < n}) -> {t : unit | score i = score' i && key i = key' i}) @ total) :
    {t : unit | best u score key n = best u score' key' n} =
  best_def u score key n; best_def u score' key' n;
  if n = 0 then () else begin
    let m : {m : natural | m = n - 1} = n - 1 in
    let (fewer @ total) (i : {i : int | 0 <= i && i < m}) :
        {t : unit | score i = score' i && key i = key' i} = same i in
    same_best u score key score' key' m fewer;
    same (n - 1);
    best_range u score key (n - 1);
    let b : {b : int | b = best u score key (n - 1)} = best u score key (n - 1) in
    better_def u score key (n - 1) b; better_def u score' key' (n - 1) b;
    if 0 <= b then same b else ()
  end
[@@decreases let n : int = n in n]

(* {1 Code} *)

(* [f] and [g] compute the score and the key: they can be faster than the definitions. [x] and
   [y] are the scores of the places [i] and [k]. *)
let[@inline] (is_better @ total) (u : rule) (score : (int -> int) @ total) (key : (int -> int) @ total)
    (g : ((i : int) -> {v : int | v = key i}) @ total) (i : int) (k : int)
    (x : {x : int | x = score i}) (y : {y : int | y = score k}) : {b : bool | b = better u score key i k} =
  ghost_ (better_def u score key i k);
  if x = y then
    (match u.tie with
     | First -> i < k
     | Smallest_key -> let p = g i in let q = g k in p < q || (p = q && i < k))
  else if u.largest then y < x
  else x < y

(* [b] is the best of the first [i] places, and [y] its score. The score of each place is
   computed once, and a key only when two scores are equal. *)
let rec (search @ total) (u : rule) (score : (int -> int) @ total) (key : (int -> int) @ total)
    (f : ((i : int) -> {v : int | v = score i}) @ total) (g : ((i : int) -> {v : int | v = key i}) @ total)
    (n : natural) (i : {i : int | 0 <= i && i <= n}) (b : {b : int | b = best u score key i})
    (y : {y : int | b < 0 || y = score b}) : {b : int | b = best u score key n} =
  if i = n then b
  else begin
    ghost_ (best_def u score key (i + 1));
    let x = f i in
    if is_present u.range x && (b < 0 || is_better u score key g i b x y)
    then search u score key f g n (i + 1) i x
    else search u score key f g n (i + 1) b y
  end
[@@decreases let n : int = n in let i : int = i in n - i]

let (best_by @ total) (u : rule) (score : (int -> int) @ total) (key : (int -> int) @ total)
    (f : ((i : int) -> {v : int | v = score i}) @ total) (g : ((i : int) -> {v : int | v = key i}) @ total)
    (n : natural) : {b : int | b = best u score key n} =
  ghost_ (best_def u score key 0);
  search u score key f g n 0 (-1) 0

(* The score and the key are computed by running their definitions. *)
let (best_of @ total) (u : rule) (score : (int -> int) @ total) (key : (int -> int) @ total)
    (n : natural) : {b : int | b = best u score key n} =
  let (f @ total) (i : int) : {v : int | v = score i} = score i in
  let (g @ total) (i : int) : {v : int | v = key i} = key i in
  best_by u score key f g n

(* {1 Scores and keys in arrays} *)

(* The scores of the array [a] and the keys of the array [k]. The code asks for a key for each
   score. In the definition a key that is not there is 0. With the tie [First] keys are not
   read, and [a] itself can be given for them. *)
let[@def] best_in (u : rule) (a : int iarray @ total) (k : int iarray @ total) =
  best u (item a) (item k) (Iarray.length a)

let (best_in_of @ total) (u : rule) (a : int iarray) (k : {k : int iarray | Iarray.length k = Iarray.length a}) :
    {b : int | b = best_in u a k} =
  ghost_ (best_in_def u a k);
  let score = item a in
  let key = item k in
  best_of u score key (Iarray.length a)
