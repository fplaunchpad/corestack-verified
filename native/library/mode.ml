(* The most frequent code of an array, with a stated tie.

   The caller lists the codes in an order. Only listed codes count. Of codes that are
   equally frequent, the one that comes first in the list is chosen. So the list says two
   things: how a tie ends, and whether missing values count. A code for missing data that is
   not in the list is skipped, and one that is in the list counts like any other. There is no
   range here: every number is a code. *)
open Values

(* {1 Specification} *)

(* How many of the first [n] places hold code [c]. *)
let[@def] rec votes (a : int iarray) (c : int) (n : int) =
  if 0 < n then votes a c (n - 1) + (if item a (n - 1) = c then 1 else 0) else 0
[@@decreases let n : int = n in if 0 < n then n else 0]

(* The votes for the code at place [k] of the list. *)
let[@def] votes_for (a : int iarray @ total) (order : int iarray @ total) (k : int) = votes a (item order k) (Iarray.length a)

(* More votes are better, a code without votes takes no part, and the first in the list
   wins a tie. *)
let[@def] rule (u : unit) =
  { Best.largest = true; tie = Best.First; range = { low = 1; high = 4_611_686_018_427_387_903 } }

let[@def] no_key (k : int) = 0

(* The place of the winner in the list, or -1 when no listed code occurs. *)
let[@def] winner (a : int iarray @ total) (order : int iarray @ total) (k : int) =
  Best.best (rule ()) (votes_for a order) no_key k

let[@def] mode (a : int iarray) (order : int iarray) (missing : int) =
  let w : int = winner a order (Iarray.length order) in
  if w < 0 then missing else item order w

(* Code [c] is among the first [k] of the list. *)
let[@def] rec listed (order : int iarray) (c : int) (k : int) =
  if 0 < k then item order (k - 1) = c || listed order c (k - 1) else false
[@@decreases let k : int = k in if 0 < k then k else 0]

(* {1 Laws} *)

type natural = {n : int | 0 <= n}

let rec (votes_range @ total) (a : int iarray) (c : int) (n : natural) :
    {u : unit | 0 <= votes a c n && votes a c n <= n} =
  votes_def a c n;
  if n = 0 then () else votes_range a c (n - 1)
[@@decreases let n : int = n in n]

let rec (votes_at @ total) (a : int iarray) (i : {i : int | 0 <= i}) (n : {n : natural | i < n}) :
    {u : unit | 0 < votes a (item a i) n} =
  votes_def a (item a i) n; votes_range a (item a i) (n - 1);
  if i = n - 1 then () else votes_at a i (n - 1)
[@@decreases let n : int = n in n]

let (winner_range @ total) (a : int iarray) (order : int iarray) (k : natural) :
    {u : unit | -1 <= winner a order k && winner a order k < k
      && (winner a order k = -1 || 0 < votes_for a order (winner a order k))} =
  let score = votes_for a order in
  winner_def a order k; rule_def ();
  Best.best_range (rule ()) score no_key k;
  present_def (rule ()).range (votes_for a order (winner a order k))

(* No listed code is more frequent than the winner, and none that comes before it in the
   list is as frequent. *)
let (most_frequent @ total) (a : int iarray) (order : int iarray) (missing : int)
    (k : {k : int | 0 <= k && k < Iarray.length order && 0 < votes_for a order k}) :
    {u : unit | 0 <= winner a order (Iarray.length order)
      && votes_for a order k <= votes_for a order (winner a order (Iarray.length order))
      && (k >= winner a order (Iarray.length order)
        || votes_for a order k < votes_for a order (winner a order (Iarray.length order)))} =
  let score = votes_for a order in
  let n = Iarray.length order in
  winner_def a order n; rule_def ();
  votes_for_def a order k; votes_range a (item order k) (Iarray.length a);
  present_def (rule ()).range (votes_for a order k);
  Best.none_better (rule ()) score no_key n k;
  Best.better_def (rule ()) score no_key k (winner a order n)

(* A code with votes is in the array: here is a place that holds it. *)
let rec (found @ total) (a : int iarray) (c : int) (n : {n : natural | 0 < votes a c n}) :
    {i : int | 0 <= i && i < n && item a i = c} =
  votes_def a c n;
  if n = 0 then 0
  else if item a (n - 1) = c then n - 1
  else found a c (n - 1)
[@@decreases let n : int = n in n]

(* A place that holds the result, or -1 when there is no winner. *)
let (occurs @ total) (a : int iarray) (order : int iarray) (missing : int) :
    {i : int | (i = -1 && winner a order (Iarray.length order) < 0 && mode a order missing = missing)
      || (0 <= i && i < Iarray.length a && item a i = mode a order missing)} =
  let w : {w : int | w = winner a order (Iarray.length order)} = winner a order (Iarray.length order) in
  mode_def a order missing; winner_range a order (Iarray.length order);
  if w < 0 then -1
  else begin votes_for_def a order w; found a (item order w) (Iarray.length a) end

(* Two different codes share the places. *)
let rec (apart @ total) (a : int iarray) (c : int) (d : {d : int | d <> c}) (n : natural) :
    {u : unit | votes a c n + votes a d n <= n} =
  votes_def a c n; votes_def a d n;
  votes_range a c n; votes_range a d n;
  if n = 0 then () else begin
    votes_range a c (n - 1); votes_range a d (n - 1); apart a c d (n - 1)
  end
[@@decreases let n : int = n in n]

(* There is no winner only when no listed code occurs. *)
let (no_winner @ total) (a : int iarray) (order : int iarray)
    (k : {k : int | 0 <= k && k < Iarray.length order && winner a order (Iarray.length order) < 0}) :
    {u : unit | votes_for a order k = 0} =
  votes_for_def a order k; votes_range a (item order k) (Iarray.length a);
  if 0 < votes_for a order k then most_frequent a order 0 k else ()

let rec (on_the_list @ total) (order : int iarray) (n : natural) (k : {k : int | 0 <= k && k < n}) :
    {u : unit | listed order (item order k) n} =
  listed_def order (item order k) n;
  if k = n - 1 then () else on_the_list order (n - 1) k
[@@decreases let n : int = n in n]

(* When the list does not hold the number [missing], the result is [missing] exactly when no
   listed code occurs. When the list does hold it, the result can also be a real answer. *)
let (missing_shows @ total) (a : int iarray) (order : int iarray)
    (missing : {m : int | not (listed order m (Iarray.length order))}) :
    {u : unit | (mode a order missing = missing) = (winner a order (Iarray.length order) < 0)} =
  let n = Iarray.length order in
  let w : {w : int | w = winner a order n} = winner a order n in
  mode_def a order missing; winner_range a order n;
  if 0 <= w then on_the_list order n w else ()

(* A code held by more than half of the places is the result, in whatever order the codes
   are listed. *)
let (majority @ total) (a : int iarray) (order : int iarray) (missing : int)
    (k : {k : int | 0 <= k && k < Iarray.length order
      && Iarray.length a < 2 * votes_for a order k}) :
    {u : unit | mode a order missing = item order k} =
  let n = Iarray.length a in
  let w : {w : int | w = winner a order (Iarray.length order)} = winner a order (Iarray.length order) in
  mode_def a order missing; votes_for_def a order k; votes_for_def a order w;
  votes_range a (item order k) n; votes_range a (item order w) n;
  most_frequent a order missing k; winner_range a order (Iarray.length order);
  if item order w = item order k then ()
  else begin apart a (item order k) (item order w) n; () end

(* {2 The order of the places}  Only the number of votes for each code matters. *)

let (same_votes @ total) (a : int iarray) (b : int iarray) (order : int iarray) (missing : int)
    (same : ((k : {k : int | 0 <= k && k < Iarray.length order}) ->
      {u : unit | votes_for a order k = votes_for b order k}) @ total) :
    {u : unit | mode a order missing = mode b order missing} =
  let n = Iarray.length order in
  let score = votes_for a order in
  let score' = votes_for b order in
  let (both @ total) (k : {k : int | 0 <= k && k < n}) :
      {u : unit | score k = score' k && no_key k = no_key k} = same k in
  mode_def a order missing; mode_def b order missing;
  winner_def a order n; winner_def b order n;
  Best.same_best (rule ()) score no_key score' no_key n both

let[@def] exchanged (i : int) (j : int) (k : int) = if k = i then j else if k = j then i else k

(* [b] is [a] with the places [i] and [j] exchanged. *)
let rec (votes_exchanged @ total) (a : int iarray) (b : int iarray) (i : {i : int | 0 <= i})
    (j : {j : int | i < j}) (same : ((k : int) -> {u : unit | item b k = item a (exchanged i j k)}) @ total)
    (c : int) (n : natural) :
    {u : unit | votes b c n = votes a c n
      + (if i < n && n <= j then (if item a j = c then 1 else 0) - (if item a i = c then 1 else 0) else 0)} =
  votes_def a c n; votes_def b c n;
  if n = 0 then () else begin
    votes_exchanged a b i j same c (n - 1);
    same (n - 1); exchanged_def i j (n - 1)
  end
[@@decreases let n : int = n in n]

(* Exchanging two values changes nothing. Every other order of the values comes from
   repeating this. *)
let (exchange @ total) (a : int iarray) (b : {b : int iarray | Iarray.length b = Iarray.length a})
    (i : {i : int | 0 <= i}) (j : {j : int | i < j && j < Iarray.length a})
    (same : ((k : int) -> {u : unit | item b k = item a (exchanged i j k)}) @ total)
    (order : int iarray) (missing : int) :
    {u : unit | mode b order missing = mode a order missing} =
  let (votes_same @ total) (k : {k : int | 0 <= k && k < Iarray.length order}) :
      {u : unit | votes_for b order k = votes_for a order k} =
    votes_for_def a order k; votes_for_def b order k;
    votes_exchanged a b i j same (item order k) (Iarray.length a) in
  same_votes b a order missing votes_same

(* {1 Code} *)

let rec (tally @ total) (a : int iarray) (c : int) (i : {i : int | 0 <= i && i <= Iarray.length a})
    (v : {v : int | v = votes a c i}) : {v : int | v = votes a c (Iarray.length a)} =
  if i = Iarray.length a then v
  else begin
    ghost_ (votes_def a c (i + 1));
    tally a c (i + 1) (if get a i = c then v + 1 else v)
  end
[@@decreases let i : int = i in Iarray.length a - i]

(* [w] is the winner among the first [k] codes of the list, with [v] votes. The search ends
   when it has more than half of the places. *)
let rec (search @ total) (a : int iarray) (order : int iarray) (missing : int)
    (k : {k : int | 0 <= k && k <= Iarray.length order}) (w : {w : int | w = winner a order k})
    (v : {v : int | v = (if w < 0 then 0 else votes_for a order w)}) :
    {c : int | c = mode a order missing} =
  if k = Iarray.length order then begin
    ghost_ (mode_def a order missing);
    if w < 0 then missing else get order w
  end else begin
    let c = get order k in
    ghost_ (votes_def a c 0);
    let x = tally a c 0 0 in
    let score = ghost_ (votes_for a order) in
    ghost_ (winner_def a order k; winner_def a order (k + 1); rule_def ();
            winner_range a order k;
            Best.best_def (rule ()) score no_key (k + 1);
            Best.better_def (rule ()) score no_key k w;
            votes_for_def a order k; votes_range a (item order k) (Iarray.length a);
            present_def (rule ()).range x);
    if v < x then
      if Iarray.length a < 2 * x then begin
        ghost_ (majority a order missing k);
        get order k
      end else search a order missing (k + 1) k x
    else search a order missing (k + 1) w v
  end
[@@decreases let k : int = k in Iarray.length order - k]

let (mode_of @ total) (a : int iarray) (order : int iarray) (missing : int) :
    {c : int | c = mode a order missing} =
  ghost_ (winner_def a order 0; Best.best_def (rule ()) (votes_for a order) no_key 0);
  search a order missing 0 (-1) 0

(* {1 Votes for one code} *)

(* How many places hold the code [c]. *)
let[@inline] (votes_of @ total) (a : int iarray) (c : int) : {v : int | v = votes a c (Iarray.length a)} =
  ghost_ (votes_def a c 0);
  tally a c 0 0

(* {1 Codes that are not in the list} *)

(* How many of the first [n] places the list skips. *)
let[@def] rec skipped (a : int iarray) (order : int iarray) (n : int) =
  if 0 < n then
    skipped a order (n - 1) + (if listed order (item a (n - 1)) (Iarray.length order) then 0 else 1)
  else 0
[@@decreases let n : int = n in if 0 < n then n else 0]

let rec (is_listed @ total) (order : int iarray) (c : int) (k : int) : {b : bool | b = listed order c k} =
  ghost_ (listed_def order c k);
  if 0 < k then get order (k - 1) = c || is_listed order c (k - 1) else false
[@@decreases let k : int = k in if 0 < k then k else 0]

let rec (skip @ total) (a : int iarray) (order : int iarray) (n : int) (i : {i : int | 0 <= i && i <= n})
    (s : {s : int | s = skipped a order i}) : {s : int | s = skipped a order n} =
  if i = n then s
  else begin
    ghost_ (skipped_def a order (i + 1));
    skip a order n (i + 1) (if is_listed order (get a i) (Iarray.length order) then s else s + 1)
  end
[@@decreases let n : int = n in let i : int = i in n - i]

let (skipped_of @ total) (a : int iarray) (order : int iarray) (n : {n : int | 0 <= n && n <= Iarray.length a}) :
    {s : int | s = skipped a order n} =
  ghost_ (skipped_def a order 0);
  skip a order n 0 0

(* {1 A tie that the places decide}  Such as the value of the middle one of three years.
   The most frequent value that is present. Of equally frequent ones, it is that of the place
   with the smallest key. *)

let[@def] support : range @ immutable total -> (int iarray @ immutable total -> (int -> int) @ total) @ total = fun r a i ->
  if known r a i then votes a (item a i) (Iarray.length a) else 0

let[@def] by_votes (u : unit) =
  { Best.largest = true; tie = Best.Smallest_key; range = { low = 1; high = 4_611_686_018_427_387_903 } }

(* The place of the result, or -1 when no value is present. *)
let[@def] mode_place (r : range) (a : int iarray @ total) (keys : int iarray @ total) =
  Best.best (by_votes ()) (support r a) (item keys) (Iarray.length a)

(* No value that is present is more frequent than the result, and none that is as frequent has
   a smaller key, or the same key and an earlier place. *)
let (place_means @ total) (r : range) (a : int iarray) (keys : int iarray)
    (i : {i : int | 0 <= i && i < Iarray.length a && 0 < support r a i})
    (w : {w : int | w = mode_place r a keys}) :
    {u : unit | 0 <= w && w < Iarray.length a && known r a w && support r a i <= support r a w
      && (support r a i < support r a w || item keys w < item keys i || (item keys w = item keys i && w <= i))} =
  let score = support r a in
  let key = item keys in
  let n = Iarray.length a in
  mode_place_def r a keys; by_votes_def ();
  present_def (by_votes ()).range (support r a i); present_def (by_votes ()).range (support r a w);
  support_def r a i; support_def r a w;
  Best.best_range (by_votes ()) score key n;
  Best.none_better (by_votes ()) score key n i;
  Best.best_means (by_votes ()) score key n i w

(* A value that is present has a vote, its own. *)
let (known_votes @ total) (r : range) (a : int iarray)
    (i : {i : int | 0 <= i && i < Iarray.length a && known r a i}) :
    {u : unit | 0 < support r a i && support r a i = votes a (item a i) (Iarray.length a)} =
  support_def r a i; votes_at a i (Iarray.length a)

(* It counts the votes for the value of each place that is present, so [n] such places in an
   array of [m] take [n * m] steps. *)
let (mode_place_of @ total) (r : range) (a : int iarray)
    (keys : {k : int iarray | Iarray.length k = Iarray.length a}) : {i : int | i = mode_place r a keys} =
  ghost_ (mode_place_def r a keys);
  let score = support r a in
  let key = item keys in
  let (f @ total) (i : int) : {v : int | v = score i} =
    ghost_ (support_def r a i);
    if is_known r a i then votes_of a (get a i) else 0 in
  let (g @ total) (i : int) : {v : int | v = key i} = get keys i in
  Best.best_by (by_votes ()) score key f g (Iarray.length a)
