(* Lists in a file of whole numbers.

   A file is an array of numbers, its words. A list in it is its length and then its things, so
   a table is a list of rows and a row a list of numbers. A caller gives for its own kind of
   thing [is k v], the words from place [k] on spell [v], and [one k], the place after the
   thing at [k], or -1 when none is there. Both then follow for a list of such things, and for
   a list of those lists. A word after the end of the file counts as 0 in [is], so it is [one]
   that says whether the words are there. *)
open Values
open Borrow_iarray

type words = int iarray

(* The most things of a list: the caller chooses it. In this range no size overflows. *)
type limit = {m : int | 0 <= m && m <= 1_000_000_000_000_000}

(* {1 Definition} *)

(* [n] words from place [k] on. *)
let[@def] next (w : words @ immutable total) (k : int) (n : int) =
  if 0 <= k && k <= Iarray.length w && 0 <= n && n <= Iarray.length w - k then k + n else -1

(* A word at place [k]. *)
let[@def transparent] there (w : words) (k : int) = 0 <= k && k < Iarray.length w

(* The type is written out for a caller in another file, who gives [w] alone. *)
let[@def] row_end : words @ immutable total -> (int -> int) @ total = fun w k -> if there w k then next w (k + 1) (item w k) else -1

(* [n] things one after another. *)
let[@def] rec things_end (one : (int -> int) @ total) (n : int) (k : int) =
  if k < 0 then -1 else if n <= 0 then k else things_end one (n - 1) (one k)
[@@decreases let n : int = n in if 0 < n then n else 0]

(* A list of anything but numbers has at most [most] things. *)
let[@def] list_end (most : int) (one : (int -> int) @ total) (w : words @ immutable total) (k : int) =
  if there w k && 0 <= item w k && item w k <= most && item w k < Iarray.length w - k
  then things_end one (item w k) (k + 1) else -1

let[@def] word_is : words @ immutable total -> (int -> (int -> int -> bool) @ total stateless) @ total stateless = fun w k j v -> item w (k + j) = v

let[@def] row_is : words @ immutable total -> (int -> int iarray -> bool) @ total = fun w k r ->
  there w k && item w k = Iarray.length r && Fill.every ((word_is w) (k + 1)) r 0 (Iarray.length r)

(* The things of [a] from the [j]th on begin at [k]. *)
let[@def] rec things_are : ('a : immutable_data). (int -> 'a -> bool) @ total -> (int -> int) @ total -> 'a iarray @ immutable total -> int -> int -> bool =
  fun is one a j k ->
  if 0 <= j && j < Iarray.length a then
    (match Vox_iarray.at a j with Some v -> is k v | None -> false) && things_are is one a (j + 1) (one k)
  else true
[@@decreases let j : int = j in let n : int = Iarray.length a in if 0 <= j && j < n then n - j else 0]

let[@def] list_is : ('a : immutable_data). (int -> 'a -> bool) @ total -> (int -> int) @ total -> words -> int -> 'a iarray @ immutable total -> bool =
  fun is one w k a -> there w k && item w k = Iarray.length a && things_are is one a 0 (k + 1)

(* {2 The same without the recursion}  Number [j] of a row stands [j] places after the first, and
   thing [j] of a list where the [j] things before it end. *)

let (row_at @ total) (w : words) (k : int) (r : {r : int iarray | row_is w k r && 0 <= row_end w k}) (j : {j : int | 0 <= j && j < Iarray.length r}) :
    {u : unit | item w k = Iarray.length r && there w (k + 1 + j) && item w (k + 1 + j) = item r j} =
  row_is_def w k r; row_end_def w k; next_def w (k + 1) (item w k);
  Fill.every_at ((word_is w) (k + 1)) r j 0 (Iarray.length r); word_is_def w (k + 1) j (Iarray.Refined.get r j); item_def r j

let rec (thing_at @ total) : ('a : immutable_data). (is : (int -> 'a -> bool)) @ total -> (one : (int -> int)) @ total ->
    (a : 'a iarray) @ immutable total -> (i : {i : int | 0 <= i}) -> (j : {j : int | i <= j && j < Iarray.length a}) ->
    (k : {k : int | things_are is one a i k && 0 <= things_end one (Iarray.length a - i) k}) ->
    {u : unit | match Vox_iarray.at a j with Some v -> is (things_end one (j - i) k) v | None -> false} =
  fun is one a i j k ->
  things_are_def is one a i k; things_end_def one (Iarray.length a - i) k; things_end_def one (j - i) k; Vox_iarray.at_get a i;
  if i = j then () else thing_at is one a (i + 1) j (one k)
[@@decreases let i : int = i in let j : int = j in j - i]

let (list_at @ total) : ('a : immutable_data). (most : limit) -> (is : (int -> 'a -> bool)) @ total -> (one : (int -> int)) @ total -> (w : words) @ immutable total ->
    (k : {k : int | 0 <= list_end most one w k}) -> (a : {a : 'a iarray | list_is is one w k a}) @ immutable total ->
    (j : {j : int | 0 <= j && j < Iarray.length a}) ->
    {u : unit | item w k = Iarray.length a && (match Vox_iarray.at a j with Some v -> is (things_end one j (k + 1)) v | None -> false)} =
  fun most is one w k a j ->
  list_is_def is one w k a; list_end_def most one w k; thing_at is one a 0 j (k + 1)

(* {2 The other way round}  Numbers and things that
   stand in their places are a row and a list. *)

let (row_from @ total) (w : words) (k : int) (r : {r : int iarray | there w k && item w k = Iarray.length r})
    (fact : ((j : {j : int | 0 <= j && j < Iarray.length r}) -> {u : unit | item w (k + 1 + j) = item r j}) @ total) :
    {u : unit | row_is w k r} =
  row_is_def w k r;
  Fill.every_from ((word_is w) (k + 1)) r 0 (Iarray.length r) (fun j ->
    fact j; Vox_iarray.at_get r j; item_def r j; word_is_def w (k + 1) j (Iarray.Refined.get r j))

(* A row ends when its length and its numbers are in the file. *)
let (row_ends_at @ total) (w : words) (k : int) :
    {u : unit | row_end w k = (if there w k && 0 <= item w k && item w k < Iarray.length w - k then k + 1 + item w k else -1)} =
  row_end_def w k; next_def w (k + 1) (item w k)

let rec (things_from @ total) : ('a : immutable_data). (is : (int -> 'a -> bool)) @ total -> (one : (int -> int)) @ total ->
    (a : 'a iarray) @ immutable total -> (j : {j : int | 0 <= j && j <= Iarray.length a}) ->
    (k : {k : int | 0 <= things_end one (Iarray.length a - j) k}) ->
    (fact : ((i : {i : int | j <= i && i < Iarray.length a}) ->
      {u : unit | match Vox_iarray.at a i with Some v -> is (things_end one (i - j) k) v | None -> false})) @ total ->
    {u : unit | things_are is one a j k} =
  fun is one a j k fact ->
  things_are_def is one a j k; things_end_def one (Iarray.length a - j) k; things_end_def one 0 k;
  if j < Iarray.length a then begin
    fact j;
    things_from is one a (j + 1) (one k) (fun i -> fact i; things_end_def one (i - j) k)
  end else ()
[@@decreases let j : int = j in let n : int = Iarray.length a in n - j]

let (list_from @ total) : ('a : immutable_data). (is : (int -> 'a -> bool)) @ total -> (one : (int -> int)) @ total -> (w : words) @ immutable total ->
    (k : int) -> (a : {a : 'a iarray | there w k && item w k = Iarray.length a && 0 <= things_end one (Iarray.length a) (k + 1)}) @ immutable total ->
    (fact : ((i : {i : int | 0 <= i && i < Iarray.length a}) ->
      {u : unit | match Vox_iarray.at a i with Some v -> is (things_end one i (k + 1)) v | None -> false})) @ total ->
    {u : unit | list_is is one w k a} =
  fun is one w k a fact ->
  list_is_def is one w k a; things_from is one a 0 (k + 1) (fun i -> fact i)

(* The limit of a list, from both sides. *)
let (too_long @ total) (most : limit) (one : (int -> int) @ total) (w : words) (k : {k : int | most < item w k}) : {u : unit | list_end most one w k = -1} =
  list_end_def most one w k

let (not_too_long @ total) (most : limit) (one : (int -> int) @ total) (w : words)
    (k : {k : int | there w k && 0 <= item w k && item w k <= most && item w k < Iarray.length w - k}) :
    {u : unit | list_end most one w k = things_end one (item w k) (k + 1)} =
  list_end_def most one w k

(* {1 Size}  How many words a thing takes, from the thing and not from the words. It is -1 when a
   list other than of numbers has more things than [most], or when it is above 10^15. *)

let[@def] plus (a : int) (b : int) =
  if 0 <= a && 0 <= b && a <= 1_000_000_000_000_000 && b <= 1_000_000_000_000_000 - a then a + b else -1

let[@def] rec things_size : ('a : immutable_data). ('a -> int) @ total -> 'a iarray @ immutable total -> int -> int =
  fun size a j ->
  if 0 <= j && j < Iarray.length a then
    (match Vox_iarray.at a j with Some v -> plus (size v) (things_size size a (j + 1)) | None -> -1)
  else 0
[@@decreases let j : int = j in let n : int = Iarray.length a in if 0 <= j && j < n then n - j else 0]

let[@def] list_size : ('a : immutable_data). int -> ('a -> int) @ total -> 'a iarray @ immutable total -> int = fun most size a ->
  if Iarray.length a <= most then plus 1 (things_size size a 0) else -1

let[@def] row_size (r : int iarray) = plus 1 (Iarray.length r)

(* {1 Reading}  It is total. The caller asks only where something ends, and [pool] gives the array. *)

(* A thing that is changed before the [j]th leaves the later ones. *)
let rec (keeps @ total) : ('a : immutable_data). (is : (int -> 'a -> bool)) @ total -> (one : (int -> int)) @ total ->
    (a : 'a iarray) @ immutable total -> (j : {j : int | 0 <= j}) -> (k : {k : int | things_are is one a j k}) ->
    (i : {i : int | i < j}) -> (v : 'a) @ immutable total -> {u : unit | things_are is one (Vox_iarray.updated a i v) j k} =
  fun is one a j k i v ->
  things_are_def is one a j k; things_are_def is one (Vox_iarray.updated a i v) j k; Vox_iarray.updated_length a i v;
  if j < Iarray.length a then begin Vox_iarray.updated_read a i v j; keeps is one a (j + 1) (one k) i v end else ()
[@@decreases let j : int = j in let n : int = Iarray.length a in if j < n then n - j else 0]

let (goes_on @ total) (one : (int -> int) @ total) (n : {n : int | 0 < n}) (k : {k : int | 0 <= things_end one n k}) :
    {u : unit | 0 <= k && 0 <= one k && things_end one (n - 1) (one k) = things_end one n k} =
  things_end_def one n k; things_end_def one (n - 1) (one k)

(* Reads the things from the [j]th on, the last of them first into the array. *)
let rec (read_things @ total) : ('a : immutable_data). (is : (int -> 'a -> bool)) @ total -> (one : (int -> int)) @ total ->
    (read : ((k : {k : int | 0 <= k && 0 <= one k}) -> {v : 'a | is k v})) @ total -> (n : {n : int | 0 <= n}) ->
    (j : {j : int | 0 <= j && j <= n}) -> (k : {k : int | 0 <= things_end one (n - j) k}) ->
    (a : {a : 'a Owned_array.t | Iarray.length (Owned_array.contents a) = n}) @ unique ->
    {r : 'a Owned_array.t | Iarray.length (Owned_array.contents r) = n && things_are is one (Owned_array.contents r) j k} @ unique =
  fun is one read n j k a ->
  if j = n then begin
    ghost_ (let c = Owned_array.contents (borrow_ a) in things_are_def is one c j k); a
  end else begin
    ghost_ (goes_on one (n - j) k);
    let v = read k in
    let r = read_things is one read n (j + 1) (one k) a in
    let before = ghost_ (Owned_array.contents (borrow_ r)) in
    ghost_ (keeps is one before (j + 1) (one k) j v; Vox_iarray.updated_read before j v j; Vox_iarray.updated_length before j v;
            things_are_def is one (Vox_iarray.updated before j v) j k);
    Owned_array.set r j v
  end
[@@decreases let j : int = j in let n : int = n in n - j]

(* [pool] gives the array. *)
let (read_list @ total) : ('a : immutable_data). (most : limit) -> (is : (int -> 'a -> bool)) @ total -> (one : (int -> int)) @ total ->
    (read : ((k : {k : int | 0 <= k && 0 <= one k}) -> {v : 'a | is k v})) @ total -> (w : words) ->
    (pool : {p : 'a iarray | Iarray.length w <= Iarray.length p || most <= Iarray.length p}) @ immutable total ->
    (k : {k : int | 0 <= list_end most one w k}) -> {a : 'a iarray | list_is is one w k a} =
  fun most is one read w pool k ->
  ghost_ (list_end_def most one w k);
  let n = get w k in
  let t = Vox_iarray.sub pool 0 n in
  let a = Owned_array.into_iarray (read_things is one read n 0 (k + 1) (Owned_array.of_iarray t)) in
  ghost_ (list_is_def is one w k a);
  a

(* No list begins at a place before the first. *)
let (from_start @ total) (most : limit) (one : (int -> int) @ total) (w : words) (k : {k : int | 0 <= list_end most one w k}) : {u : unit | 0 <= k} =
  list_end_def most one w k

let (read_row @ total) (w : words) (k : {k : int | 0 <= k && 0 <= row_end w k}) : {r : int iarray | row_is w k r} =
  ghost_ (row_end_def w k; next_def w (k + 1) (item w k));
  let n = get w k in
  let r = Vox_iarray.slice w (k + 1) (k + 1 + n) in
  ghost_ (Vox_iarray.slice_length w (k + 1) (k + 1 + n); row_is_def w k r;
    Fill.every_from ((word_is w) (k + 1)) r 0 n (fun j ->
      Vox_iarray.slice_read w (k + 1) (k + 1 + n) j; Vox_iarray.at_get r j; Vox_iarray.at_get w (k + 1 + j);
      item_def w (k + 1 + j); word_is_def w (k + 1) j (Iarray.Refined.get r j)));
  r

(* {1 One meaning}  The same words spell at most one row, and at most one list when they spell at
   most one of each thing. *)

let rec (thing_same @ total) : ('a : immutable_data). (is : (int -> 'a -> bool)) @ total -> (one : (int -> int)) @ total ->
    (same : ((k : int) -> (u : 'a) @ immutable total -> (v : 'a) @ immutable total -> {t : unit | not (is k u && is k v) || u === v})) @ total ->
    (a : 'a iarray) @ immutable total -> (b : {b : 'a iarray | Iarray.length a = Iarray.length b}) @ immutable total ->
    (j : {j : int | 0 <= j}) -> (k : {k : int | things_are is one a j k && things_are is one b j k}) ->
    (n : {n : int | j <= n && n < Iarray.length a}) -> {u : unit | Vox_iarray.at a n === Vox_iarray.at b n} =
  fun is one same a b j k n ->
  things_are_def is one a j k; things_are_def is one b j k; Vox_iarray.at_get a j; Vox_iarray.at_get b j;
  if j = n then same k (Iarray.Refined.get a j) (Iarray.Refined.get b j)
  else thing_same is one same a b (j + 1) (one k) n
[@@decreases let j : int = j in let n : int = n in n - j]

let (list_same @ total) : ('a : immutable_data). (is : (int -> 'a -> bool)) @ total -> (one : (int -> int)) @ total ->
    (same : ((k : int) -> (u : 'a) @ immutable total -> (v : 'a) @ immutable total -> {t : unit | not (is k u && is k v) || u === v})) @ total ->
    (w : words) @ immutable total -> (k : int) -> (a : 'a iarray) @ immutable total -> (b : 'a iarray) @ immutable total ->
    {u : unit | not (list_is is one w k a && list_is is one w k b) || a === b} =
  fun is one same w k a b ->
  list_is_def is one w k a; list_is_def is one w k b;
  if list_is is one w k a && list_is is one w k b then
    Vox_iarray.extensional a b (fun n ->
      Vox_iarray.at_outside a n; Vox_iarray.at_outside b n;
      if 0 <= n && n < Iarray.length a then thing_same is one same a b 0 (k + 1) n else ())
  else ()

let (row_same @ total) (w : words) (k : int) (a : int iarray) (b : int iarray) : {u : unit | not (row_is w k a && row_is w k b) || a === b} =
  row_is_def w k a; row_is_def w k b;
  if row_is w k a && row_is w k b then
    Vox_iarray.extensional a b (fun n ->
      Vox_iarray.at_outside a n; Vox_iarray.at_outside b n;
      if 0 <= n && n < Iarray.length a then begin
        Fill.every_at ((word_is w) (k + 1)) a n 0 (Iarray.length a); Fill.every_at ((word_is w) (k + 1)) b n 0 (Iarray.length b);
        word_is_def w (k + 1) n (Iarray.Refined.get a n); word_is_def w (k + 1) n (Iarray.Refined.get b n);
        Vox_iarray.at_get a n; Vox_iarray.at_get b n end else ())
  else ()

(* {1 Nothing refused}  When the words spell a thing and are enough for it, it ends where its size
   says. *)

(* [s] words from [k] on are in the file. *)
let[@def transparent] fits (w : words) (k : int) (s : int) = 0 <= k && k <= Iarray.length w && 0 <= s && s <= Iarray.length w - k

let rec (many @ total) : ('a : immutable_data). (size : ('a -> int)) @ total ->
    (some : ((v : 'a) @ immutable total -> {u : unit | size v = -1 || 1 <= size v})) @ total ->
    (a : 'a iarray) @ immutable total -> (j : {j : int | 0 <= j && j <= Iarray.length a}) ->
    {u : unit | things_size size a j = -1 || Iarray.length a - j <= things_size size a j} =
  fun size some a j ->
  things_size_def size a j;
  if j < Iarray.length a then begin
    let v = Iarray.Refined.get a j in
    Vox_iarray.at_get a j; plus_def (size v) (things_size size a (j + 1)); some v; many size some a (j + 1)
  end else ()
[@@decreases let j : int = j in let n : int = Iarray.length a in if j < n then n - j else 0]

let rec (things_ends @ total) : ('a : immutable_data). (w : words) @ immutable total -> (is : (int -> 'a -> bool)) @ total -> (one : (int -> int)) @ total ->
    (size : ('a -> int)) @ total ->
    (ends : ((k : int) -> (v : 'a) @ immutable total -> {u : unit | not (is k v && fits w k (size v)) || one k = k + size v})) @ total ->
    (a : 'a iarray) @ immutable total -> (j : {j : int | 0 <= j && j <= Iarray.length a}) ->
    (k : {k : int | things_are is one a j k && fits w k (things_size size a j)}) ->
    {u : unit | things_end one (Iarray.length a - j) k = k + things_size size a j} =
  fun w is one size ends a j k ->
  things_size_def size a j; things_are_def is one a j k; things_end_def one (Iarray.length a - j) k;
  if j < Iarray.length a then begin
    let v = Iarray.Refined.get a j in
    Vox_iarray.at_get a j; plus_def (size v) (things_size size a (j + 1)); ends k v;
    things_ends w is one size ends a (j + 1) (one k)
  end else ()
[@@decreases let j : int = j in let n : int = Iarray.length a in if j < n then n - j else 0]

let (list_ends @ total) : ('a : immutable_data). (most : limit) -> (is : (int -> 'a -> bool)) @ total -> (one : (int -> int)) @ total -> (size : ('a -> int)) @ total ->
    (some : ((v : 'a) @ immutable total -> {u : unit | size v = -1 || 1 <= size v})) @ total -> (w : words) @ immutable total ->
    (ends : ((k : int) -> (v : 'a) @ immutable total -> {u : unit | not (is k v && fits w k (size v)) || one k = k + size v})) @ total ->
    (k : int) -> (a : 'a iarray) @ immutable total ->
    {u : unit | (not (list_is is one w k a && fits w k (list_size most size a)) || list_end most one w k = k + list_size most size a)
      && (list_size most size a = -1 || 1 <= list_size most size a)} =
  fun most is one size some w ends k a ->
  list_is_def is one w k a; list_size_def most size a; list_end_def most one w k; plus_def 1 (things_size size a 0); many size some a 0;
  if list_is is one w k a && fits w k (list_size most size a) then things_ends w is one size ends a 0 (k + 1) else ()

let (row_ends @ total) (w : words) (k : int) (v : int iarray) :
    {u : unit | (not (row_is w k v && fits w k (row_size v)) || row_end w k = k + row_size v) && (row_size v = -1 || 1 <= row_size v)} =
  row_size_def v; plus_def 1 (Iarray.length v); row_is_def w k v; row_end_def w k; next_def w (k + 1) (item w k)
