(* Lists that are made place by place, with what is known of every place.

   [listed ok l from n] says that [l] has a right value for each place from [from] to [n - 1],
   where [ok] is a definition of the caller: [ok i v] says that [v] is right at place [i]. A list
   needs no array to begin with, so it is made by a total function. *)

(* The list has a value for each place from [from] to [n - 1] and no more, and each is right. *)
let[@def] rec listed : ('a : immutable_data). (int -> 'a -> bool) @ total -> 'a list @ immutable total -> int -> int -> bool =
  fun ok l from n ->
  match l with [] -> from = n | v :: later -> from < n && ok from v && listed ok later (from + 1) n

let[@def] rec nth : ('a : immutable_data). 'a list @ immutable total -> int -> 'a option @ immutable total = fun l k ->
  match l with [] -> None | v :: later -> if k = 0 then Some v else nth later (k - 1)

(* The fact for one place, and that the list ends with place [n - 1]. *)
let rec (listed_at @ total) : ('a : immutable_data). (ok : (int -> 'a -> bool)) @ total -> (l : 'a list) @ immutable total ->
    (from : {f : int | 0 <= f}) -> (n : {n : int | listed ok l from n}) -> (i : {i : int | from <= i && i <= n}) ->
    {u : unit | match nth l (i - from) with Some v -> i < n && ok i v | None -> i = n} =
  fun ok l from n i ->
  listed_def ok l from n; nth_def l (i - from);
  match l with [] -> () | _ :: later -> if i = from then () else listed_at ok later (from + 1) n i

(* The values of [f] from place [from] on. *)
let rec (list_of @ total) : ('a : immutable_data). (ok : (int -> 'a -> bool)) @ total -> (n : int) ->
    (f : ((i : {i : int | 0 <= i && i < n}) -> {v : 'a | ok i v})) @ total -> (from : {i : int | 0 <= i && i <= n}) ->
    {l : 'a list | listed ok l from n} =
  fun ok n f from ->
  if from = n then begin let l : 'a list = [] in ghost_ (listed_def ok l from n); l end
  else begin
    let v = f from in
    let later = list_of ok n f (from + 1) in
    let l = v :: later in ghost_ (listed_def ok l from n); l
  end
[@@decreases let from : int = from in let n : int = n in n - from]
