(* Lists with a proved value at every place. A list is made in a total function, which an array is not: the library stops the
   program when there is no memory for one. *)

module type Rule = sig
  type key : immutable_data
  type elem : immutable_data
  val test : key @ immutable total -> int -> elem @ immutable total -> bool @@ total
end

(* [P.test k i v]: [v] is right at place [i], for the case [k]. *)
module Listed (P : Rule) = struct
  (* The list has the places from [from] to [n - 1] and no more, and each is right. *)
  let[@def] rec all (k : P.key @ immutable total) (from : int) (n : int) (l : P.elem list @ immutable total) =
    match l with [] -> from = n | v :: rest -> from < n && P.test k from v && all k (from + 1) n rest

  let rec (make @ total) (k : P.key) (n : int) (f : ((i : {i : int | 0 <= i && i < n}) -> {v : P.elem | P.test k i v}) @ total)
      (from : {i : int | 0 <= i && i <= n}) : {l : P.elem list | all k from n l} =
    if from = n then begin let l : P.elem list = [] in ghost_ (all_def k from n l); l end
    else begin
      let v = f from in let rest = make k n f (from + 1) in
      let l = v :: rest in ghost_ (all_def k from n l); l
    end
  [@@decreases let from : int = from in let n : int = n in n - from]
end
