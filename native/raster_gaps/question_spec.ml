(* The answer to the words of a line. Definition, and also the code. They are

     low reach tie a b W H, and then the W H cells, row by row from the top, each from the left

   where [reach] is M for the word [size]. The answer is 0 and then the value and the mark of each cell, or one number alone. *)
open Bigint
open Word_spec
open Gaps_spec

(* The words are [n], and each is a number or M. *)
let[@def] rec all_cells (n : t) (l : word list) : bool = match l with [] -> n = 0Z | w :: r -> (match w with Word _ -> all_cells (n - 1Z) r | Odd -> false)
(* A number is not from -10^15 to 10^15. *)
let[@def] is_wide (v : t) : bool = v < -1_000_000_000_000_000Z || 1_000_000_000_000_000Z < v
let[@def] rec some_wide (l : word list) : bool = match l with [] -> false | w :: r -> (match w with Word (Some v) -> is_wide v || some_wide r | _ -> some_wide r)
let[@def] is_from (low : t) (v : t) (high : t) : bool = low <= v && v <= high

(* The first reason that holds, and 0 when none does: 11 Size, 12 Reach, 13 Low, 14 Value, 15 Scale. *)
let[@def] refusal (q : asked) (l : word list) : t =
  if not (is_from 1Z q.wide 4_000Z && is_from 1Z q.high 4_000Z) then 11Z
  else if (match q.reach with Some r -> not (is_from 1Z r 10_000Z) | None -> false) then 12Z
  else if is_wide q.low then 13Z
  else if some_wide l then 14Z
  else if not (is_from 1Z q.a 1_000_000_000Z && is_from 1Z q.b 1_000_000_000Z) then 15Z
  else 0Z
let[@def] answer (q : asked) (l : word list) : t option list = let why = refusal q l in if why <> 0Z then Cell_spec.refuse why else Some 0Z :: figures q l
let[@def] reply (l : word list) : t option list =
  match l with
  | Word (Some low) :: Word reach :: Word (Some tie) :: Word (Some a) :: Word (Some b) :: Word (Some wide) :: Word (Some high) :: l ->
    if is_from 0Z tie 2Z && 0Z <= wide && 0Z <= high && all_cells (wide * high) l then answer { low; reach; tie; a; b; wide; high } l else Cell_spec.refuse 2Z
  | _ -> Cell_spec.refuse 2Z
