(* What other programs call. Every value is checked when the program runs. *)
open Drought_spec

(* [labels] has the class of each week, [windows] of each window of four weeks,
   and [dry_spell] is the longest run of dry weeks after the onset, 0 if under 4. *)
type answer = { accepted : bool; labels : int list; windows : int list; dry_spell : int }

let refused = { accepted = false; labels = []; windows = []; dry_spell = 0 }

(* Every value from [i] on is [gap], for missing, or from [least] to [most]. *)
let rec (fine @ total) (s : int iarray) (gap : int) (least : int) (most : int)
    (i : {i : int | 0 <= i}) : bool =
  if i < Iarray.length s then
    let v : int = Iarray.Refined.get s i in
    (v = gap || (least <= v && v <= most)) && fine s gap least most (i + 1)
  else true
[@@decreases let i : int = i in if i < Iarray.length s then Iarray.length s - i else 0]

(* [rain] and [normal] have a value for each week of the season, 4 to 60 weeks.
   [spi], [vci] and [mai] have one for each window, 3 fewer. [onset] is a week,
   counted from 0, or -1. [sown] and [usual] are in one unit, which can be any. *)
let run (onset : int) (rain : int iarray) (normal : int iarray) (spi : int iarray)
    (vci : int iarray) (mai : int iarray) (sown : int) (usual : int) : answer =
  let n = Iarray.length rain in
  if 4 <= n && n <= 60 && Iarray.length normal = n && Iarray.length spi = n - 3
    && Iarray.length vci = n - 3 && Iarray.length mai = n - 3 && -1 <= onset && onset < n
    && -1 <= sown && sown <= 100_000_000_000_000_000
    && -1 <= usual && usual <= 100_000_000_000_000_000
    && fine rain (-1) 0 1_000_000_000 0 && fine normal (-1) 0 1_000_000_000 0
    && fine spi (-1_000_000) (-100_000) 100_000 0
    && fine vci (-1) 0 10_000 0 && fine mai (-1) 0 100_000 0
  then
    let x = { onset; rain; normal; spi; vci; mai; sown; usual } in
    { accepted = true; labels = Drought_kernel.all_weeks x n 0;
      windows = Drought_kernel.all_windows x n 0; dry_spell = Drought_kernel.spell x n }
  else refused
