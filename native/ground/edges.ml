(* Input at the edge of what is taken, with what has to come out. *)
open Shared_whole
open Ground_answer

let f n d = Fraction (n, d)
let grid ?(left = f 0 1) ?(top = f 10 1) ?(wide = f 1 1000) ?(high = f 1 1000) () : frame = { left; top; wide; high }
let bad = ref 0 and all = ref 0
let is name want (a : answer) =
  let got = match a with
    | Refused Not_whole -> "not whole" | Refused Too_many -> "too many"
    | Refused (No_pixel r) -> Printf.sprintf "no pixel %d" r | Refused (No_area r) -> Printf.sprintf "no area %d" r
    | Areas a -> (if a.nearest then "" else "within ") ^ String.concat "," (List.map string_of_int (Iarray.to_list a.cm2)) in
  incr all; if got <> want then (incr bad; Printf.printf "WRONG %s: %s and not %s\n" name got want)
let run ?(first = 0) ?(rows = 1) frame = Ground_kernel.run { frame; first; rows }
let () =
  (* The numbers are those of test.py's own calculation with 60 digits. *)
  is "a pixel at 10 north" "121269832" (run (grid ()));
  is "the same grid with other forms of the numbers" "121269832" (run (grid ~top:(Binary (5, 1)) ~wide:(f 2 2000) ()));
  is "the west side has no effect" "121269832" (run (grid ~left:(f (-7) 2) ()));
  is "two rows" "121269832,121270195" (run ~rows:2 (grid ()));
  is "the second row alone" "121270195" (run ~first:1 (grid ()));
  is "a row before the first" "121269469" (run ~first:(-1) (grid ()));
  is "as far south as north" "121269832" (run (grid ~top:(f (-9999) 1000) ()));
  is "the row at the north pole" "1089" (run (grid ~top:(f 90 1) ()));
  is "beyond the north pole" "no pixel -1" (run ~first:(-1) (grid ~top:(f 90 1) ()));
  is "the row at the south pole" "1089" (run (grid ~top:(f (-89999) 1000) ()));
  is "beyond the south pole" "no pixel 1" (run ~rows:2 (grid ~top:(f (-89999) 1000) ()));
  is "no row" "" (run ~rows:0 (grid ()));
  is "fewer than no row" "too many" (run ~rows:(-1) (grid ()));
  is "too many rows" "too many" (run ~rows:1_000_001 (grid ()));
  is "too far" "too many" (run ~first:1_000_000_000_001 (grid ()));
  is "the largest number" "too many" (run ~first:max_int (grid ()));
  is "the smallest number" "too many" (run ~first:min_int (grid ()));
  is "a third of a metre in degrees that is no whole number of units" "not whole" (run (grid ~wide:(f 1 7000) ()));
  is "a number over 0" "not whole" (run (grid ~top:(f 1 0) ()));
  is "a pixel without width" "not whole" (run (grid ~wide:(f 0 1) ()));
  is "a pixel without height" "not whole" (run (grid ~high:(f 0 1) ()));
  is "rows from south to north" "not whole" (run (grid ~high:(f (-1) 1000) ()));
  is "a pixel wider than a degree" "no pixel 0" (run (grid ~wide:(f 1001 1000) ~high:(f 1 1_000_000) ()));
  is "a pixel of a degree" "121269650" (run (grid ~wide:(f 1 1) ~high:(f 1 1_000_000) ()));
  is "too large for a pixel" "no area 0" (run (grid ~wide:(f 1 100) ~high:(f 1 100) ()));
  is "too small for a pixel" "no area 0" (run (grid ~wide:(f 1 100_000_000) ~high:(f 1 100_000_000) ()));
  is "one square centimetre" "1" (run (grid ~wide:(f 1 10_000_000) ~high:(f 1 10_000_000) ()));
  let line k = grid ~top:(f k 1000) ~wide:(f 1 1) ~high:(f 1 1_000_000) () in
  is "an area too near to the middle between two numbers" "within 123055165" (run (line 1396));
  is "one such row among three" "within 123055164,123055165,123055165" (run ~first:(-1) ~rows:3 (line 1396));
  is "the rows beside it" "123055165" (run ~first:1 (line 1396));
  Printf.printf "%d of %d edge cases as expected\n" (!all - !bad) !all; exit (min !bad 1)
