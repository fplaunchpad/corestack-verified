(* Reads cases from standard input and writes one line for each. Not verified. A case is the
   name of a block, then its numbers, where an array is its length and its items. *)
let () =
  let int () = Scanf.scanf " %d" Fun.id in
  let array () = let n = int () in Iarray.of_list (List.init n (fun _ -> int ())) in
  let say = Printf.printf "%d\n" in
  let range () = let low = int () in let high = int () in { Values.low; high } in
  let how () = if int () = 0 then Rounding.Down else Rounding.Nearest in
  let rec go () =
    match Scanf.scanf " %s" Fun.id with
    | "" -> ()
    | block ->
      (match block with
       | "level" ->
         let bounds = array () in
         let sides = array () in
         let above = Iarray.map (fun x -> x = 1) sides in
         let range = range () in
         let missing = int () in
         let x = int () in
         (match Levels.make { bounds; above; range; missing } with
          | None -> print_endline "bad"
          | Some s -> Printf.printf "%d %d\n" (Levels.level_of s x) (Levels.level_down_of s x))
       | "code" ->
         let first = int () in
         let answers = array () in
         let other = int () in
         say (Codes.look_up { first; answers; other } (int ()))
       | "pair" ->
         let first_a = int () in
         let first_b = int () in
         let n = int () in
         let lines = Iarray.of_list (List.init n (fun _ -> array ())) in
         let other = int () in
         let a = int () in
         say (Pairs.look_up { first_a; first_b; lines; other } a (int ()))
       | "mean" ->
         let how = how () in
         let r = range () in
         let a = array () in
         let i = int () in
         let j = int () in
         let least = int () in
         let missing = int () in
         let r : Means.small = assume_ r in
         let i : Means.place = assume_ i in
         let j : {j : int | -1_000_000_000_000 <= j && j <= 1_000_000_000_000 && i <= j && j <= i + 1_000_000} = assume_ j in
         let #{ Means.n; s } = Means.tally r a i j in
         Printf.printf "%d %d %d %d\n" n s (Means.total_of r a i j missing)
           (Means.mean_of how r a i j least missing)
       | "mode" ->
         let a = array () in
         let order = array () in
         let missing = int () in
         let n = Iarray.length a in
         Printf.printf "%d %d\n" (Mode.mode_of a order missing) (Mode.skipped_of a order n)
       | "place" ->
         let r = range () in
         let a = array () in
         let keys = array () in
         let keys : {k : int iarray | Iarray.length k = Iarray.length a} = assume_ keys in
         say (Mode.mode_place_of r a keys)
       | "best" ->
         let largest = int () = 1 in
         let tie = if int () = 0 then Best.First else Best.Smallest_key in
         let range = range () in
         let a = array () in
         let k = array () in
         let k : {k : int iarray | Iarray.length k = Iarray.length a} = assume_ k in
         say (Best.best_in_of { largest; tie; range } a k)
       | "share" ->
         let how = how () in
         let u = match int () with 0 -> Shares.Percent | 1 -> Shares.Per_thousand
           | 2 -> Shares.Per_ten_thousand | _ -> Shares.Per_million in
         let part = int () in
         let whole = int () in
         let missing = int () in
         let part : {p : int | p <= Shares.most u} = assume_ part in
         let whole : {w : int | w <= 2_000_000_000_000_000_000} = assume_ whole in
         say (Shares.share_of how u part whole missing)
       | "ratio" ->
         let how = how () in
         let top = range () in
         let bottom = range () in
         let a = array () in
         let b = array () in
         let i = int () in
         let j = int () in
         let missing = int () in
         let top : Means.small = assume_ top in
         let bottom : Means.small = assume_ bottom in
         let r = { Ratios.top; bottom } in
         let r : {r : Ratios.ranges | 0 <= r.top.high} = assume_ r in
         let i : Means.place = assume_ i in
         let u = Shares.Percent in
         let j : {j : int | -1_000_000_000_000 <= j && j <= 1_000_000_000_000 && i <= j && j <= i + 1_000_000
           && Rounding.Exact.covers r.top.high (j - i) (Shares.most u)} = assume_ j in
         Printf.printf "%d %d\n" (Ratios.mean_of how r a b i j missing) (Ratios.share_of how u r a b i j missing)
       | "fill" ->
         (* The doubles of [a] and the first number of [b] that is not the double. *)
         let a = array () in
         let b = array () in
         let made = Array_examples.doubles a (Fill.blank (Iarray.length a) 7) in
         let show l = String.concat " " (List.map string_of_int l) in
         Printf.printf "%s | %d\n" (show (Iarray.to_list made)) (Array_examples.not_double a b)
       | "blank" -> let n = int () in let n : {n : int | 0 <= n} = assume_ n in say (Iarray.length (Fill.blank n 7))
       | "keys" ->
         (* The sums of all keys from 0 on, and how many lines each has. *)
         let key = array () in
         let value = array () in
         let m = int () in
         let m : {m : int | 0 <= m} = assume_ m in
         let places = Fill.blank m 7 in
         let ones = Fill.blank (Iarray.length key) 1 in
         let show l = String.concat " " (List.map string_of_int (Iarray.to_list l)) in
         Printf.printf "%s | %s\n" (show (Array_examples.rain_of_years key value places)) (show (By_key.sums key ones places))
       | "rows" ->
         let most = int () in
         let most : Spelled.limit = assume_ most in
         let w = array () in
         (match Array_examples.table most w (Fill.blank (Iarray.length w) ([: :] : int iarray)) with
          | None -> print_endline "no"
          | Some g ->
            let rows = List.map (fun r -> String.concat " " (List.map string_of_int (Iarray.to_list r))) (Iarray.to_list g) in
            Printf.printf "%d %d | %s\n" (Spelled.list_end most (Spelled.row_end w) w 0) (Spelled.list_size most Spelled.row_size g)
              (String.concat " | " rows))
       | b -> failwith b);
      go ()
  in
  try go () with End_of_file -> ()
