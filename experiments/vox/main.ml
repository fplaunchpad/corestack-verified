(* Unverified driver: compares both loops with a direct sum on random rain. *)
open Spec
let () =
  Random.init 5;
  for _ = 1 to 2000 do
    let n = 5 + Random.int 40 in
    let mm = Array.init n (fun _ -> if Random.bool () then 0 else Random.int 3000) in
    let rain : rain = Iarray.init n
      (fun (i : int) : {r : int | 0 <= r && r <= 1_000_000} -> let v = mm.(i) in assume_ v) in
    let five d = mm.(d-5) + mm.(d-4) + mm.(d-3) + mm.(d-2) + mm.(d-1) in
    let expect = List.init (n - 5) (fun i ->
      let t = five (i + 5) in if t <= 3500 then Dry else if t <= 5250 then Average else Wet) in
    let start = 5 in
    let d : {d : int | 5 <= d && d <= Iarray.length rain} = assume_ start in
    assert (Fresh.run rain d = expect && Running.run rain d = expect)
  done;
  print_endline "2000 random series agree"
