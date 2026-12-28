(* Time for many pixels with ten years each, on one core. usage: speed PIXELS *)
open Water_spec
let () =
  Random.init 7;
  let start = Unix.gettimeofday () in
  let table = Vapour.table (Fill.blank 160_001 0) in
  Printf.printf "table of vapour: %.2f s\n%!" (Unix.gettimeofday () -. start);
  let between a b = a + Random.int (b - a + 1) in
  let row n a b = Iarray.init n (fun _ -> if Random.int 20 = 0 then gone else between a b) in
  let year _ = { aet = row 12 0 6000; pet = row 12 1000 9000; ndvi = row 14 100_000 800_000; sun = row 14 100_000 280_000;
    warm = row 14 290_000 305_000; cold = row 14 280_000 295_000; damp = row 14 500_000 1_900_000; press = row 14 88_000 101_000; kind = between 1 17 } in
  let given = { again = 1; plain = 0; months = 1; least = 1; season = [7; 8; 9; 10]; limit = 500_000; dry = 1; need = 1; blank = 1 } in
  let made = Array.init 1000 (fun _ -> { first = 2017; given; years = List.init 10 year }) in
  let n = int_of_string Sys.argv.(1) in
  let start = Unix.gettimeofday () in
  let sum = ref 0 in
  for i = 0 to n - 1 do
    match Water.pixel table made.(i mod 1000) with Some r -> sum := !sum + r.return_period + (List.hd r.all).gpp_mean | None -> failwith "refused"
  done;
  let took = Unix.gettimeofday () -. start in
  Printf.printf "%d pixels of 10 years: %.2f s, %.1f s for a million (%d)\n" n took (took *. 1e6 /. float n) !sum
