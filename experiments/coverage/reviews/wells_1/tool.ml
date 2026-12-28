(* The two tools alone, on small inputs. *)
let m = -1_000_000_000_000
let show s v = print_endline (s ^ " " ^ (if v = m then "M" else string_of_int v))
let () =
  let z c t s b = { Zone_mean.centre = c; touched = t; share = s; by_share = b } in
  show "centre 0, 1 with values 1, 2, taken once:" (Zone_mean.zone_mean (z [: 0; 1 :] [: 0; 1 :] [: 1; 1 :] false) [: 1; 2 :] 1Z 1Z);
  show "share 0 of the only touched cell, value 7:" (Zone_mean.zone_mean (z [: :] [: 0 :] [: 0 :] true) [: 7 :] 1Z 1Z);
  show "fewer shares than touched cells, values 6, 9:" (Zone_mean.zone_mean (z [: :] [: 0; 1 :] [: 1 :] true) [: 6; 9 :] 1Z 1Z);
  show "a cell beyond the grid, values 6:" (Zone_mean.zone_mean (z [: 0; 1 :] [: :] [: :] false) [: 6 :] 1Z 1Z);
  show "value 5 times 10^18:" (Zone_mean.zone_mean (z [: 0 :] [: :] [: :] false) [: 5 :] 1_000_000_000_000_000_000Z 1Z);
  (* 23 hours, of which hour 22 comes twice, and no hour 23; need 24. *)
  let hours = Iarray.init 24 (fun k -> if k = 23 then 22 else k) in
  let h = { Rain.hours; rates = Iarray.init 24 (fun _ -> [: 1_000 :]); need = 24; start = 0 } in
  show "hour 22 twice and no hour 23:" (Rain.rain h 0 0)
