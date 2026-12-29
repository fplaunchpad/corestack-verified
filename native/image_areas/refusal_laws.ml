(* The reason for a refusal is the same in both statements. *)
open Number_spec
open Asked_spec
open Plain
open Figure_laws

(* {1 Groups} *)

let (groups_told @ total) (b : {b : bytes | 9 <= count b}) : {u : unit | Bigint.equal (Plain_groups.groups_reason b) (Bigint.of_int (groups_refusal b))} =
  Plain_groups.groups_reason_def b; groups_refusal_def b; Place_laws.wrong_count_told b; Place_laws.counted_def b;
  if counts_right b then begin
    Place_laws.counts_told b;
    if 9 + groups b <= count b then begin
      Place_laws.wrong_list_told b (groups b);
      if lengths_right b (groups b) then begin
        Place_laws.measured_def b; Place_laws.needed_told b;
        if Iarray.length b = 8 * image_start b (images b) then begin
          Place_laws.shaped_def b; Place_laws.shaped_told b; Place_laws.measured_told b; Place_laws.behind_told b 0; list_start_def b 0; let n = pixels b in let t = images b in Place_laws.times_told t n;
          near_def 0; near_def 1; near_def 255; near_def 1_000_000; near_def 1_000_000_000; near_def 1_000_000_000_000; near_def 10_000_000_000_000; near_def (-10_000_000_000_000);
          some_told b (weights_start b) n 1 1_000_000_000_000; some_told b (classes_start b) n 0 255; some_told b (9 + groups b) (weights_start b - (9 + groups b)) 0 255; some_told b (image_start b 0) (times t n) (-10_000_000_000_000) 10_000_000_000_000;
          limits_right_def b; fits_def (number b 4) (-10_000_000_000_000) 10_000_000_000_000 false; fits_def (number b 5) (-10_000_000_000_000) 10_000_000_000_000 false; outside_told b 4 (-10_000_000_000_000) 10_000_000_000_000; outside_told b 5 (-10_000_000_000_000) 10_000_000_000_000;
          fits_def (number b 6) 0 1_000_000 false; fits_def (number b 7) 1 1_000_000_000 false; fits_def (number b 8) 1 1_000_000_000_000 false; outside_told b 6 0 1_000_000; outside_told b 7 1 1_000_000_000; outside_told b 8 1 1_000_000_000_000 end else () end else () end else () end
  else ()

(* {1 Rings} *)

let (rings_told @ total) (b : {b : bytes | 11 <= count b}) : {u : unit | Bigint.equal (Plain_rings.rings_reason b) (Bigint.of_int (rings_refusal b))} =
  Plain_rings.rings_reason_def b; rings_refusal_def b; Ring_laws.counts_told b; Ring_laws.counted_def b; spots_start_def b;
  if Ring_laws.counted b then begin
    if Iarray.length b = 8 * (spots_start b + 4 * pixels b) then begin
      Ring_laws.shaped_def b; Ring_laws.shaped_told b; let n = pixels b in let p = spots_start b in
      near_def 0; near_def 1; near_def 255; near_def (-180_000_000_000); near_def 180_000_000_000; near_def (-60_000_000_000); near_def 60_000_000_000; near_def 112_000_000; near_def 10_000_000; near_def (-100_000); near_def 1_000_000;
      is_east_def (number b 4); fits_def (number b 4) (-180_000_000_000) 180_000_000_000 false; fits_def (number b 5) (-60_000_000_000) 60_000_000_000 false; fits_def (number b 7) 1 112_000_000 false; fits_def (number b 8) 1 112_000_000 false; fits_def (number b 9) 0 10_000_000 false; fits_def (number b 10) 1 10_000_000 false; fits_def (number b 6) (-100_000) 1_000_000 true;
      outside_told b 4 (-180_000_000_000) 180_000_000_000; outside_told b 5 (-60_000_000_000) 60_000_000_000; outside_told b 7 1 112_000_000; outside_told b 8 1 112_000_000; outside_told b 9 0 10_000_000; outside_told b 10 1 10_000_000; outside_told b 6 (-100_000) 1_000_000;
      some_told b p n (-180_000_000_000) 180_000_000_000; some_told b (p + n) n (-60_000_000_000) 60_000_000_000; some_told b (p + 2 * n) n 0 255; some_told b 11 (asked_for b) 0 255; some_told b (p + 3 * n) n (-100_000) 1_000_000 end else () end
  else ()

(* {1 A file} *)

let (reason_told @ total) (b : bytes) :
    {u : unit | Bigint.equal (Plain_answer.why b) (Bigint.of_int (refusal b)) && Plain_answer.asks b 1Z 9 = (number b 0 = 1 && 9 <= count b) && Plain_answer.asks b 2Z 11 = (number b 0 = 2 && 11 <= count b)} =
  Plain_answer.why_def b; refusal_def b; Plain_answer.asks_def b 1Z 9; Plain_answer.asks_def b 2Z 11; (if 9 <= count b then begin Number_laws.number_is b 0; groups_told b end else ()); if 11 <= count b then rings_told b else ()
