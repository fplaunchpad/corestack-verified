(* The calculation as a whole, from the inputs of the rule to its status and results. *)
open Values
open Risk_spec

(* {1 The two stages are ready}  A valid map has what the steps of a stage need. *)

let (clean_pixel @ total) (m : {m : maps | valid m}) (i : {i : int | 0 <= i && i < size m}) :
    {u : unit | (item m.inside i <> 1 || (0 <= item m.division i && item m.division i <= 999))
      && (item m.inside i <> 1 || item m.s1 i <> 1 || 25 <= item m.d1 i)
      && (item m.inside i <> 1 || item m.s2 i <> 1 || 25 <= item m.d2 i)
      && (item m.inside i <> 1 || item m.s3 i <> 1 || 25 <= item m.d3 i)} =
  ghost_ (Threshold.fits m i; pixel_fits_def m i (item m.inside i);
    year_fits_def (item m.s1 i) (item m.d1 i); year_fits_def (item m.s2 i) (item m.d2 i); year_fits_def (item m.s3 i) (item m.d3 i))

let rec (test_clean @ total) (m : {m : maps | valid m}) (far : int) (t : int) (n : {n : int | 0 <= n && n <= size m}) :
    {u : unit | Tables.all_clean (test_stage m far t) n} =
  ghost_ (let s = test_stage m far t in
    Tables.all_clean_def s n; test_stage_def m far t;
    if n = 0 then () else begin
      clean_pixel m (n - 1); Tables.clean_def s (n - 1); counted_def m.inside m.s1 m.s2 (n - 1); test_clean m far t (n - 1)
    end)
[@@decreases let n : int = n in n]

let rec (application_clean @ total) (m : {m : maps | valid m}) (far : int) (t : int) (n : {n : int | 0 <= n && n <= size m}) :
    {u : unit | Tables.all_clean (application_stage m far t) n} =
  ghost_ (let s = application_stage m far t in
    Tables.all_clean_def s n; application_stage_def m far t;
    if n = 0 then () else begin
      clean_pixel m (n - 1); Tables.clean_def s (n - 1); counted_def m.inside m.s1 m.s3 (n - 1); application_clean m far t (n - 1)
    end)
[@@decreases let n : int = n in n]

(* {1 The amounts}  P * 16,777,216 is about 10^16. With [ahead] it is about 10^18, below 2^62. *)

let (seen @ total) (m : {m : maps | valid m}) (l : {l : int | l = losses m.inside m.s2 m.s3 (size m)}) :
    {t : int | is_seen m t && 0 <= t} =
  ghost_ (valid_def m; Threshold.losses_range m.inside m.s2 m.s3 (size m); is_seen_def m (625_000_000 * l));
  625_000_000 * l

let (expected @ total) (m : {m : maps | valid m}) (l : {l : int | l = losses m.inside m.s1 m.s3 (size m)}) :
    {t : int | is_expected m t && 0 <= t} =
  let years = Bigint.sub (Bigint.of_int m.year3) (Bigint.of_int m.year1) in
  let top = Bigint.mul (Bigint.mul 625_000_000Z (Bigint.of_int m.ahead)) (Bigint.of_int l) in
  let q = Bigint.div top years in
  ghost_ (
    valid_def m; years_fit_def m.year1 m.year2 m.year3; Threshold.losses_range m.inside m.s1 m.s3 (size m);
    let _ : {u : unit | 0Z <= top && top <= 1_048_576_000_000_000_000Z} = () in
    let _ : {u : unit | 0Z <= q && q <= top} = () in
    ());
  match Bigint.to_int_opt q with
  | Some t -> ghost_ (is_expected_def m t); t
  | None -> 0

(* {1 The whole} *)

(* A cut of an array: the steps take their arrays from [z], as Vox has no total function that makes one. *)
let[@inline] (first @ total) (z : {z : column | Iarray.length z = 200_000}) (n : {n : int | 0 <= n && n <= 200_000}) :
    {c : column | Iarray.length c = n} = Vox_iarray.sub z 0 n

let (risk_with @ total) (z : {z : column | Iarray.length z = 200_000}) (m : input) : {r : result | is_result m r} =
  if not (Threshold.is_valid m) then begin ghost_ (is_result_def m Bad_input); Bad_input end
  else begin
    let { Threshold.all; later; smallest } = Threshold.look_at m in
    ghost_ (Threshold.losses_range m.inside m.s1 m.s3 (size m));
    if all = 0 then begin ghost_ (is_result_def m No_loss); No_loss end
    else begin
      let threshold = Threshold.find m all smallest (first z 4_000) in
      let far = threshold.far in
      let c = Classes.classes far (first z far) in
      let regions = first z 30_000 in
      let thirty = first z 30 in
      let t = seen m later in
      let s = test_stage m far t in
      ghost_ (valid_def m; test_stage_def m far t; test_clean m far t (size m); Tables.ready_def s; Tables.knows_def s c);
      let test = Stage.stage s c regions thirty in
      let u = expected m all in
      let a = application_stage m far u in
      ghost_ (application_stage_def m far u; application_clean m far u (size m); Tables.ready_def a; Tables.knows_def a c);
      let application = Stage.stage a c regions thirty in
      let r = Risk { threshold; test; application } in
      ghost_ (is_stage_def s test; is_stage_def a application; is_result_def m r);
      r
    end
  end

(* [Fill.blank] stops the program when there is no memory. *)
let risk (m : input) : {r : result | is_result m r} = risk_with (Fill.blank 200_000 0) m
