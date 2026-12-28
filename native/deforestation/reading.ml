(* The results read from the input alone, for each of the two stages with its own years written out.

   For a class c, a division g and a pixel i. The counts are those of [Plain], over the columns of
   the input, and [gap] is the one of the input. *)
open Values
open Risk_spec
open Tables

(* The lists of the test, with every status of the two stages. *)
let[@def] test_lists_are (m : maps) (w : whole) (c : int) (g : int) : bool @ ghost = ghost_ (
  (let far = w.threshold.far in
    let a = Plain.how_many ((((Plain.test_counted m) far) c) g) (size m) in
    let l = Plain.how_many ((((Plain.test_lost m) far) c) g) (size m) in
    let n = Plain.how_many ((((Plain.test_forest m) far) c) g) (size m) in
    Says.line_of c g w.test.fitted === (if 1 <= a then Some { cls = c; div = g; losses = l; counted = a } else None)
    && Says.spot_of c g w.test.asked === (if 1 <= n then Some { in_class = c; in_division = g; pixels = n } else None)
    && Says.rising 0 w.test.fitted && Says.spots_rise 0 w.test.asked))

let (test_lists @ total) (m : maps) (w : {w : whole | is_result m (Risk w)}) (c : cls) (g : Says.division) :
    {u : unit | test_lists_are m w c g} =
  ghost_ (test_lists_are_def m w c g; Says.stages_of m w; let far = w.threshold.far in let t = w.test.total in
    test_stage_def m far t; Says.lists_say (test_stage m far t) w.test c g; Plain.test_figures m far t c g)

(* The density of a pixel of the test. *)
let[@def] test_densities_are (m : maps) (w : whole) (c : int) (g : int) (i : int) : bool @ ghost = ghost_ (
  match w.test.answer with
    | No_rate | No_room -> true
    | Spread p -> (let d = item p.densities i in
      Iarray.length p.densities = size m
      && (if item m.inside i = 0 || item m.s2 i = -1 then d = -1
          else if item m.s2 i = 0 then d = 0
          else item m.division i <> g || not (Plain.in_class w.threshold.far (item m.d2 i) c)
            || (match Says.outcome_of c g p.outcomes with Some o -> d = o.o_density | None -> false))))

let (test_densities @ total) (m : maps) (w : {w : whole | is_result m (Risk w)}) (c : cls) (g : Says.division) (i : {i : int | 0 <= i && i < size m}) :
    {u : unit | test_densities_are m w c g i} =
  ghost_ (test_densities_are_def m w c g i; Says.stages_of m w; let far = w.threshold.far in let t = w.test.total in let s = test_stage m far t in
    test_stage_def m far t; is_stage_def s w.test; Plain.valid_says m i; Plain.pixel_says_def m i; Plain.year_says_def (item m.s2 i) (item m.d2 i);
    Plain.test_pixel m far t c g i; Plain.test_forest_def m far c g i;
    match w.test.answer with
    | Spread p -> is_spread_def s p; Says.pixel_says s p i c g
    | _ -> ())

(* The rate [f] of region (c, g) of the test in the columns of the input, against any other class
   [j]: the one of its own counted pixels; or else the one of its class in all divisions; or else, when
   [gap] is not 0, the one of the class that stands in. There is none only when these have no pixel. *)
let[@def] test_rate_is (m : maps) (far : int) (c : int) (g : int) (j : int) (f : rate option) =
  let own = Plain.how_many ((((Plain.test_counted m) far) c) g) (size m) in
  let all = Plain.how_many (((Plain.test_counted_class m) far) c) (size m) in
  let other = Plain.how_many (((Plain.test_counted_class m) far) j) (size m) in
  match f with
  | None -> own < 1 && all < 1 && (m.gap = 0 || other < 1)
  | Some f ->
    if 1 <= own then f.origin = c && f.hit = Plain.how_many ((((Plain.test_lost m) far) c) g) (size m) && f.out_of = own
    else
      f.hit = Plain.how_many (((Plain.test_lost_class m) far) f.origin) (size m)
      && f.out_of = Plain.how_many (((Plain.test_counted_class m) far) f.origin) (size m)
      && 1 <= f.out_of && 1 <= f.origin && f.origin <= 30
      && (if 1 <= all then f.origin = c
          else f.origin <> c && (m.gap = 1 || m.gap = 2) && (other < 1 || Says.stands_in m.gap c f.origin j))

let (test_rate @ total) (m : maps) (w : {w : whole | is_result m (Risk w)}) (c : cls) (g : Says.division) (j : cls) :
    {f : rate option | f === rate_of (test_stage m w.threshold.far w.test.total) (number c g) && test_rate_is m w.threshold.far c g j f} @ ghost =
  ghost_ (Says.stages_of m w; let far = w.threshold.far in let t = w.test.total in let s = test_stage m far t in
    test_stage_def m far t; valid_def m; Says.rate_line s c g j; Plain.test_figures m far t c g; Plain.test_figures m far t j 0;
    let f = rate_of s (number c g) in
    test_rate_is_def m far c g j f;
    (match f with
     | Some f -> Says.rate_says_def s c g f.origin f.hit f.out_of; let e = f.origin in if 1 <= e && e <= 30 then Plain.test_figures m far t e 0 else ()
     | None -> ());
    f)

(* The lines of the test with status 0: one for each region of its prediction, with that rate. *)
let[@def] test_lines_are (m : maps) (w : whole) (c : int) (g : int) (j : int) : bool @ ghost = ghost_ (
  match w.test.answer with
    | No_rate | No_room -> true
    | Spread p ->
      let forest = Plain.how_many ((((Plain.test_forest m) w.threshold.far) c) g) (size m) in
      Says.spots_in p.outcomes === w.test.asked
      && (match Says.outcome_of c g p.outcomes with
          | Some o -> 1 <= forest && o.o_pixels = forest && 0 <= o.o_density && o.o_density <= 25_000 * 25_000
            && test_rate_is m w.threshold.far c g j (Some { origin = o.o_origin; hit = o.o_lost; out_of = o.o_counted })
          | None -> forest < 1))

let (test_lines @ total) (m : maps) (w : {w : whole | is_result m (Risk w)}) (c : cls) (g : Says.division) (j : cls) :
    {u : unit | test_lines_are m w c g j} =
  ghost_ (test_lines_are_def m w c g j; Says.stages_of m w; let far = w.threshold.far in let t = w.test.total in let s = test_stage m far t in
    test_stage_def m far t; is_stage_def s w.test; Plain.test_figures m far t c g;
    match w.test.answer with
    | Spread p -> is_spread_def s p; let _ = test_rate m w c g j in Says.line_says s p c g j; Says.outcomes_say s p.level 0 p.outcomes c g
    | _ -> ())

(* {2 Status 3 of the test}  It is there exactly when a region has forest at the start of the
   prediction and none of the rates above. [test_no_rate] gives such a region, and [test_rate]
   says what it means. Without status 3 there is none, which [test_room] says. *)
let (test_no_rate @ total) (m : maps) (w : {w : whole | is_result m (Risk w) && (match w.test.answer with No_rate -> true | _ -> false)}) :
    {q : region | 1 <= Plain.how_many ((((Plain.test_forest m) w.threshold.far) (class_in q)) (division_in q)) (size m)
      && rate_of (test_stage m w.threshold.far w.test.total) (number (class_in q) (division_in q)) === None} @ ghost =
  ghost_ (Says.stages_of m w; let far = w.threshold.far in let t = w.test.total in let s = test_stage m far t in
    let q = Says.refused_region s w.test in
    region_back q; Plain.test_figures m far t (class_in q) (division_in q); Says.without_rate_def s q; q)

(* {2 Status 4 of the test}  Without status 3 every region has a rate [f], and status 4 is
   there exactly when T is more than P for each pixel that can take loss: a pixel with forest at the start
   of the prediction whose region has lost pixels in its rate. *)
let[@def] test_room_are (m : maps) (w : whole) (c : int) (g : int) (j : int) (i : int) : bool @ ghost = ghost_ (
  let far = w.threshold.far in
    let f = rate_of (test_stage m far w.test.total) (number c g) in
    let takes = Says.can_take (test_stage m far w.test.total) in
    let most = Bigint.mul (Bigint.mul 25_000Z 25_000Z) (Bigint.of_int (Plain.how_many takes (size m))) in
    (match w.test.answer with
     | No_rate -> true
     | No_room -> most < Bigint.of_int w.test.total
     | Spread _ -> Bigint.of_int w.test.total <= most)
    && test_rate_is m far c g j f
    && (match w.test.answer, f with
        | (No_room | Spread _), None -> Plain.how_many ((((Plain.test_forest m) far) c) g) (size m) < 1
        | _ -> true)
    && (item m.inside i <> 1 || item m.s2 i <> 1 || item m.division i <> g || not (Plain.in_class far (item m.d2 i) c)
        || takes i = (match f with Some f -> 0 < f.hit | None -> false))
    && ((item m.inside i = 1 && item m.s2 i = 1) || not (takes i)))

let (test_room @ total) (m : maps) (w : {w : whole | is_result m (Risk w)}) (c : cls) (g : Says.division) (j : cls) (i : {i : int | 0 <= i && i < size m}) :
    {u : unit | test_room_are m w c g j i} =
  ghost_ (test_room_are_def m w c g j i; Says.stages_of m w; let far = w.threshold.far in let t = w.test.total in let s = test_stage m far t in
    test_stage_def m far t; Says.room_says s w.test; Says.can_take_def s i; Plain.test_pixel m far t c g i; Plain.test_forest_def m far c g i;
    is_stage_def s w.test; Plain.test_figures m far t c g;
    let _ = region c g in
    (if 1 <= pixels_of s (number c g) && not (no_rate s 0) then Stage.has_rate s 0 (number c g) else ());
    let _ = test_rate m w c g j in ())

(* The densities of the test without the -1, and [rest], add up to T. [rest] is 0 or less than 1 mm2 for
   each pixel with forest at the start of the prediction. *)
let[@def] test_grows : maps @ immutable total -> (int -> bool) @ total stateless = fun m i -> item m.inside i = 1 && item m.s2 i = 1

let[@def] test_sum_is (m : maps) (w : whole) : bool @ ghost = ghost_ (
  match w.test.answer with
  | No_rate | No_room -> true
  | Spread p ->
    Says.poured p.densities (size m) + p.rest = w.test.total && 0 <= p.rest && (p.rest = 0 || p.rest < Plain.how_many (test_grows m) (size m)))

let (test_sum @ total) (m : maps) (w : {w : whole | is_result m (Risk w)}) : {u : unit | test_sum_is m w} =
  ghost_ (test_sum_is_def m w; Says.stages_of m w; let s = test_stage m w.threshold.far w.test.total in
    test_stage_def m w.threshold.far w.test.total; Says.all_says s w.test;
    Plain.same_number (Says.forest s) (test_grows m) (size m) (fun i -> Says.forest_def s i; test_grows_def m i))

(* The lists of the application, with every status of the two stages. *)
let[@def] application_lists_are (m : maps) (w : whole) (c : int) (g : int) : bool @ ghost = ghost_ (
  (let far = w.threshold.far in
    let a = Plain.how_many ((((Plain.application_counted m) far) c) g) (size m) in
    let l = Plain.how_many ((((Plain.application_lost m) far) c) g) (size m) in
    let n = Plain.how_many ((((Plain.application_forest m) far) c) g) (size m) in
    Says.line_of c g w.application.fitted === (if 1 <= a then Some { cls = c; div = g; losses = l; counted = a } else None)
    && Says.spot_of c g w.application.asked === (if 1 <= n then Some { in_class = c; in_division = g; pixels = n } else None)
    && Says.rising 0 w.application.fitted && Says.spots_rise 0 w.application.asked))

let (application_lists @ total) (m : maps) (w : {w : whole | is_result m (Risk w)}) (c : cls) (g : Says.division) :
    {u : unit | application_lists_are m w c g} =
  ghost_ (application_lists_are_def m w c g; Says.stages_of m w; let far = w.threshold.far in let t = w.application.total in
    application_stage_def m far t; Says.lists_say (application_stage m far t) w.application c g; Plain.application_figures m far t c g)

(* The density of a pixel of the application. *)
let[@def] application_densities_are (m : maps) (w : whole) (c : int) (g : int) (i : int) : bool @ ghost = ghost_ (
  match w.application.answer with
    | No_rate | No_room -> true
    | Spread p -> (let d = item p.densities i in
      Iarray.length p.densities = size m
      && (if item m.inside i = 0 || item m.s3 i = -1 then d = -1
          else if item m.s3 i = 0 then d = 0
          else item m.division i <> g || not (Plain.in_class w.threshold.far (item m.d3 i) c)
            || (match Says.outcome_of c g p.outcomes with Some o -> d = o.o_density | None -> false))))

let (application_densities @ total) (m : maps) (w : {w : whole | is_result m (Risk w)}) (c : cls) (g : Says.division) (i : {i : int | 0 <= i && i < size m}) :
    {u : unit | application_densities_are m w c g i} =
  ghost_ (application_densities_are_def m w c g i; Says.stages_of m w; let far = w.threshold.far in let t = w.application.total in let s = application_stage m far t in
    application_stage_def m far t; is_stage_def s w.application; Plain.valid_says m i; Plain.pixel_says_def m i; Plain.year_says_def (item m.s3 i) (item m.d3 i);
    Plain.application_pixel m far t c g i; Plain.application_forest_def m far c g i;
    match w.application.answer with
    | Spread p -> is_spread_def s p; Says.pixel_says s p i c g
    | _ -> ())

(* The rate [f] of region (c, g) of the application in the columns of the input, against any other class
   [j]: the one of its own counted pixels; or else the one of its class in all divisions; or else, when
   [gap] is not 0, the one of the class that stands in. There is none only when these have no pixel. *)
let[@def] application_rate_is (m : maps) (far : int) (c : int) (g : int) (j : int) (f : rate option) =
  let own = Plain.how_many ((((Plain.application_counted m) far) c) g) (size m) in
  let all = Plain.how_many (((Plain.application_counted_class m) far) c) (size m) in
  let other = Plain.how_many (((Plain.application_counted_class m) far) j) (size m) in
  match f with
  | None -> own < 1 && all < 1 && (m.gap = 0 || other < 1)
  | Some f ->
    if 1 <= own then f.origin = c && f.hit = Plain.how_many ((((Plain.application_lost m) far) c) g) (size m) && f.out_of = own
    else
      f.hit = Plain.how_many (((Plain.application_lost_class m) far) f.origin) (size m)
      && f.out_of = Plain.how_many (((Plain.application_counted_class m) far) f.origin) (size m)
      && 1 <= f.out_of && 1 <= f.origin && f.origin <= 30
      && (if 1 <= all then f.origin = c
          else f.origin <> c && (m.gap = 1 || m.gap = 2) && (other < 1 || Says.stands_in m.gap c f.origin j))

let (application_rate @ total) (m : maps) (w : {w : whole | is_result m (Risk w)}) (c : cls) (g : Says.division) (j : cls) :
    {f : rate option | f === rate_of (application_stage m w.threshold.far w.application.total) (number c g) && application_rate_is m w.threshold.far c g j f} @ ghost =
  ghost_ (Says.stages_of m w; let far = w.threshold.far in let t = w.application.total in let s = application_stage m far t in
    application_stage_def m far t; valid_def m; Says.rate_line s c g j; Plain.application_figures m far t c g; Plain.application_figures m far t j 0;
    let f = rate_of s (number c g) in
    application_rate_is_def m far c g j f;
    (match f with
     | Some f -> Says.rate_says_def s c g f.origin f.hit f.out_of; let e = f.origin in if 1 <= e && e <= 30 then Plain.application_figures m far t e 0 else ()
     | None -> ());
    f)

(* The lines of the application with status 0: one for each region of its prediction, with that rate. *)
let[@def] application_lines_are (m : maps) (w : whole) (c : int) (g : int) (j : int) : bool @ ghost = ghost_ (
  match w.application.answer with
    | No_rate | No_room -> true
    | Spread p ->
      let forest = Plain.how_many ((((Plain.application_forest m) w.threshold.far) c) g) (size m) in
      Says.spots_in p.outcomes === w.application.asked
      && (match Says.outcome_of c g p.outcomes with
          | Some o -> 1 <= forest && o.o_pixels = forest && 0 <= o.o_density && o.o_density <= 25_000 * 25_000
            && application_rate_is m w.threshold.far c g j (Some { origin = o.o_origin; hit = o.o_lost; out_of = o.o_counted })
          | None -> forest < 1))

let (application_lines @ total) (m : maps) (w : {w : whole | is_result m (Risk w)}) (c : cls) (g : Says.division) (j : cls) :
    {u : unit | application_lines_are m w c g j} =
  ghost_ (application_lines_are_def m w c g j; Says.stages_of m w; let far = w.threshold.far in let t = w.application.total in let s = application_stage m far t in
    application_stage_def m far t; is_stage_def s w.application; Plain.application_figures m far t c g;
    match w.application.answer with
    | Spread p -> is_spread_def s p; let _ = application_rate m w c g j in Says.line_says s p c g j; Says.outcomes_say s p.level 0 p.outcomes c g
    | _ -> ())

(* {2 Status 3 of the application}  It is there exactly when a region has forest at the start of the
   prediction and none of the rates above. [application_no_rate] gives such a region, and [application_rate]
   says what it means. Without status 3 there is none, which [application_room] says. *)
let (application_no_rate @ total) (m : maps) (w : {w : whole | is_result m (Risk w) && (match w.application.answer with No_rate -> true | _ -> false)}) :
    {q : region | 1 <= Plain.how_many ((((Plain.application_forest m) w.threshold.far) (class_in q)) (division_in q)) (size m)
      && rate_of (application_stage m w.threshold.far w.application.total) (number (class_in q) (division_in q)) === None} @ ghost =
  ghost_ (Says.stages_of m w; let far = w.threshold.far in let t = w.application.total in let s = application_stage m far t in
    let q = Says.refused_region s w.application in
    region_back q; Plain.application_figures m far t (class_in q) (division_in q); Says.without_rate_def s q; q)

(* {2 Status 4 of the application}  Without status 3 every region has a rate [f], and status 4 is
   there exactly when T is more than P for each pixel that can take loss: a pixel with forest at the start
   of the prediction whose region has lost pixels in its rate. *)
let[@def] application_room_are (m : maps) (w : whole) (c : int) (g : int) (j : int) (i : int) : bool @ ghost = ghost_ (
  let far = w.threshold.far in
    let f = rate_of (application_stage m far w.application.total) (number c g) in
    let takes = Says.can_take (application_stage m far w.application.total) in
    let most = Bigint.mul (Bigint.mul 25_000Z 25_000Z) (Bigint.of_int (Plain.how_many takes (size m))) in
    (match w.application.answer with
     | No_rate -> true
     | No_room -> most < Bigint.of_int w.application.total
     | Spread _ -> Bigint.of_int w.application.total <= most)
    && application_rate_is m far c g j f
    && (match w.application.answer, f with
        | (No_room | Spread _), None -> Plain.how_many ((((Plain.application_forest m) far) c) g) (size m) < 1
        | _ -> true)
    && (item m.inside i <> 1 || item m.s3 i <> 1 || item m.division i <> g || not (Plain.in_class far (item m.d3 i) c)
        || takes i = (match f with Some f -> 0 < f.hit | None -> false))
    && ((item m.inside i = 1 && item m.s3 i = 1) || not (takes i)))

let (application_room @ total) (m : maps) (w : {w : whole | is_result m (Risk w)}) (c : cls) (g : Says.division) (j : cls) (i : {i : int | 0 <= i && i < size m}) :
    {u : unit | application_room_are m w c g j i} =
  ghost_ (application_room_are_def m w c g j i; Says.stages_of m w; let far = w.threshold.far in let t = w.application.total in let s = application_stage m far t in
    application_stage_def m far t; Says.room_says s w.application; Says.can_take_def s i; Plain.application_pixel m far t c g i; Plain.application_forest_def m far c g i;
    is_stage_def s w.application; Plain.application_figures m far t c g;
    let _ = region c g in
    (if 1 <= pixels_of s (number c g) && not (no_rate s 0) then Stage.has_rate s 0 (number c g) else ());
    let _ = application_rate m w c g j in ())

(* The densities of the application without the -1, and [rest], add up to T. [rest] is 0 or less than 1 mm2 for
   each pixel with forest at the start of the prediction. *)
let[@def] application_grows : maps @ immutable total -> (int -> bool) @ total stateless = fun m i -> item m.inside i = 1 && item m.s3 i = 1

let[@def] application_sum_is (m : maps) (w : whole) : bool @ ghost = ghost_ (
  match w.application.answer with
  | No_rate | No_room -> true
  | Spread p ->
    Says.poured p.densities (size m) + p.rest = w.application.total && 0 <= p.rest && (p.rest = 0 || p.rest < Plain.how_many (application_grows m) (size m)))

let (application_sum @ total) (m : maps) (w : {w : whole | is_result m (Risk w)}) : {u : unit | application_sum_is m w} =
  ghost_ (application_sum_is_def m w; Says.stages_of m w; let s = application_stage m w.threshold.far w.application.total in
    application_stage_def m w.threshold.far w.application.total; Says.all_says s w.application;
    Plain.same_number (Says.forest s) (application_grows m) (size m) (fun i -> Says.forest_def s i; application_grows_def m i))
