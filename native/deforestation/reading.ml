(* The results read from the input alone, for each of the two stages with its own years written out.

   For a class c, a division g and a pixel i. The counts are those of [Plain], over the columns of
   the input. The other figures of a stage are in [Says], in counts that [Plain.test_figures] and
   [Plain.application_figures] turn into the same numbers of pixels. *)
open Values
open Risk_spec
open Tables

(* The lists of the test, with every status of the two stages. *)
let (test_lists @ total) (m : maps) (w : {w : whole | is_result m (Risk w)}) (c : cls) (g : Says.division) :
    {u : unit | (let far = w.threshold.far in
      let a = Plain.how_many ((((Plain.test_counted m) far) c) g) (size m) in
      let l = Plain.how_many ((((Plain.test_lost m) far) c) g) (size m) in
      let n = Plain.how_many ((((Plain.test_forest m) far) c) g) (size m) in
      Says.line_of c g w.test.fitted === (if 1 <= a then Some { cls = c; div = g; losses = l; counted = a } else None)
      && Says.spot_of c g w.test.asked === (if 1 <= n then Some { in_class = c; in_division = g; pixels = n } else None)
      && Says.rising 0 w.test.fitted && Says.spots_rise 0 w.test.asked)} =
  ghost_ (Says.stages_of m w; let far = w.threshold.far in let t = w.test.total in
    test_stage_def m far t; Says.lists_say (test_stage m far t) w.test c g; Plain.test_figures m far t c g)

(* The density of a pixel of the test. *)
let (test_densities @ total) (m : maps) (w : {w : whole | is_result m (Risk w)}) (c : cls) (g : Says.division) (i : {i : int | 0 <= i && i < size m}) :
    {u : unit | match w.test.answer with
      | No_rate | No_room -> true
      | Spread p -> (let d = item p.densities i in
        Iarray.length p.densities = size m
        && (if item m.inside i = 0 || item m.s2 i = -1 then d = -1
            else if item m.s2 i = 0 then d = 0
            else item m.division i <> g || not (Plain.in_class w.threshold.far (item m.d2 i) c)
              || (match Says.outcome_of c g p.outcomes with Some o -> d = o.o_density | None -> false)))} =
  ghost_ (Says.stages_of m w; let far = w.threshold.far in let t = w.test.total in let s = test_stage m far t in
    test_stage_def m far t; is_stage_def s w.test; Plain.valid_says m i; Plain.pixel_says_def m i; Plain.year_says_def (item m.s2 i) (item m.d2 i);
    Plain.test_pixel m far t c g i; Plain.test_forest_def m far c g i;
    match w.test.answer with
    | Spread p -> is_spread_def s p; Says.pixel_says s p i c g
    | _ -> ())

(* The test is refused with status 3 when a region has forest at the start of the prediction, and no
   counted pixel of its class in any division, with [gap] = 0. With another [gap] it is refused only
   when no class at all has a counted pixel, and then always. *)
let (test_refused @ total) (m : maps) (w : {w : whole | is_result m (Risk w)}) (c : cls)
    (g : {g : Says.division | (let far = w.threshold.far in
      1 <= Plain.how_many ((((Plain.test_forest m) far) c) g) (size m) && Plain.how_many (((Plain.test_counted_class m) far) c) (size m) < 1)})
    (none : ((j : cls) -> {u : unit | m.gap = 0 || (let c = j in let far = w.threshold.far in Plain.how_many (((Plain.test_counted_class m) far) c) (size m) < 1)}) @ total) :
    {u : unit | match w.test.answer with No_rate -> true | _ -> false} =
  ghost_ (Says.stages_of m w; let far = w.threshold.far in let t = w.test.total in let s = test_stage m far t in
    test_stage_def m far t; Plain.test_figures m far t c g;
    Meaning.region_within s c g;
    Says.must_refuse s w.test c g (fun j -> none j; Plain.test_figures m far t j 0))

(* The lists of the application, with every status of the two stages. *)
let (application_lists @ total) (m : maps) (w : {w : whole | is_result m (Risk w)}) (c : cls) (g : Says.division) :
    {u : unit | (let far = w.threshold.far in
      let a = Plain.how_many ((((Plain.application_counted m) far) c) g) (size m) in
      let l = Plain.how_many ((((Plain.application_lost m) far) c) g) (size m) in
      let n = Plain.how_many ((((Plain.application_forest m) far) c) g) (size m) in
      Says.line_of c g w.application.fitted === (if 1 <= a then Some { cls = c; div = g; losses = l; counted = a } else None)
      && Says.spot_of c g w.application.asked === (if 1 <= n then Some { in_class = c; in_division = g; pixels = n } else None)
      && Says.rising 0 w.application.fitted && Says.spots_rise 0 w.application.asked)} =
  ghost_ (Says.stages_of m w; let far = w.threshold.far in let t = w.application.total in
    application_stage_def m far t; Says.lists_say (application_stage m far t) w.application c g; Plain.application_figures m far t c g)

(* The density of a pixel of the application. *)
let (application_densities @ total) (m : maps) (w : {w : whole | is_result m (Risk w)}) (c : cls) (g : Says.division) (i : {i : int | 0 <= i && i < size m}) :
    {u : unit | match w.application.answer with
      | No_rate | No_room -> true
      | Spread p -> (let d = item p.densities i in
        Iarray.length p.densities = size m
        && (if item m.inside i = 0 || item m.s3 i = -1 then d = -1
            else if item m.s3 i = 0 then d = 0
            else item m.division i <> g || not (Plain.in_class w.threshold.far (item m.d3 i) c)
              || (match Says.outcome_of c g p.outcomes with Some o -> d = o.o_density | None -> false)))} =
  ghost_ (Says.stages_of m w; let far = w.threshold.far in let t = w.application.total in let s = application_stage m far t in
    application_stage_def m far t; is_stage_def s w.application; Plain.valid_says m i; Plain.pixel_says_def m i; Plain.year_says_def (item m.s3 i) (item m.d3 i);
    Plain.application_pixel m far t c g i; Plain.application_forest_def m far c g i;
    match w.application.answer with
    | Spread p -> is_spread_def s p; Says.pixel_says s p i c g
    | _ -> ())

(* The application is refused with status 3 when a region has forest at the start of the prediction, and no
   counted pixel of its class in any division, with [gap] = 0. With another [gap] it is refused only
   when no class at all has a counted pixel, and then always. *)
let (application_refused @ total) (m : maps) (w : {w : whole | is_result m (Risk w)}) (c : cls)
    (g : {g : Says.division | (let far = w.threshold.far in
      1 <= Plain.how_many ((((Plain.application_forest m) far) c) g) (size m) && Plain.how_many (((Plain.application_counted_class m) far) c) (size m) < 1)})
    (none : ((j : cls) -> {u : unit | m.gap = 0 || (let c = j in let far = w.threshold.far in Plain.how_many (((Plain.application_counted_class m) far) c) (size m) < 1)}) @ total) :
    {u : unit | match w.application.answer with No_rate -> true | _ -> false} =
  ghost_ (Says.stages_of m w; let far = w.threshold.far in let t = w.application.total in let s = application_stage m far t in
    application_stage_def m far t; Plain.application_figures m far t c g;
    Meaning.region_within s c g;
    Says.must_refuse s w.application c g (fun j -> none j; Plain.application_figures m far t j 0))
