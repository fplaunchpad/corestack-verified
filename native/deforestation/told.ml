(* What the program itself returns, in the words of [plain.ml], [says.ml] and [reading.ml]. Every law
   here runs [Program.run] and uses nothing of its result but the type. *)
open Values
open Risk_spec
open Format

(* {1 The file}  Which number is which, with the places written out. *)

let[@def] rec part (l : column list) (k : int) (i : int) =
  match l with [] -> 0 | c :: t -> if k = 0 then item c i else part t (k - 1) i

let (columns_say @ total) (f : file) (i : int) :
    {u : unit | match maps_of f with
      | Some m -> item m.inside i = part f.parts 0 i && item m.division i = part f.parts 1 i
        && item m.s1 i = part f.parts 2 i && item m.s2 i = part f.parts 3 i && item m.s3 i = part f.parts 4 i
        && item m.d1 i = part f.parts 5 i && item m.d2 i = part f.parts 6 i && item m.d3 i = part f.parts 7 i
      | None -> true} =
  ghost_ (maps_of_def f;
    match f.parts with
    | [a; b; c; d; e; g; h; k] ->
      let tail (l : column list) (k : int) : {u : unit | match l with [] -> true | c :: t -> part l k i = (if k = 0 then item c i else part t (k - 1) i)} = part_def l k i in
      let l7 = [k] in let l6 = h :: l7 in let l5 = g :: l6 in let l4 = e :: l5 in let l3 = d :: l4 in let l2 = c :: l3 in let l1 = b :: l2 in let l0 = a :: l1 in
      tail l0 0;
      tail l0 1; tail l1 0;
      tail l0 2; tail l1 1; tail l2 0;
      tail l0 3; tail l1 2; tail l2 1; tail l3 0;
      tail l0 4; tail l1 3; tail l2 2; tail l3 1; tail l4 0;
      tail l0 5; tail l1 4; tail l2 3; tail l3 2; tail l4 1; tail l5 0;
      tail l0 6; tail l1 5; tail l2 4; tail l3 3; tail l4 2; tail l5 1; tail l6 0;
      tail l0 7; tail l1 6; tail l2 5; tail l3 4; tail l4 3; tail l5 2; tail l6 1; tail l7 0
    | _ -> ())

type half = {v : int | -2_147_483_648 <= v && v <= 2_147_483_647}

(* The one 64-bit number with these halves: the upper one is it over 2^32, rounded down, and the lower
   one differs from it by a multiple of 2^32. *)
let[@def] halves_of (v : Bigint.t) (low : int) (high : int) =
  -9_223_372_036_854_775_808Z <= v && v <= 9_223_372_036_854_775_807Z
  && Bigint.div v 4_294_967_296Z = Bigint.of_int high && Bigint.modulo (Bigint.sub v (Bigint.of_int low)) 4_294_967_296Z = 0Z

let (wide_says @ total) (low : half) (high : half) : {u : unit | halves_of (wide low high) low high} =
  ghost_ (let l : int = low in let h : int = high in
    wide_def l h; halves_of_def (wide l h) l h;
    let v = wide l h in
    let rest = Bigint.of_int (if l < 0 then l + 4_294_967_296 else l) in
    let _ : {u : unit | v = Bigint.add (Bigint.mul 4_294_967_296Z (Bigint.of_int h)) rest && 0Z <= rest && rest < 4_294_967_296Z} = () in
    let _ : {u : unit | Bigint.div v 4_294_967_296Z = Bigint.of_int h} = () in
    let _ : {u : unit | Bigint.sub v (Bigint.of_int l) = Bigint.mul 4_294_967_296Z (Bigint.of_int (if l < 0 then h + 1 else h))} = () in
    ())

let[@def] head (f : file) (k : int) = item f.head k

(* The years are those of the file. So are [gap] and [ahead] when they are in their limits, and when
   they are not, those of the maps are not either. *)
let (settings_say @ total) (f : file) :
    {u : unit | match maps_of f with
      | Some m ->
        let gap = wide (head f 8) (head f 9) in
        let ahead = wide (head f 10) (head f 11) in
        m.year1 = wide (head f 2) (head f 3) && m.year2 = wide (head f 4) (head f 5) && m.year3 = wide (head f 6) (head f 7)
        && (Bigint.of_int m.gap = gap || ((gap < 0Z || 2Z < gap) && m.gap < 0))
        && (Bigint.of_int m.ahead = ahead || ((ahead < 1Z || 100Z < ahead) && m.ahead < 0))
      | None -> true} =
  ghost_ (maps_of_def f; word_def f 1; word_def f 2; word_def f 3; word_def f 4; word_def f 5; small_def (word f 4); small_def (word f 5);
    head_def f 2; head_def f 3; head_def f 4; head_def f 5; head_def f 6; head_def f 7; head_def f 8; head_def f 9; head_def f 10; head_def f 11)

(* {1 The answer} *)

let[@def] test_is (m : maps) (w : whole) (c : int) (g : int) (j : int) (i : int) : bool @ ghost = ghost_ (
  Reading.test_lists_are m w c g && Reading.test_lines_are m w c g j && Reading.test_densities_are m w c g i
  && Reading.test_room_are m w c g j i && Reading.test_sum_is m w)

let[@def] application_is (m : maps) (w : whole) (c : int) (g : int) (j : int) (i : int) : bool @ ghost = ghost_ (
  Reading.application_lists_are m w c g && Reading.application_lines_are m w c g j && Reading.application_densities_are m w c g i
  && Reading.application_room_are m w c g j i && Reading.application_sum_is m w)

(* For a file with the maps [m]: which status there is, and with status 0 all of the laws for class [c],
   division [g], another class [j] and pixel [i]. *)
let[@def] answer_is (m : maps) (r : result) (c : int) (g : int) (j : int) (i : int) : bool @ ghost = ghost_ (
  match r with
  | Bad_input -> not (valid m)
  | No_loss -> Plain.frame_says m && Plain.pixel_says m i && Plain.how_many (Plain.gone_13 m) (size m) = 0
  | Risk w ->
    Plain.frame_says m && Plain.pixel_says m i && 1 <= Plain.how_many (Plain.gone_13 m) (size m)
    && Plain.amounts_say_that m w && Plain.threshold_says_that m w && test_is m w c g j i && application_is m w c g j i)

let[@def] numbers_of (a : answer) : column option = match a with Spread p -> Some p.densities | No_rate | No_room -> None

(* When there is an answer, and what is written. *)
let[@def] output_is (f : file) (o : output) (c : int) (g : int) (j : int) (i : int) : bool @ ghost = ghost_ (
  let n = wide (head f 0) (head f 1) in
  let bytes = Bigint.of_int f.bytes in
  match o with
  | Too_short -> bytes < 48Z || bytes < Bigint.add 48Z (Bigint.mul 32Z n)
  | Too_long -> 48Z < bytes && Bigint.add 48Z (Bigint.mul 32Z n) < bytes
  | Unread -> 48Z <= bytes && (Iarray.length f.head <> 12 || not (all_read f))
  | Written w ->
    Iarray.length f.head = 12 && (bytes = Bigint.add 48Z (Bigint.mul 32Z n) || (n < 0Z && bytes = 48Z))
    && w.lines === lines w.result
    && w.densities === (match w.result with
        | Bad_input | No_loss -> []
        | Risk r ->
          match numbers_of r.test.answer, numbers_of r.application.answer with
          | Some a, Some b -> [a; b]
          | Some a, None | None, Some a -> [a]
          | None, None -> [])
    && (match maps_of f with
        | Some m -> Plain.one_length (size m) m && (Bigint.of_int (size m) = n || (n < 0Z && size m = 0))
          && (i < 0 || size m <= i || answer_is m w.result c g j i)
        | None -> false))

(* All of it for what the program returns. *)
let (run_says @ total) (space : {z : column | Iarray.length z = 200_000}) (f : file) (c : Tables.cls) (g : Says.division) (j : Tables.cls) (i : int) :
    {o : output | output_is f o c g j i} =
  let o = Program.run space f in
  ghost_ (is_output_def f o; output_is_def f o c g j i; word_def f 0; full_length_def (word f 0); head_def f 0; head_def f 1; all_read_def f;
    match o, maps_of f with
    | Written w, Some m ->
      let r = w.result in
      densities_def r; one_size_def m; full_length_def (Bigint.of_int (size m)); Plain.one_length_def (size m) m; answer_is_def m r c g j i;
      Plain.status_says m r;
      (match r with
       | Risk v -> with_stage_def v.application []; with_stage_def v.test (with_stage v.application []); numbers_of_def v.test.answer; numbers_of_def v.application.answer
       | _ -> ());
      if 0 <= i && i < size m then
        (match r with
         | Bad_input -> ()
         | No_loss -> Plain.valid_says m i
         | Risk v ->
           Plain.valid_says m i; Plain.amounts_say m v; Plain.threshold_says m v; test_is_def m v c g j i; application_is_def m v c g j i;
           Reading.test_lists m v c g; Reading.test_lines m v c g j; Reading.test_densities m v c g i; Reading.test_room m v c g j i; Reading.test_sum m v;
           Reading.application_lists m v c g; Reading.application_lines m v c g j; Reading.application_densities m v c g i;
           Reading.application_room m v c g j i; Reading.application_sum m v)
      else ()
    | _ -> ());
  o

let[@def] proportional (a : answer) (c : int) (g : int) (e : int) (h : int) =
  match a with No_rate | No_room -> true | Spread p -> Says.in_proportion_that p c g e h

(* The densities of any two regions of a stage are as their rates, as [Says.in_proportion] has it. *)
let (run_proportional @ total) (space : {z : column | Iarray.length z = 200_000}) (f : file) (c : Tables.cls) (g : Says.division) (e : Tables.cls) (h : Says.division) :
    {o : output | match o with
      | Written { result = Risk w; _ } -> proportional w.test.answer c g e h && proportional w.application.answer c g e h
      | _ -> true} =
  let o = Program.run space f in
  ghost_ (is_output_def f o;
    match o, maps_of f with
    | Written { result = Risk w; _ }, Some m ->
      Says.stages_of m w; let far = w.threshold.far in
      let s = test_stage m far w.test.total in let a = application_stage m far w.application.total in
      is_stage_def s w.test; is_stage_def a w.application; proportional_def w.test.answer c g e h; proportional_def w.application.answer c g e h;
      (match w.test.answer with Spread p -> Says.in_proportion s p c g e h | _ -> ());
      (match w.application.answer with Spread p -> Says.in_proportion a p c g e h | _ -> ())
    | _ -> ());
  o

(* {1 The refusals}  For each there is something in the input that is the reason. *)

type 'a because = { output : output; it : 'a option @@ ghost }

(* With status 1: a pixel that is outside section 2, when the figures of the whole map are inside it. *)
let (refused_input @ total) (space : {z : column | Iarray.length z = 200_000}) (f : file) :
    {b : int because | match b.output, maps_of f with
      | Written { result = Bad_input; _ }, Some m ->
        not (Plain.frame_says m) || (match b.it with Some i -> 0 <= i && i < size m && not (Plain.pixel_says m i) | None -> false)
      | _ -> true} =
  let output = Program.run space f in
  { output; it = ghost_ (is_output_def f output;
    match output, maps_of f with
    | Written { result = Bad_input; _ }, Some m -> Plain.status_says m Bad_input; if Plain.frame_says m then Some (Plain.refused_input m) else None
    | _ -> None) }

(* With status 3: a region with forest and without any rate, against any class [j]. *)
let (refused_test @ total) (space : {z : column | Iarray.length z = 200_000}) (f : file) (j : (Tables.region -> Tables.cls) @ total) :
    {b : Tables.region because | match b.output, maps_of f with
      | Written { result = Risk { test = { answer = No_rate; _ }; threshold; _ }; _ }, Some m ->
        (match b.it with
         | Some q ->
           let c = class_in q in let g = division_in q in
           1 <= Plain.how_many ((((Plain.test_forest m) threshold.far) c) g) (size m) && Reading.test_rate_is m threshold.far c g (j q) None
         | None -> false)
      | _ -> true} =
  let output = Program.run space f in
  { output; it = ghost_ (is_output_def f output;
    match output, maps_of f with
    | Written { result = Risk w; _ }, Some m ->
      (match w.test.answer with
       | No_rate -> let q = Reading.test_no_rate m w in Tables.region_back q; let _ = Reading.test_rate m w (class_in q) (division_in q) (j q) in Some q
       | _ -> None)
    | _ -> None) }

(* The same for the application. *)
let (refused_application @ total) (space : {z : column | Iarray.length z = 200_000}) (f : file) (j : (Tables.region -> Tables.cls) @ total) :
    {b : Tables.region because | match b.output, maps_of f with
      | Written { result = Risk { application = { answer = No_rate; _ }; threshold; _ }; _ }, Some m ->
        (match b.it with
         | Some q ->
           let c = class_in q in let g = division_in q in
           1 <= Plain.how_many ((((Plain.application_forest m) threshold.far) c) g) (size m) && Reading.application_rate_is m threshold.far c g (j q) None
         | None -> false)
      | _ -> true} =
  let output = Program.run space f in
  { output; it = ghost_ (is_output_def f output;
    match output, maps_of f with
    | Written { result = Risk w; _ }, Some m ->
      (match w.application.answer with
       | No_rate -> let q = Reading.application_no_rate m w in Tables.region_back q; let _ = Reading.application_rate m w (class_in q) (division_in q) (j q) in Some q
       | _ -> None)
    | _ -> None) }

(* {1 The lines, written out}  With names, order and numbers: two entries in each list of the test and
   status 0; then the application with status 3 or 4, of which only the lists and T are given. *)

let (written_out @ total) (t : threshold) (e1 : entry) (e2 : entry) (p1 : spot) (p2 : spot) (o1 : outcome) (o2 : outcome) (total : int) (sum : int)
    (p : {p : spread | p.outcomes === [o1; o2]}) (room : bool) :
    {u : unit | (let test = { fitted = [e1; e2]; asked = [p1; p2]; total; answer = Spread p } in
      let application = { fitted = [e1]; asked = [p1]; total = sum; answer = (if room then No_rate else No_room) } in
      let r = Risk { threshold = t; test; application } in
      densities r === [p.densities]
      && lines r === [
        { name = "status"; numbers = [0] }; { name = "N"; numbers = [t.far] };
        { name = "test.status"; numbers = [0] }; { name = "test.T"; numbers = [total] };
        { name = "test.table"; numbers = [e1.cls; e1.div; e1.losses; e1.counted] }; { name = "test.table"; numbers = [e2.cls; e2.div; e2.losses; e2.counted] };
        { name = "test.region"; numbers = [p1.in_class; p1.in_division; p1.pixels] }; { name = "test.region"; numbers = [p2.in_class; p2.in_division; p2.pixels] };
        { name = "test.density"; numbers = [o1.o_class; o1.o_division; o1.o_origin; o1.o_lost; o1.o_counted; o1.o_density] };
        { name = "test.density"; numbers = [o2.o_class; o2.o_division; o2.o_origin; o2.o_lost; o2.o_counted; o2.o_density] };
        { name = "test.rest"; numbers = [p.rest] };
        { name = "application.status"; numbers = [if room then 3 else 4] }; { name = "application.T"; numbers = [sum] };
        { name = "application.table"; numbers = [e1.cls; e1.div; e1.losses; e1.counted] };
        { name = "application.region"; numbers = [p1.in_class; p1.in_division; p1.pixels] } ]
      && lines Bad_input === [{ name = "status"; numbers = [1] }] && lines No_loss === [{ name = "status"; numbers = [2] }])} =
  ghost_ (
    let test = { fitted = [e1; e2]; asked = [p1; p2]; total; answer = Spread p } in
    let application = { fitted = [e1]; asked = [p1]; total = sum; answer = (if room then No_rate else No_room) } in
    let r = Risk { threshold = t; test; application } in
    let a = { status = "application.status"; t = "application.T"; table = "application.table"; region = "application.region"; density = "application.density"; rest = "application.rest" } in
    let b = { status = "test.status"; t = "test.T"; table = "test.table"; region = "test.region"; density = "test.density"; rest = "test.rest" } in
    densities_def r; with_stage_def application []; with_stage_def test [];
    lines_def r; lines_def Bad_input; lines_def No_loss;
    stage_lines_def a application []; region_lines_def a.region [p1] []; region_lines_def a.region [] [];
    table_lines_def a.table [e1] (region_lines a.region [p1] []); table_lines_def a.table [] (region_lines a.region [p1] []);
    let later = stage_lines a application [] in
    let last = { name = b.rest; numbers = [p.rest] } :: later in
    stage_lines_def b test later;
    density_lines_def b.density [o1; o2] last; density_lines_def b.density [o2] last; density_lines_def b.density [] last;
    let l = density_lines b.density [o1; o2] last in
    region_lines_def b.region [p1; p2] l; region_lines_def b.region [p2] l; region_lines_def b.region [] l;
    let k = region_lines b.region [p1; p2] l in
    table_lines_def b.table [e1; e2] k; table_lines_def b.table [e2] k; table_lines_def b.table [] k)
