(* The question of section 3 of rule_10.md and how a line says it. Definition, and shared by both statements: [crop_words] is the format, and the laws say that [crop_in]
   finds the question of a line exactly when the line is [crop_words] for it. Sensors, images and stored numbers are those of native/image_chains, the images of MODIS
   those of native/image_fits. *)
open Bigint
open Word_spec
open Asked_spec
open Chain_spec

(* A centre has one stored number for each date. *)
type one_centre = { kind : t; numbers : stored list }
(* [first] to [seens] are the A, B, S, L, `end`, `before`, `after`, `quality`, `fit to` and `pairs` of the rule. [strict] is [below] = none, [zeroed] is [zero] = zero, and
   [both_sides] is [single] = none. [by] is the scale of the series, and [far_by] that of the distances. *)
type crop = { first : t; last : t; step : t; length : t; cut : bool; ahead : t; behind : t; worst : bool; fit_to : t; pairs : t; strict : bool; zeroed : bool; by : Frac_spec.scale;
  mark : t; reach : t; both_sides : bool; least : t; far_by : Frac_spec.scale; sensors : sensor list; shots : shot list; seens : In_fits.Asked_spec.seen list; centres : one_centre list; leave : t list }

(* {1 Writing}  The words of a part, and behind them [l]. *)

let[@def] rec many_stored (l : stored list) : t = match l with [] -> 0Z | _ :: r -> 1Z + many_stored r
let[@def] rec many_centres (l : one_centre list) : t = match l with [] -> 0Z | _ :: r -> 1Z + many_centres r
let[@def] rec put_all_stored (n : stored list) (l : word list) : word list = match n with [] -> l | s :: r -> put_stored s (put_all_stored r l)
let[@def] put_centre (c : one_centre) (l : word list) : word list = Word (Some c.kind) :: Word (Some (many_stored c.numbers)) :: put_all_stored c.numbers l
let[@def] rec put_centres (n : one_centre list) (l : word list) : word list = match n with [] -> l | c :: r -> put_centre c (put_centres r l)
(* The lists, each behind its length. *)
let[@def] put_parts (q : crop) : word list =
  Word (Some (many_sensors q.sensors)) :: put_sensors q.sensors (Word (Some (many_shots q.shots)) :: put_shots q.shots (Word (Some (In_fits.Asked_spec.many_seens q.seens)) :: In_fits.Asked_spec.put_seens q.seens
    (Word (Some (many_centres q.centres)) :: put_centres q.centres (Word (Some (many_numbers q.leave)) :: put_numbers q.leave []))))
(* The words of a question. *)
let[@def] crop_words (q : crop) : word list =
  Word (Some q.first) :: Word (Some q.last) :: Word (Some q.step) :: Word (Some q.length) :: flag_word q.cut :: Word (Some q.ahead) :: Word (Some q.behind) :: flag_word q.worst
  :: Word (Some q.fit_to) :: Word (Some q.pairs) :: flag_word (not q.strict) :: flag_word q.zeroed :: Word (Some q.by.Frac_spec.a) :: Word (Some q.by.Frac_spec.b)
  :: Word (Some q.mark) :: Word (Some q.reach) :: flag_word q.both_sides :: Word (Some q.least) :: Word (Some q.far_by.Frac_spec.a) :: Word (Some q.far_by.Frac_spec.b) :: put_parts q

(* {1 Reading}  A part, and the words behind it. *)

type got_stored = { stored_ : stored list; behind_stored : word list }
type got_centres = { centres_ : one_centre list; behind_centres : word list }
let[@def] rec take_stored (n : t) (l : word list) : got_stored option =
  if n = 0Z then Some { stored_ = []; behind_stored = l }
  else match l with
    | Word n' :: Word (Some e) :: r -> (match take_stored (n - 1Z) r with Some g -> Some { stored_ = { n = n'; e } :: g.stored_; behind_stored = g.behind_stored } | None -> None)
    | _ -> None
let[@def] rec take_centres (n : t) (l : word list) : got_centres option =
  if n <= 0Z then (if n = 0Z then Some { centres_ = []; behind_centres = l } else None)
  else match l with
    | Word (Some kind) :: Word (Some k) :: r ->
      (match take_stored k r with
        | Some g -> (match take_centres (n - 1Z) g.behind_stored with Some h -> Some { centres_ = { kind; numbers = g.stored_ } :: h.centres_; behind_centres = h.behind_centres } | None -> None)
        | None -> None)
    | _ -> None
[@@decreases if n <= 0Z then 0Z else n]
(* The question with the arguments of [q] and the lists of [l]. *)
let[@def] last_lists (q : crop) (l : word list) : crop option =
  match l with
  | Word (Some j) :: r ->
    (match take_centres j r with
      | Some c ->
        (match c.behind_centres with
          | Word (Some i) :: r -> (match take_numbers i r with Some g -> (match g.behind_numbers with [] -> Some { q with centres = c.centres_; leave = g.numbers_ } | _ :: _ -> None) | None -> None)
          | _ -> None)
      | None -> None)
  | _ -> None
let[@def] parts_in (q : crop) (l : word list) : crop option =
  match l with
  | Word (Some n) :: r ->
    (match take_sensors n r with
      | Some g ->
        (match g.behind_sensors with
          | Word (Some m) :: r ->
            (match take_shots m r with
              | Some h ->
                (match h.behind_shots with
                  | Word (Some k) :: r -> (match In_fits.Asked_spec.take_seens k r with Some s -> last_lists { q with sensors = g.sensors_; shots = h.shots_; seens = s.In_fits.Asked_spec.seens_ } s.In_fits.Asked_spec.behind_seens | None -> None)
                  | _ -> None)
              | None -> None)
          | _ -> None)
      | None -> None)
  | _ -> None
(* The question of a line, or none. *)
let[@def] crop_in (l : word list) : crop option =
  match l with
  | Word (Some first) :: Word (Some last) :: Word (Some step) :: Word (Some length) :: x :: Word (Some ahead) :: Word (Some behind) :: w :: Word (Some fit_to) :: Word (Some pairs) :: u :: z
    :: Word (Some a) :: Word (Some b) :: Word (Some mark) :: Word (Some reach) :: s :: Word (Some least) :: Word (Some c) :: Word (Some d) :: r ->
    (match flag_in x, flag_in w, flag_in u, flag_in z, flag_in s with
      | Some cut, Some worst, Some use, Some zeroed, Some both_sides ->
        parts_in { first; last; step; length; cut; ahead; behind; worst; fit_to; pairs; strict = not use; zeroed; by = { Frac_spec.a; b }; mark; reach; both_sides; least; far_by = { Frac_spec.a = c; b = d };
          sensors = []; shots = []; seens = []; centres = []; leave = [] } r
      | _ -> None)
  | _ -> None

(* {1 The parts of a question}  What native/image_fits and native/image_chains are asked: their questions, with the lists that they do not see left empty. *)

let[@def] series_of (q : crop) : In_fits.Asked_spec.series =
  { In_fits.Asked_spec.first = q.first; last = q.last; step = q.step; length = q.length; cut = q.cut; ahead = q.ahead; behind = q.behind; worst = q.worst; fit_to = q.fit_to; least = q.pairs; zeroed = q.zeroed;
    series_scale = q.by; shots = []; seens = q.seens }
let[@def] chain_of (q : crop) : chain =
  { what = Middle; way = 0Z; w2 = 0Z; w3 = 0Z; w4 = 0Z; w5 = 0Z; how = 0Z; zone = 0Z; strict = q.strict; zeroed = q.zeroed; scale = { Asked_spec.a = 1Z; b = 1Z }; sensors = q.sensors; shots = q.shots }
