(* The four questions of rule_5.md and how a line says one. Definition, and shared by both statements: [written] is the format, and the laws say that [reading]
   finds the question of a line exactly when the line is [written] for it. *)
open Bigint
open Word_spec

type test = { quality : t option; mask : t; allowed : t list }
(* y becomes (m y + c) / d, or (d y - c) / m when [back]. *)
type line = { back : bool; m : t; c : t; d : t }
type limits = { lo : t; hi : t; below_by : t }
type band = { x : t option; lines : line list; limits : limits option }
type weighted = { w : t; of_band : band }
type scale = { a : t; b : t }
type kind = Difference | Soil | Modified | Kernel
(* [strict] is [below] = none, and [zeroed] is [zero] = zero. *)
type index = { kind : kind; strict : bool; zeroed : bool; index_scale : scale; index_tests : test list; p : band; q : band }
type sum = { sum_strict : bool; sum_scale : scale; plus : t; over_all : t; sum_tests : test list; bands : weighted list }
type question = Clear of test list | Value of scale * band | Pair of index | Sum of sum

(* {1 Writing}  The words of a part, and behind them [l]. *)

let[@def] flag_word (b : bool) : word = Word (Some (if b then 1Z else 0Z))
let[@def] kind_word (k : kind) : word = Word (Some (match k with Difference -> 1Z | Soil -> 2Z | Modified -> 3Z | Kernel -> 4Z))
let[@def] rec many_numbers (l : t list) : t = match l with [] -> 0Z | _ :: r -> 1Z + many_numbers r
let[@def] rec many_tests (l : test list) : t = match l with [] -> 0Z | _ :: r -> 1Z + many_tests r
let[@def] rec many_lines (l : line list) : t = match l with [] -> 0Z | _ :: r -> 1Z + many_lines r
let[@def] rec many_bands (l : weighted list) : t = match l with [] -> 0Z | _ :: r -> 1Z + many_bands r

let[@def] rec put_numbers (n : t list) (l : word list) : word list = match n with [] -> l | v :: r -> Word (Some v) :: put_numbers r l
let[@def] rec put_tests (n : test list) (l : word list) : word list =
  match n with [] -> l | t :: r -> Word t.quality :: Word (Some t.mask) :: Word (Some (many_numbers t.allowed)) :: put_numbers t.allowed (put_tests r l)
let[@def] rec put_lines (n : line list) (l : word list) : word list =
  match n with [] -> l | t :: r -> flag_word t.back :: Word (Some t.m) :: Word (Some t.c) :: Word (Some t.d) :: put_lines r l
let[@def] put_limits (n : limits option) (l : word list) : word list =
  match n with None -> Word (Some 0Z) :: l | Some t -> Word (Some 1Z) :: Word (Some t.lo) :: Word (Some t.hi) :: Word (Some t.below_by) :: l
let[@def] put_band (n : band) (l : word list) : word list = Word n.x :: Word (Some (many_lines n.lines)) :: put_lines n.lines (put_limits n.limits l)
let[@def] rec put_bands (n : weighted list) (l : word list) : word list = match n with [] -> l | t :: r -> Word (Some t.w) :: put_band t.of_band (put_bands r l)
let[@def] put_scale (n : scale) (l : word list) : word list = Word (Some n.a) :: Word (Some n.b) :: l
let[@def] put_all_tests (n : test list) (l : word list) : word list = Word (Some (many_tests n)) :: put_tests n l

(* The words of a question. *)
let[@def] written (n : question) : word list =
  match n with
  | Clear t -> Word (Some 1Z) :: put_all_tests t []
  | Value (s, v) -> Word (Some 2Z) :: put_scale s (put_band v [])
  | Pair i -> Word (Some 3Z) :: kind_word i.kind :: flag_word (not i.strict) :: flag_word i.zeroed :: put_scale i.index_scale (put_all_tests i.index_tests (put_band i.p (put_band i.q [])))
  | Sum s -> Word (Some 4Z) :: flag_word (not s.sum_strict) :: put_scale s.sum_scale (Word (Some s.plus) :: Word (Some s.over_all) :: put_all_tests s.sum_tests (Word (Some (many_bands s.bands)) :: put_bands s.bands []))

(* {1 Reading}  A part, and the words behind it. *)

type got_numbers = { numbers_ : t list; behind_numbers : word list }
type got_tests = { tests_ : test list; behind_tests : word list }
type got_lines = { lines_ : line list; behind_lines : word list }
type got_limits = { limits_ : limits option; behind_limits : word list }
type got_band = { band_ : band; behind_band : word list }
type got_bands = { bands_ : weighted list; behind_bands : word list }

let[@def] flag_in (w : word) : bool option = match w with Word (Some v) -> if v = 0Z then Some false else if v = 1Z then Some true else None | _ -> None
let[@def] kind_in (w : word) : kind option =
  match w with Word (Some v) -> if v = 1Z then Some Difference else if v = 2Z then Some Soil else if v = 3Z then Some Modified else if v = 4Z then Some Kernel else None | _ -> None
let[@def] rec take_numbers (n : t) (l : word list) : got_numbers option =
  if n = 0Z then Some { numbers_ = []; behind_numbers = l }
  else match l with
    | Word (Some v) :: r -> (match take_numbers (n - 1Z) r with Some g -> Some { numbers_ = v :: g.numbers_; behind_numbers = g.behind_numbers } | None -> None)
    | _ -> None
let[@def] rec take_tests (n : t) (l : word list) : got_tests option =
  if n <= 0Z then (if n = 0Z then Some { tests_ = []; behind_tests = l } else None)
  else match l with
    | Word quality :: Word (Some mask) :: Word (Some k) :: r ->
      (match take_numbers k r with
        | Some g -> (match take_tests (n - 1Z) g.behind_numbers with Some h -> Some { tests_ = { quality; mask; allowed = g.numbers_ } :: h.tests_; behind_tests = h.behind_tests } | None -> None)
        | None -> None)
    | _ -> None
[@@decreases if n <= 0Z then 0Z else n]
let[@def] rec take_lines (n : t) (l : word list) : got_lines option =
  if n = 0Z then Some { lines_ = []; behind_lines = l }
  else match l with
    | f :: Word (Some m) :: Word (Some c) :: Word (Some d) :: r ->
      (match flag_in f, take_lines (n - 1Z) r with Some back, Some g -> Some { lines_ = { back; m; c; d } :: g.lines_; behind_lines = g.behind_lines } | _ -> None)
    | _ -> None
let[@def] take_limits (l : word list) : got_limits option =
  match l with
  | f :: r ->
    (match flag_in f with
      | Some false -> Some { limits_ = None; behind_limits = r }
      | Some true -> (match r with Word (Some lo) :: Word (Some hi) :: Word (Some below_by) :: r -> Some { limits_ = Some { lo; hi; below_by }; behind_limits = r } | _ -> None)
      | None -> None)
  | [] -> None
let[@def] take_band (l : word list) : got_band option =
  match l with
  | Word x :: Word (Some n) :: r ->
    (match take_lines n r with
      | Some g -> (match take_limits g.behind_lines with Some h -> Some { band_ = { x; lines = g.lines_; limits = h.limits_ }; behind_band = h.behind_limits } | None -> None)
      | None -> None)
  | _ -> None
let[@def] rec take_bands (n : t) (l : word list) : got_bands option =
  if n <= 0Z then (if n = 0Z then Some { bands_ = []; behind_bands = l } else None)
  else match l with
    | Word (Some w) :: r ->
      (match take_band r with
        | Some g -> (match take_bands (n - 1Z) g.behind_band with Some h -> Some { bands_ = { w; of_band = g.band_ } :: h.bands_; behind_bands = h.behind_bands } | None -> None)
        | None -> None)
    | _ -> None
[@@decreases if n <= 0Z then 0Z else n]
let[@def] take_all_tests (l : word list) : got_tests option = match l with Word (Some n) :: r -> take_tests n r | _ -> None

let[@def] reading_index (l : word list) : question option =
  match l with
  | k :: u :: z :: Word (Some a) :: Word (Some b) :: r ->
    (match kind_in k, flag_in u, flag_in z, take_all_tests r with
      | Some kind, Some use, Some zeroed, Some g ->
        (match take_band g.behind_tests with
          | Some p -> (match take_band p.behind_band with
              | Some q -> (match q.behind_band with [] -> Some (Pair { kind; strict = not use; zeroed; index_scale = { a; b }; index_tests = g.tests_; p = p.band_; q = q.band_ }) | _ :: _ -> None)
              | None -> None)
          | None -> None)
      | _ -> None)
  | _ -> None
let[@def] reading_sum (l : word list) : question option =
  match l with
  | u :: Word (Some a) :: Word (Some b) :: Word (Some plus) :: Word (Some over_all) :: r ->
    (match flag_in u, take_all_tests r with
      | Some use, Some g ->
        (match g.behind_tests with
          | Word (Some n) :: r -> (match take_bands n r with
              | Some h -> (match h.behind_bands with [] -> Some (Sum { sum_strict = not use; sum_scale = { a; b }; plus; over_all; sum_tests = g.tests_; bands = h.bands_ }) | _ :: _ -> None)
              | None -> None)
          | _ -> None)
      | _ -> None)
  | _ -> None
(* The question of a line, or none. *)
let[@def] reading (l : word list) : question option =
  match l with
  | Word (Some k) :: r ->
    if k = 1Z then (match take_all_tests r with Some g -> (match g.behind_tests with [] -> Some (Clear g.tests_) | _ :: _ -> None) | None -> None)
    else if k = 2Z then
      (match r with
        | Word (Some a) :: Word (Some b) :: r -> (match take_band r with Some g -> (match g.behind_band with [] -> Some (Value ({ a; b }, g.band_)) | _ :: _ -> None) | None -> None)
        | _ -> None)
    else if k = 3Z then reading_index r
    else if k = 4Z then reading_sum r
    else None
  | _ -> None
