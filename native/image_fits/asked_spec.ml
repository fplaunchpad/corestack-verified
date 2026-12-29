(* The three questions of rule_6.md and how a line says one. Definition, and shared by both statements: [written] is the format, and the laws say that [reading]
   finds the question of a line exactly when the line is [written] for it. *)
open Bigint
open Word_spec
open Frac_spec

type shot = { time : t; near : t option; red : t option }
type seen = { taken : t; green : t option; quality : t option }
(* [cut] is [end] = cut, [worst] is [quality] = worst, and [zeroed] is [zero] = zero. *)
type series = { first : t; last : t; step : t; length : t; cut : bool; ahead : t; behind : t; worst : bool; fit_to : t; least : t; zeroed : bool; series_scale : scale; shots : shot list; seens : seen list }
type start = First | Third | Best
type rings = { threshold : t; degree : t; start : start; inner : t; width : t; rings_scale : scale; profile : t option list }
type cell = { actual : t; predicted : t }
type cells = { whole_cell : t; at_least : t; ratio : scale; area : scale; pairs : cell list }
type question = Series of series | Rings of rings | Cells of cells

(* {1 Writing}  The words of a part, and behind them [l]. *)

let[@def] flag_word (b : bool) : word = Word (Some (if b then 1Z else 0Z))
let[@def] start_word (k : start) : word = Word (Some (match k with First -> 0Z | Third -> 1Z | Best -> 2Z))
let[@def] rec many_shots (l : shot list) : t = match l with [] -> 0Z | _ :: r -> 1Z + many_shots r
let[@def] rec many_seens (l : seen list) : t = match l with [] -> 0Z | _ :: r -> 1Z + many_seens r
let[@def] rec many_rings (l : t option list) : t = match l with [] -> 0Z | _ :: r -> 1Z + many_rings r
let[@def] rec many_cells (l : cell list) : t = match l with [] -> 0Z | _ :: r -> 1Z + many_cells r
let[@def] rec put_shots (n : shot list) (l : word list) : word list = match n with [] -> l | s :: r -> Word (Some s.time) :: Word s.near :: Word s.red :: put_shots r l
let[@def] rec put_seens (n : seen list) (l : word list) : word list = match n with [] -> l | s :: r -> Word (Some s.taken) :: Word s.green :: Word s.quality :: put_seens r l
let[@def] rec put_rings (n : t option list) : word list = match n with [] -> [] | v :: r -> Word v :: put_rings r
let[@def] rec put_cells (n : cell list) : word list = match n with [] -> [] | c :: r -> Word (Some c.actual) :: Word (Some c.predicted) :: put_cells r

let[@def] written_series (q : series) : word list =
  Word (Some 1Z) :: Word (Some q.first) :: Word (Some q.last) :: Word (Some q.step) :: Word (Some q.length) :: flag_word q.cut :: Word (Some q.ahead) :: Word (Some q.behind) :: flag_word q.worst :: Word (Some q.fit_to) :: Word (Some q.least)
  :: flag_word q.zeroed :: Word (Some q.series_scale.a) :: Word (Some q.series_scale.b) :: Word (Some (many_shots q.shots)) :: Word (Some (many_seens q.seens)) :: put_shots q.shots (put_seens q.seens [])
let[@def] written_rings (q : rings) : word list =
  Word (Some 2Z) :: Word (Some q.threshold) :: Word (Some q.degree) :: start_word q.start :: Word (Some q.inner) :: Word (Some q.width) :: Word (Some q.rings_scale.a) :: Word (Some q.rings_scale.b) :: Word (Some (many_rings q.profile)) :: put_rings q.profile
let[@def] written_cells (q : cells) : word list =
  Word (Some 3Z) :: Word (Some q.whole_cell) :: Word (Some q.at_least) :: Word (Some q.ratio.a) :: Word (Some q.ratio.b) :: Word (Some q.area.a) :: Word (Some q.area.b) :: Word (Some (many_cells q.pairs)) :: put_cells q.pairs
let[@def] written (n : question) : word list = match n with Series q -> written_series q | Rings q -> written_rings q | Cells q -> written_cells q

(* {1 Reading}  A part, and the words behind it. *)

type got_shots = { shots_ : shot list; behind_shots : word list }
type got_seens = { seens_ : seen list; behind_seens : word list }
let[@def] flag_in (w : word) : bool option = match w with Word (Some v) -> if v = 0Z then Some false else if v = 1Z then Some true else None | _ -> None
let[@def] start_in (w : word) : start option = match w with Word (Some v) -> if v = 0Z then Some First else if v = 1Z then Some Third else if v = 2Z then Some Best else None | _ -> None
let[@def] rec take_shots (n : t) (l : word list) : got_shots option =
  if n = 0Z then Some { shots_ = []; behind_shots = l }
  else match l with
    | Word (Some time) :: Word near :: Word red :: r -> (match take_shots (n - 1Z) r with Some g -> Some { shots_ = { time; near; red } :: g.shots_; behind_shots = g.behind_shots } | None -> None)
    | _ -> None
let[@def] rec take_seens (n : t) (l : word list) : got_seens option =
  if n = 0Z then Some { seens_ = []; behind_seens = l }
  else match l with
    | Word (Some taken) :: Word green :: Word quality :: r -> (match take_seens (n - 1Z) r with Some g -> Some { seens_ = { taken; green; quality } :: g.seens_; behind_seens = g.behind_seens } | None -> None)
    | _ -> None
(* These take all words that are left. *)
let[@def] rec take_rings (l : word list) : t option list option = match l with [] -> Some [] | Word v :: r -> (match take_rings r with Some g -> Some (v :: g) | None -> None) | Odd :: _ -> None
let[@def] rec take_cells (l : word list) : cell list option =
  match l with [] -> Some [] | Word (Some actual) :: Word (Some predicted) :: r -> (match take_cells r with Some g -> Some ({ actual; predicted } :: g) | None -> None) | _ -> None

let[@def] reading_series (l : word list) : question option =
  match l with
  | Word (Some first) :: Word (Some last) :: Word (Some step) :: Word (Some length) :: c :: Word (Some ahead) :: Word (Some behind) :: w :: Word (Some fit_to) :: Word (Some least) :: z :: Word (Some a) :: Word (Some b) :: Word (Some n) :: Word (Some m) :: r ->
    (match flag_in c, flag_in w, flag_in z with
      | Some cut, Some worst, Some zeroed ->
        (match take_shots n r with
          | Some g -> (match take_seens m g.behind_shots with
              | Some h -> (match h.behind_seens with
                  | [] -> Some (Series { first; last; step; length; cut; ahead; behind; worst; fit_to; least; zeroed; series_scale = { a; b }; shots = g.shots_; seens = h.seens_ })
                  | _ :: _ -> None)
              | None -> None)
          | None -> None)
      | _ -> None)
  | _ -> None
let[@def] reading_rings (l : word list) : question option =
  match l with
  | Word (Some threshold) :: Word (Some degree) :: s :: Word (Some inner) :: Word (Some width) :: Word (Some a) :: Word (Some b) :: Word (Some n) :: r ->
    (match start_in s, take_rings r with
      | Some start, Some profile -> if many_rings profile = n then Some (Rings { threshold; degree; start; inner; width; rings_scale = { a; b }; profile }) else None
      | _ -> None)
  | _ -> None
let[@def] reading_cells (l : word list) : question option =
  match l with
  | Word (Some whole_cell) :: Word (Some at_least) :: Word (Some ra) :: Word (Some rb) :: Word (Some aa) :: Word (Some ab) :: Word (Some n) :: r ->
    (match take_cells r with
      | Some pairs -> if many_cells pairs = n then Some (Cells { whole_cell; at_least; ratio = { a = ra; b = rb }; area = { a = aa; b = ab }; pairs }) else None
      | None -> None)
  | _ -> None
(* The question of a line, or none. *)
let[@def] reading (l : word list) : question option =
  match l with Word (Some k) :: r -> if k = 1Z then reading_series r else if k = 2Z then reading_rings r else if k = 3Z then reading_cells r else None | _ -> None
