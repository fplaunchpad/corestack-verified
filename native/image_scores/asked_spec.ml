(* The three questions of rule_7.md and how a line says one. Definition, and shared by both statements: [written] is the format, and the laws say that [reading]
   finds the question of a line exactly when the line is [written] for it.

   A line can hold millions of words. What runs over it is a loop: the parts that are read are laid on a pile [front], and [onto] turns it round at the end. *)
open Bigint
open Word_spec

(* The days from [from] up to and without [behind]. *)
type window = { from : t; behind : t }
type scale = { a : t; b : t }
(* The rain of one day, one number for each cell. *)
type day_rain = { day : t; rain : t option list }
(* Section 2 with the method [deviation]. [one_less] is [spread] = n-1, and [level_zero] is [flat] = zero. *)
type rain_asked = { least_years : t; one_less : bool; level_zero : bool; rain_scale : scale; season : window; past : window list; cells : t list; days : day_rain list }

(* Section 2b: the arguments that it has in common with section 2, with the scale of the answer. [all_needed] is [short] = none. *)
type cells_asked = { each : rain_asked; all_needed : bool; fine : t }

(* Section 3. [Start] asks for the first day of an image in the window, and [Days n] for at least n of its days. *)
type inside = Start | Days of t
type clouds = Last | Never | All
type gone = Leave | Zero | Always
type shot = { red : t option; near : t option; third : t option; quality : t option }
type pixel = { weight : t; shots : shot list }
(* [green] is [third] = green, [zeroed] is [zero] = zero, [mean] is [figure] = mean, [leaves] is [past clouds] = leave, [flat_zero] is [flat] = zero, [both_needed]
   is [one] = none, and [half_up] is [round] = nearest. The last window is the season. *)
type green_asked =
  { inside : inside; green : bool; lo : t; hi : t; zeroed : bool; clouds : clouds; mean : bool; leaves : bool; least_values : t; flat_zero : bool; both_needed : bool; gone : gone; half_up : bool;
    green_scale : scale; windows : window list; starts : t list; pixels : pixel list }
type question = Rain of rain_asked | Green of green_asked | Cells of cells_asked

(* {1 Lists} *)

let[@def] rec many_from (k : t) (l : ('a : immutable_data) list) : t = match l with [] -> k | _ :: r -> many_from (k + 1Z) r
let[@def] many (l : ('a : immutable_data) list) : t = many_from 0Z l
(* The pile [front], from its last to its first, and then [l]. *)
let[@def] rec onto (front : ('a : immutable_data) list) (l : ('a : immutable_data) list) : 'a list = match front with [] -> l | v :: r -> onto r (v :: l)

(* {1 Writing}  The words of a part, and behind them [l]. *)

let[@def] flag_word (b : bool) : word = Word (Some (if b then 1Z else 0Z))
let[@def] clouds_word (c : clouds) : word = Word (Some (match c with Last -> 0Z | Never -> 1Z | All -> 2Z))
let[@def] gone_word (c : gone) : word = Word (Some (match c with Leave -> 0Z | Zero -> 1Z | Always -> 2Z))
let[@def] put_inside (i : inside) (l : word list) : word list = match i with Start -> Word (Some 0Z) :: l | Days n -> Word (Some 1Z) :: Word (Some n) :: l
let[@def] rec put_numbers (n : t list) (l : word list) : word list = match n with [] -> l | v :: r -> Word (Some v) :: put_numbers r l
let[@def] rec put_values (n : t option list) (l : word list) : word list = match n with [] -> l | v :: r -> Word v :: put_values r l
let[@def] rec put_windows (n : window list) (l : word list) : word list = match n with [] -> l | w :: r -> Word (Some w.from) :: Word (Some w.behind) :: put_windows r l
let[@def] rec put_days (n : day_rain list) (l : word list) : word list = match n with [] -> l | d :: r -> Word (Some d.day) :: put_values d.rain (put_days r l)
let[@def] rec put_shots (n : shot list) (l : word list) : word list = match n with [] -> l | s :: r -> Word s.red :: Word s.near :: Word s.third :: Word s.quality :: put_shots r l
let[@def] rec put_pixels (n : pixel list) (l : word list) : word list = match n with [] -> l | p :: r -> Word (Some p.weight) :: put_shots p.shots (put_pixels r l)

(* The windows and the three lists of a question about rain, and the arguments in front of them. *)
let[@def] fields_words (r : rain_asked) : word list =
  Word (Some r.season.from) :: Word (Some r.season.behind) :: Word (Some (many r.past)) :: put_windows r.past (Word (Some (many r.cells)) :: put_numbers r.cells (Word (Some (many r.days)) :: put_days r.days []))
let[@def] rain_words (r : rain_asked) : word list =
  Word (Some r.least_years) :: flag_word r.one_less :: flag_word r.level_zero :: Word (Some r.rain_scale.a) :: Word (Some r.rain_scale.b) :: fields_words r
let[@def] cells_words (q : cells_asked) : word list =
  Word (Some q.each.least_years) :: flag_word q.each.one_less :: flag_word q.each.level_zero :: flag_word q.all_needed :: Word (Some q.fine) :: Word (Some q.each.rain_scale.a) :: Word (Some q.each.rain_scale.b)
  :: fields_words q.each
(* The three lists of a question about greenness, and the arguments in front of them. *)
let[@def] lists_words (g : green_asked) : word list =
  Word (Some (many g.windows)) :: put_windows g.windows (Word (Some (many g.starts)) :: put_numbers g.starts (Word (Some (many g.pixels)) :: put_pixels g.pixels []))
let[@def] green_words (g : green_asked) : word list =
  put_inside g.inside
    (flag_word g.green :: Word (Some g.lo) :: Word (Some g.hi) :: flag_word g.zeroed :: clouds_word g.clouds :: flag_word g.mean :: flag_word g.leaves :: Word (Some g.least_values) :: flag_word g.flat_zero
     :: flag_word g.both_needed :: gone_word g.gone :: flag_word g.half_up :: Word (Some g.green_scale.a) :: Word (Some g.green_scale.b) :: lists_words g)
(* The words of a question. *)
let[@def] written (n : question) : word list = match n with Rain r -> Word (Some 1Z) :: rain_words r | Green g -> Word (Some 2Z) :: green_words g | Cells q -> Word (Some 3Z) :: cells_words q

(* {1 Lists of one length}  A line has room for one number of each cell on each day, and for one shot of each image at each pixel. *)

let[@def] rec days_even (k : t) (l : day_rain list) : bool = match l with [] -> true | d :: r -> many d.rain = k && days_even k r
let[@def] rec pixels_even (k : t) (l : pixel list) : bool = match l with [] -> true | p :: r -> many p.shots = k && pixels_even k r
let[@def] is_even (n : question) : bool = match n with Rain r -> days_even (many r.cells) r.days | Green g -> pixels_even (many g.starts) g.pixels | Cells q -> days_even (many q.each.cells) q.each.days

(* {1 Reading}  A part, and the words behind it. *)

type got_numbers = { numbers_ : t list; behind_numbers : word list }
type got_values = { values_ : t option list; behind_values : word list }
type got_windows = { windows_ : window list; behind_windows : word list }
type got_days = { days_ : day_rain list; behind_days : word list }
type got_shots = { shots_ : shot list; behind_shots : word list }
type got_pixels = { pixels_ : pixel list; behind_pixels : word list }
type got_inside = { inside_ : inside; behind_inside : word list }

let[@def] flag_in (w : word) : bool option = match w with Word (Some v) -> if v = 0Z then Some false else if v = 1Z then Some true else None | _ -> None
let[@def] clouds_in (w : word) : clouds option = match w with Word (Some v) -> if v = 0Z then Some Last else if v = 1Z then Some Never else if v = 2Z then Some All else None | _ -> None
let[@def] gone_in (w : word) : gone option = match w with Word (Some v) -> if v = 0Z then Some Leave else if v = 1Z then Some Zero else if v = 2Z then Some Always else None | _ -> None
let[@def] take_inside (l : word list) : got_inside option =
  match l with
  | Word (Some v) :: r -> if v = 0Z then Some { inside_ = Start; behind_inside = r } else if v = 1Z then (match r with Word (Some n) :: r -> Some { inside_ = Days n; behind_inside = r } | _ -> None) else None
  | _ -> None
let[@def] rec take_numbers (front : t list) (n : t) (l : word list) : got_numbers option =
  if n = 0Z then Some { numbers_ = onto front []; behind_numbers = l } else match l with Word (Some v) :: r -> take_numbers (v :: front) (n - 1Z) r | _ -> None
let[@def] rec take_values (front : t option list) (n : t) (l : word list) : got_values option =
  if n = 0Z then Some { values_ = onto front []; behind_values = l } else match l with Word v :: r -> take_values (v :: front) (n - 1Z) r | _ -> None
let[@def] rec take_windows (front : window list) (n : t) (l : word list) : got_windows option =
  if n = 0Z then Some { windows_ = onto front []; behind_windows = l } else match l with Word (Some from) :: Word (Some behind) :: r -> take_windows ({ from; behind } :: front) (n - 1Z) r | _ -> None
let[@def] rec take_shots (front : shot list) (n : t) (l : word list) : got_shots option =
  if n = 0Z then Some { shots_ = onto front []; behind_shots = l }
  else match l with Word red :: Word near :: Word third :: Word quality :: r -> take_shots ({ red; near; third; quality } :: front) (n - 1Z) r | _ -> None
(* [k] numbers for each day, and [k] shots for each pixel. *)
let[@def] rec take_days (k : t) (front : day_rain list) (n : t) (l : word list) : got_days option =
  if n <= 0Z then (if n = 0Z then Some { days_ = onto front []; behind_days = l } else None)
  else match l with
    | Word (Some day) :: r -> (match take_values [] k r with Some g -> take_days k ({ day; rain = g.values_ } :: front) (n - 1Z) g.behind_values | None -> None)
    | _ -> None
[@@decreases if n <= 0Z then 0Z else n]
let[@def] rec take_pixels (k : t) (front : pixel list) (n : t) (l : word list) : got_pixels option =
  if n <= 0Z then (if n = 0Z then Some { pixels_ = onto front []; behind_pixels = l } else None)
  else match l with
    | Word (Some weight) :: r -> (match take_shots [] k r with Some g -> take_pixels k ({ weight; shots = g.shots_ } :: front) (n - 1Z) g.behind_shots | None -> None)
    | _ -> None
[@@decreases if n <= 0Z then 0Z else n]
let[@def] take_all_numbers (l : word list) : got_numbers option = match l with Word (Some n) :: r -> take_numbers [] n r | _ -> None
let[@def] take_all_windows (l : word list) : got_windows option = match l with Word (Some n) :: r -> take_windows [] n r | _ -> None

(* The question with the arguments of [r] and the windows and lists of [l]. *)
let[@def] fields_in (r : rain_asked) (l : word list) : rain_asked option =
  match l with
  | Word (Some from) :: Word (Some behind) :: l ->
    (match take_all_windows l with
      | Some p ->
        (match take_all_numbers p.behind_windows with
          | Some c ->
            (match c.behind_numbers with
              | Word (Some n) :: l ->
                (match take_days (many c.numbers_) [] n l with
                  | Some d -> (match d.behind_days with [] -> Some { r with season = { from; behind }; past = p.windows_; cells = c.numbers_; days = d.days_ } | _ :: _ -> None)
                  | None -> None)
              | _ -> None)
          | None -> None)
      | None -> None)
  | _ -> None
(* A question about rain with these arguments and nothing else. *)
let[@def] fieldless (least_years : t) (one_less : bool) (level_zero : bool) (a : t) (b : t) : rain_asked =
  { least_years; one_less; level_zero; rain_scale = { a; b }; season = { from = 0Z; behind = 0Z }; past = []; cells = []; days = [] }
let[@def] rain_in (l : word list) : rain_asked option =
  match l with
  | Word (Some least_years) :: s :: f :: Word (Some a) :: Word (Some b) :: r ->
    (match flag_in s, flag_in f with Some one_less, Some level_zero -> fields_in (fieldless least_years one_less level_zero a b) r | _ -> None)
  | _ -> None
let[@def] cells_in (l : word list) : cells_asked option =
  match l with
  | Word (Some least_years) :: s :: f :: h :: Word (Some fine) :: Word (Some a) :: Word (Some b) :: r ->
    (match flag_in s, flag_in f, flag_in h with
      | Some one_less, Some level_zero, Some all_needed -> (match fields_in (fieldless least_years one_less level_zero a b) r with Some each -> Some { each; all_needed; fine } | None -> None)
      | _ -> None)
  | _ -> None
(* The question with the arguments of [g] and the lists of [l]. *)
let[@def] lists_in (g : green_asked) (l : word list) : green_asked option =
  match take_all_windows l with
  | Some w ->
    (match take_all_numbers w.behind_windows with
      | Some s ->
        (match s.behind_numbers with
          | Word (Some n) :: r ->
            (match take_pixels (many s.numbers_) [] n r with
              | Some p -> (match p.behind_pixels with [] -> Some { g with windows = w.windows_; starts = s.numbers_; pixels = p.pixels_ } | _ :: _ -> None)
              | None -> None)
          | _ -> None)
      | None -> None)
  | None -> None
let[@def] green_in (l : word list) : green_asked option =
  match take_inside l with
  | Some i ->
    (match i.behind_inside with
      | u :: Word (Some lo) :: Word (Some hi) :: z :: c :: m :: p :: Word (Some least_values) :: f :: o :: x :: h :: Word (Some a) :: Word (Some b) :: r ->
        (match flag_in u, flag_in z, clouds_in c, flag_in m, flag_in p with
          | Some green, Some zeroed, Some clouds, Some mean, Some leaves ->
            (match flag_in f, flag_in o, gone_in x, flag_in h with
              | Some flat_zero, Some both_needed, Some gone, Some half_up ->
                lists_in { inside = i.inside_; green; lo; hi; zeroed; clouds; mean; leaves; least_values; flat_zero; both_needed; gone; half_up; green_scale = { a; b }; windows = []; starts = []; pixels = [] } r
              | _ -> None)
          | _ -> None)
      | _ -> None)
  | None -> None
(* The question of a line, or none. *)
let[@def] reading (l : word list) : question option =
  match l with
  | Word (Some k) :: r -> if k = 1Z then (match rain_in r with Some n -> Some (Rain n) | None -> None) else if k = 2Z then (match green_in r with Some n -> Some (Green n) | None -> None)
    else if k = 3Z then (match cells_in r with Some n -> Some (Cells n) | None -> None) else None
  | _ -> None
