(* Section 7: the answer of water_spec.ml is right by water_plain.ml, and no other is. *)
open Bigint
open Word_spec
open Cell_spec
open Window_spec
open Row_spec
open Vote_spec
open Step_spec
open Water_spec
open Plain
open Common_plain
open Row_plain
open Vote_plain
open Water_plain
open Common_laws
open Row_laws

(* {1 The four steps}  The words of a step with one, two or three labels in front of others. *)

let (step_first @ total) (m : {m : t | 1Z <= m}) (k : {k : t | 0Z <= k}) (rest : {r : word list | are_numbers k r}) (more : {r : word list | is_end (past k rest) && past 5Z (past k rest) === r}) :
    {u : unit | let w = Word (Some k) :: rest in are_steps m w === are_steps (m - 1Z) more && steps_of m w === step_of (numbers_of k rest) (past k rest) :: steps_of (m - 1Z) more} =
  are_steps_def m (Word (Some k) :: rest); steps_of_def m (Word (Some k) :: rest)
let (past_five @ total) (a : word) (b : word) (c : word) (d : word) (e : word) (more : word list) : {u : unit | past 5Z (a :: b :: c :: d :: e :: more) === more} =
  past_def 5Z (a :: b :: c :: d :: e :: more); past_def 4Z (b :: c :: d :: e :: more); past_def 3Z (c :: d :: e :: more); past_def 2Z (d :: e :: more); past_def 1Z (e :: more); past_def 0Z more
type rest = { fig_ : t; test_ : t; limit_ : t; new__ : t; gap_ : t }
let[@def] rest_words (x : rest) (more : word list) : word list = Word (Some x.fig_) :: Word (Some x.test_) :: Word (Some x.limit_) :: Word (Some x.new__) :: Word (Some x.gap_) :: more
let (rest_told @ total) (among : t list) (x : {x : rest | 0Z <= x.test_ && x.test_ <= 4Z && 0Z <= x.gap_ && x.gap_ <= 1Z}) (more : word list) :
    {u : unit | let w = rest_words x more in is_end w && past 5Z w === more && step_of among w === { among; figure = x.fig_; test = x.test_; limit = x.limit_; to_ = x.new__; drop = x.gap_ = 1Z }} =
  let w = rest_words x more in rest_words_def x more; is_end_def w; step_of_def among w; past_five (Word (Some x.fig_)) (Word (Some x.test_)) (Word (Some x.limit_)) (Word (Some x.new__)) (Word (Some x.gap_)) more; from_to_def 0Z x.test_ 4Z; from_to_def 0Z x.gap_ 1Z
let (label_more @ total) (k : {k : t | 1Z <= k}) (a : t) (w : word list) : {u : unit | are_numbers k (Word (Some a) :: w) === are_numbers (k - 1Z) w && past k (Word (Some a) :: w) === past (k - 1Z) w && numbers_of k (Word (Some a) :: w) === a :: numbers_of (k - 1Z) w} =
  are_numbers_def k (Word (Some a) :: w); past_def k (Word (Some a) :: w); numbers_of_def k (Word (Some a) :: w)
let (label_none @ total) (w : word list) : {u : unit | are_numbers 0Z w && past 0Z w === w && numbers_of 0Z w === []} = are_numbers_def 0Z w; past_def 0Z w; numbers_of_def 0Z w
let (steps_are_words @ total) (dry : {d : t | 0Z <= d && d <= 1Z}) : {u : unit | are_steps 4Z (water_words dry) && steps_of 4Z (water_words dry) === water_steps dry && past_steps 4Z (water_words dry) === []} =
  water_words_def dry; water_steps_def dry; let n (v : t) : {w : word | w === Word (Some v)} = Word (Some v) in
  let r4 = { fig_ = 4Z; test_ = 0Z; limit_ = 150_000Z; new__ = 0Z; gap_ = 0Z } in let e4 = rest_words r4 [] in let w4 = n 3Z :: n 2Z :: n 3Z :: n 4Z :: e4 in
  let r3 = { fig_ = 3Z; test_ = 4Z; limit_ = 1Z; new__ = 4Z; gap_ = 0Z } in let e3 = rest_words r3 w4 in let w3 = n 3Z :: n 0Z :: n 2Z :: n 3Z :: e3 in
  let r2 = { fig_ = 2Z; test_ = 4Z; limit_ = 1Z; new__ = 3Z; gap_ = 0Z } in let e2 = rest_words r2 w3 in let w2 = n 2Z :: n 0Z :: n 2Z :: e2 in
  let r1 = { fig_ = 1Z; test_ = 4Z; limit_ = 1Z; new__ = 2Z; gap_ = dry } in let e1 = rest_words r1 w2 in let w1 = n 1Z :: n 0Z :: e1 in
  rest_words_def r1 w2; rest_words_def r2 w3; rest_words_def r3 w4; rest_words_def r4 []; label_none e1; label_none e2; label_none e3; label_none e4;
  label_more 1Z 0Z e1; label_more 1Z 2Z e2; label_more 2Z 0Z (n 2Z :: e2); label_more 1Z 3Z e3; label_more 2Z 2Z (n 3Z :: e3); label_more 3Z 0Z (n 2Z :: n 3Z :: e3); label_more 1Z 4Z e4; label_more 2Z 3Z (n 4Z :: e4); label_more 3Z 2Z (n 3Z :: n 4Z :: e4);
  rest_told [ 0Z ] r1 w2; rest_told [ 0Z; 2Z ] r2 w3; rest_told [ 0Z; 2Z; 3Z ] r3 w4; rest_told [ 2Z; 3Z; 4Z ] r4 [];
  step_first 4Z 1Z (n 0Z :: e1) w2; step_first 3Z 2Z (n 0Z :: n 2Z :: e2) w3; step_first 2Z 3Z (n 0Z :: n 2Z :: n 3Z :: e3) w4; step_first 1Z 3Z (n 2Z :: n 3Z :: n 4Z :: e4) []; are_steps_def 0Z []; steps_of_def 0Z [];
  past_steps_def 4Z w1; past_steps_def 3Z w2; past_steps_def 2Z w3; past_steps_def 1Z w4; past_steps_def 0Z []
let (steps_are_fine @ total) (dry : {d : t | 0Z <= d && d <= 1Z}) : {u : unit | all_steps 4Z (water_steps dry)} =
  water_steps_def dry;
  let one = { among = [ 0Z ]; figure = 1Z; test = 4Z; limit = 1Z; to_ = 2Z; drop = dry = 1Z } in let two = { among = [ 0Z; 2Z ]; figure = 2Z; test = 4Z; limit = 1Z; to_ = 3Z; drop = false } in
  let three = { among = [ 0Z; 2Z; 3Z ]; figure = 3Z; test = 4Z; limit = 1Z; to_ = 4Z; drop = false } in let four = { among = [ 2Z; 3Z; 4Z ]; figure = 4Z; test = 0Z; limit = 150_000Z; to_ = 0Z; drop = false } in
  all_steps_def 4Z [ one; two; three; four ]; all_steps_def 4Z [ two; three; four ]; all_steps_def 4Z [ three; four ]; all_steps_def 4Z [ four ]; all_steps_def 4Z [];
  let long (l : t list) : {u : unit | Figure_spec.long_ l = (match l with [] -> 0Z | _ :: r -> 1Z + Figure_spec.long_ r) && all_from_to 0Z 255Z l === (match l with [] -> true | v :: r -> 0Z <= v && v <= 255Z && all_from_to 0Z 255Z r)} =
    Figure_spec.long__def l; all_from_to_def 0Z 255Z l; (match l with [] -> () | v :: _ -> from_to_def 0Z v 255Z) in
  long []; long [ 0Z ]; long [ 0Z; 2Z ]; long [ 2Z ]; long [ 0Z; 2Z; 3Z ]; long [ 2Z; 3Z ]; long [ 3Z ]; long [ 2Z; 3Z; 4Z ]; long [ 3Z; 4Z ]; long [ 4Z ];
  let fine (s : step) : {u : unit | is_step 4Z s === (1Z <= Figure_spec.long_ s.among && Figure_spec.long_ s.among <= 256Z && all_from_to 0Z 255Z s.among && 1Z <= s.figure && s.figure <= 4Z && -1_000_000_000_000Z <= s.limit && s.limit <= 1_000_000_000_000Z && 0Z <= s.to_ && s.to_ <= 255Z)} =
    is_step_def 4Z s; from_to_def 1Z (Figure_spec.long_ s.among) 256Z; from_to_def 1Z s.figure 4Z; is_measure_def s.limit; from_to_def (-1_000_000_000_000Z) s.limit 1_000_000_000_000Z; is_label_def s.to_; from_to_def 0Z s.to_ 255Z in
  fine one; fine two; fine three; fine four

(* {1 The answer} *)

let (same_need @ total) (need : t) (k : {k : t | 1Z <= k && k <= 4Z}) : {u : unit | Figure_spec.number_in [ need; need; need; need ] k = need} =
  Figure_spec.number_in_def [ need; need; need; need ] k; Figure_spec.number_in_def [ need; need; need ] (k - 1Z); Figure_spec.number_in_def [ need; need ] (k - 2Z); Figure_spec.number_in_def [ need ] (k - 3Z)
let (season_told @ total) (gap : {g : t | 0Z <= g && g <= 3Z}) (need : t) (votes : {v : t option list | all_votes v && size v = 4Z}) : {u : unit | verdict gap votes need (season gap need votes)} =
  let needs = [ need; need; need; need ] in season_def gap need votes; Vote_laws.turnout_is gap votes; Vote_laws.is_need_def gap needs votes need; (if turnout gap votes = 0Z then () else same_need need (turnout gap votes)); Vote_laws.verdict_told gap needs votes need
let[@def] four_votes (v : t option list) : bool = all_votes v && size v = 4Z
let (water_told @ total) (gap : {g : t | 0Z <= g && g <= 3Z}) (dry : {d : t | 0Z <= d && d <= 1Z}) (index : t option) (first : {v : t option list | four_votes v}) (second : {v : t option list | four_votes v}) (third : {v : t option list | four_votes v}) :
    {u : unit | water_say gap dry index first second third (water_answer gap dry index first second third)} =
  let a = water_answer gap dry index first second third in water_answer_def gap dry index first second third; water_say_def gap dry index first second third a; four_votes_def first; four_votes_def second; four_votes_def third;
  season_told gap 3Z first; season_told gap 2Z second; season_told gap 2Z third; let w = water_words dry in words_from_def w 0Z; steps_are_words dry; steps_are_fine dry; Step_laws.steps_are w 0Z 4Z; Step_laws.steps_fine w 0Z 4Z 4Z;
  Step_laws.course_told w 0Z 4Z 4Z [ season gap 3Z first; season gap 2Z second; season gap 2Z third; index ] (Some 0Z)
let (water_one @ total) (gap : t) (dry : t) (index : t option) (first : t option list) (second : t option list) (third : t option list) (r : {r : t option list | water_say gap dry index first second third r}) (s : {s : t option list | water_say gap dry index first second third s}) :
    {u : unit | r === s} =
  water_say_def gap dry index first second third r; water_say_def gap dry index first second third s;
  match r, s with
  | a :: b :: c :: more, a' :: b' :: c' :: more' ->
    Vote_laws.verdict_one gap first 3Z a a'; Vote_laws.verdict_one gap second 2Z b b'; Vote_laws.verdict_one gap third 2Z c c'; Step_laws.course_one (water_words dry) 0Z 4Z [ a; b; c; index ] (Some 0Z) more more'
  | _ -> ()

(* {1 The question} *)

let (two_checks @ total) (c1 : check) (c2 : check) : {u : unit | first_reason [ c1; c2 ] = (if c1.holds_ then c1.code else if c2.holds_ then c2.code else 0Z)} = first_reason_def [ c1; c2 ]; first_reason_def [ c2 ]; first_reason_def []
let rec (words_parted @ total) (l : word list) (i : t) (n : {n : t | 0Z <= n}) (m : {m : t | 0Z <= m}) (low : t) (high : t) :
    {u : unit | all_words l i (n + m) === (all_words l i n && all_words l (i + n) m) && some_wrong l i (n + m) low high === (some_wrong l i n low high || some_wrong l (i + n) m low high)} =
  all_words_def l i (n + m); all_words_def l i n; some_wrong_def l i (n + m) low high; some_wrong_def l i n low high; if n = 0Z then () else words_parted l (i + 1Z) (n - 1Z) m low high
[@@decreases n]
let (four_at @ total) (l : word list) (i : {i : t | 0Z <= i}) : {u : unit | four_votes (values_at l i 4Z) === not (some_wrong l i 4Z 0Z 1Z)} = let v = values_at l i 4Z in four_votes_def v; all_votes_def v; all_between_is l i 4Z 0Z 1Z; values_size l i 4Z
let (water_reply_told @ total) (l : word list) : {u : unit | water_right l (water_reply l)} =
  let a = water_reply l in water_right_def l a; water_reply_def l; water_question_def l; water_checks_def l; let gap = number_at l 1Z in let dry = number_at l 2Z in let index = value_at l 3Z in
  two_checks { code = 26Z; holds_ = some_wrong l 4Z 12Z 0Z 1Z } { code = 28Z; holds_ = wrong_at l 3Z (-1_000_000_000_000Z) 1_000_000_000_000Z };
  let one = values_at l 4Z 4Z in let two = values_at l 8Z 4Z in let three = values_at l 12Z 4Z in
  ends_right_def (water_question l) (water_checks l) (match a with [] -> false | _ :: r -> water_say gap dry index one two three r) a;
  alone_told 2Z; alone_told 26Z; alone_told 28Z; words_from_def l 0Z; words_up l; place_is l 0Z; place_is l 1Z; place_is l 2Z; place_is l 3Z; range_is 0Z gap 3Z; range_is 0Z dry 1Z; from_to_def 0Z gap 3Z; from_to_def 0Z dry 1Z;
  match l with
  | _ :: Word (Some _) :: Word (Some _) :: Word _ :: rest ->
    amount_from l 4Z; Place_laws.amount_up rest; figures_are l 4Z 12Z; past_is l 4Z 4Z; past_is l 4Z 8Z; figures_are l 4Z 4Z; figures_are l 8Z 4Z; figures_are l 12Z 4Z; words_parted l 4Z 4Z 8Z 0Z 1Z; words_parted l 8Z 4Z 4Z 0Z 1Z;
    four_at l 4Z; four_at l 8Z; four_at l 12Z; four_votes_def one; four_votes_def two; four_votes_def three; values_size l 4Z 4Z; values_size l 8Z 4Z; values_size l 12Z 4Z; Row_spec.is_allowed_def index; between_is l 3Z (-1_000_000_000_000Z) 1_000_000_000_000Z;
    begins_told (water_answer gap dry index one two three); if water_question l && four_votes one && four_votes two && four_votes three then water_told gap dry index one two three else ()
  | _ -> ()
let (water_reply_one @ total) (l : word list) (a : {a : t option list | water_right l a}) (b : {b : t option list | water_right l b}) : {u : unit | a === b} =
  let gap = number_at l 1Z in let dry = number_at l 2Z in let index = value_at l 3Z in let one = values_at l 4Z 4Z in let two = values_at l 8Z 4Z in let three = values_at l 12Z 4Z in water_right_def l a; water_right_def l b;
  ends_one (water_question l) (water_checks l) a b (match a with [] -> false | _ :: r -> water_say gap dry index one two three r) (match b with [] -> false | _ :: r -> water_say gap dry index one two three r) (fun _ ->
    Window_laws.first_same a b; match a, b with _ :: r, _ :: s -> water_one gap dry index one two three r s | _ -> ())
