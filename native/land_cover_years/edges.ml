(* The worked examples 1 to 16 of the rule and one from its section 8, proved for part C. *)
open Years_spec
open Corrected

type year = {c : int | Plain.good_class c}
type extra = {c : int | Plain.good_crop c}
type flag = {v : int | v = 0 || v = 1}

let[@def transparent] ask (later : int) (same : int) (again : int) = { table = Table.default; later; same; again }

(* {1 What the answer is for six, seven and eight years}  In the words of [plain.ml]. *)

(* The class of a kind [k], for the raw class [own], the crop class [extra] and the class [before]. *)
let[@def transparent] named (k : int) (own : int) (extra : int) (before : int) =
  if k = Plain.group own then own else if k = 8 then (if extra = 0 then 8 else extra)
  else if k = 2 then (if before = 2 || before = 3 || before = 4 then before else 2) else k

(* The kind of a later year with raw class [own], after a year of kind [a] and before one with the class [next]. *)
let[@def transparent] later_on (a : int) (own : int) (next : int) = if Plain.group next = a && Table.allowed (Plain.group own) a then a else Plain.group own

let[@def transparent] letters (a : int) (b : int) (c : int) (d : int) (e : int) (f : int) =
  { k1 = Plain.group a; k2 = Plain.group b; k3 = Plain.group c; k4 = Plain.group d; k5 = Plain.group e; k6 = Plain.group f }

(* A list with [v] in front of [m]. *)
let (front @ total) (v : int) (m : int list) : {u : unit | let l = v :: m in
    Plain.nth l 0 = v && Plain.nth l 1 = Plain.nth m 0 && Plain.nth l 2 = Plain.nth m 1 && Plain.nth l 3 = Plain.nth m 2 && Plain.nth l 4 = Plain.nth m 3
    && Plain.nth l 5 = Plain.nth m 4 && Plain.nth l 6 = Plain.nth m 5 && Plain.nth l 7 = Plain.nth m 6 && size l = (if 40 <= size m then 41 else size m + 1)
    && classes_good l = (Plain.good_class v && classes_good m) && crops_good l = (Plain.good_crop v && crops_good m)} =
  let l = v :: m in
  size_def l; classes_good_def l; crops_good_def l; is_class_def v; is_crop_def v;
  Plain.nth_def l 0; Plain.nth_def l 1; Plain.nth_def l 2; Plain.nth_def l 3; Plain.nth_def l 4; Plain.nth_def l 5; Plain.nth_def l 6; Plain.nth_def l 7

let (empty @ total) () : {u : unit | size [] = 0 && classes_good [] && crops_good []} = size_def []; classes_good_def []; crops_good_def []

let[@def] rest (l : int list) : int list = match l with [] -> [] | _ :: m -> m

(* A list that is not empty is its first number and the rest. *)
let (apart @ total) (l : {l : int list | 0 < size l && size l <= 40}) : {u : unit | let m = rest l in
    l === Plain.nth l 0 :: m && size m = size l - 1
    && Plain.nth l 1 = Plain.nth m 0 && Plain.nth l 2 = Plain.nth m 1 && Plain.nth l 3 = Plain.nth m 2 && Plain.nth l 4 = Plain.nth m 3
    && Plain.nth l 5 = Plain.nth m 4 && Plain.nth l 6 = Plain.nth m 5 && Plain.nth l 7 = Plain.nth m 6} =
  size_def l; rest_def l; Lists.size_range (rest l);
  match l with [] -> () | v :: m -> front v m

let (nothing @ total) (l : {l : int list | size l = 0}) : {u : unit | l === []} = Lists.size_range l

(* The lists of six, seven and eight numbers are what stands in their places. *)
let (six_long @ total) (l : {l : int list | size l = 6}) :
    {u : unit | l === [Plain.nth l 0; Plain.nth l 1; Plain.nth l 2; Plain.nth l 3; Plain.nth l 4; Plain.nth l 5]} =
  apart l; let m = rest l in apart m; let m = rest m in apart m; let m = rest m in apart m; let m = rest m in apart m; let m = rest m in apart m; nothing (rest m)

let (seven_long @ total) (l : {l : int list | size l = 7}) :
    {u : unit | l === [Plain.nth l 0; Plain.nth l 1; Plain.nth l 2; Plain.nth l 3; Plain.nth l 4; Plain.nth l 5; Plain.nth l 6]} =
  apart l; six_long (rest l)

let (eight_long @ total) (l : {l : int list | size l = 8}) :
    {u : unit | l === [Plain.nth l 0; Plain.nth l 1; Plain.nth l 2; Plain.nth l 3; Plain.nth l 4; Plain.nth l 5; Plain.nth l 6; Plain.nth l 7]} =
  apart l; seven_long (rest l)

let (six_given @ total) (a : int) (b : int) (c : int) (d : int) (e : int) (f : int) : {u : unit | let l = [a; b; c; d; e; f] in
    Plain.nth l 0 = a && Plain.nth l 1 = b && Plain.nth l 2 = c && Plain.nth l 3 = d && Plain.nth l 4 = e && Plain.nth l 5 = f && size l = 6
    && classes_good l = (Plain.good_class a && Plain.good_class b && Plain.good_class c && Plain.good_class d && Plain.good_class e && Plain.good_class f)
    && crops_good l = (Plain.good_crop a && Plain.good_crop b && Plain.good_crop c && Plain.good_crop d && Plain.good_crop e && Plain.good_crop f)} =
  empty (); front f []; front e [f]; front d [e; f]; front c [d; e; f]; front b [c; d; e; f]; front a [b; c; d; e; f]

(* The input is accepted, and here is what is returned. *)
let (returned @ total) (later : flag) (same : flag) (again : flag)
    (h : {h : history | 6 <= size h.y && size h.y <= 40 && size h.crop = size h.y && classes_good h.y && crops_good h.crop}) :
    {o : result | answer (ask later same again) h === Some o} =
  let r = ask later same again in
  Table.good (); rule_good_def r; yes_or_no_def later; yes_or_no_def same; yes_or_no_def again; history_good_def h; answer_def r h;
  result_of r h

(* One year of it. *)
let (year_is @ total) (later : flag) (same : flag) (again : flag) (h : history) (o : {o : result | answer (ask later same again) h === Some o}) (t : {t : int | 1 <= t && t <= size h.y}) :
    {u : unit | size o.classes = size h.y && Plain.has_length o.status (size h.y) && (
      let n = size h.y in let own = Plain.nth h.y (t - 1) in let extra = Plain.nth h.crop (t - 1) in let c = Plain.nth o.classes (t - 1) in
      let s = Plain.told_all (ask later same again) (letters (Plain.nth h.y 0) (Plain.nth h.y 1) (Plain.nth h.y 2) (Plain.nth h.y 3) (Plain.nth h.y 4) (Plain.nth h.y 5)) in
      let k = if t <= 5 || n = 6 then Plain.letter s t else if t = n then Plain.group own else later_on (Plain.group (Plain.nth o.classes (t - 2))) own (Plain.nth h.y t) in
      c = named k own extra (if t = 1 then 0 else if t <= 5 || n = 6 then Plain.nth h.y (t - 2) else Plain.nth o.classes (t - 2))
      && Plain.group c = k && Plain.nth o.status (t - 1) = (if t < n then 1 else 0))} =
  let r = ask later same again in let n = size h.y in
  Told.says r h o t; Told.at_year r h o t; Plain.says_def r h o n t; Plain.kind_says_def r h.y o.classes n t; Plain.class_says_def h.y h.crop o.classes n t; Plain.status_says_def o.status n t;
  if 1 < t then Table.turns (Plain.group (Plain.nth h.y (t - 1))) (Plain.group (Plain.nth o.classes (t - 2))) else ()

let (six @ total) (later : flag) (same : flag) (again : flag) (a : year) (b : year) (c : year) (d : year) (e : year) (f : year) (x : extra) :
    {u : unit | answer (ask later same again) { y = [a; b; c; d; e; f]; crop = [x; x; x; x; x; x] } === (
      let s = Plain.told_all (ask later same again) (letters a b c d e f) in
      Some { classes = [named s.k1 a x 0; named s.k2 b x a; named s.k3 c x b; named s.k4 d x c; named s.k5 e x d; named s.k6 f x e]; status = [1; 1; 1; 1; 1; 0] })} =
  let y = [a; b; c; d; e; f] in let crop = [x; x; x; x; x; x] in let h = { y; crop } in
  six_given a b c d e f; six_given x x x x x x;
  let o = returned later same again h in
  let s = Plain.told_all (ask later same again) (letters a b c d e f) in
  year_is later same again h o 1; year_is later same again h o 2; year_is later same again h o 3; year_is later same again h o 4; year_is later same again h o 5; year_is later same again h o 6;
  Plain.letter_def s 1; Plain.letter_def s 2; Plain.letter_def s 3; Plain.letter_def s 4; Plain.letter_def s 5; Plain.letter_def s 6;
  Agree.has_size o.status 6; six_long o.classes; six_long o.status

let (seven @ total) (a : year) (b : year) (c : year) (d : year) (e : year) (f : year) (g : year) (x : extra) :
    {u : unit | answer (ask 0 0 0) { y = [a; b; c; d; e; f; g]; crop = [x; x; x; x; x; x; x] } === (
      let s = Plain.told_all (ask 0 0 0) (letters a b c d e f) in
      let o5 = named s.k5 e x d in let o6 = named (later_on s.k5 f g) f x o5 in
      Some { classes = [named s.k1 a x 0; named s.k2 b x a; named s.k3 c x b; named s.k4 d x c; o5; o6; g]; status = [1; 1; 1; 1; 1; 1; 0] })} =
  let y = [a; b; c; d; e; f; g] in let crop = [x; x; x; x; x; x; x] in let h = { y; crop } in
  six_given b c d e f g; six_given x x x x x x; front a [b; c; d; e; f; g]; front x [x; x; x; x; x; x];
  let o = returned 0 0 0 h in
  let s = Plain.told_all (ask 0 0 0) (letters a b c d e f) in
  year_is 0 0 0 h o 1; year_is 0 0 0 h o 2; year_is 0 0 0 h o 3; year_is 0 0 0 h o 4; year_is 0 0 0 h o 5; year_is 0 0 0 h o 6; year_is 0 0 0 h o 7;
  Plain.letter_def s 1; Plain.letter_def s 2; Plain.letter_def s 3; Plain.letter_def s 4; Plain.letter_def s 5;
  Agree.has_size o.status 7; seven_long o.classes; seven_long o.status

let (eight @ total) (a : year) (b : year) (c : year) (d : year) (e : year) (f : year) (g : year) (i : year) (x : extra) :
    {u : unit | answer (ask 0 0 0) { y = [a; b; c; d; e; f; g; i]; crop = [x; x; x; x; x; x; x; x] } === (
      let s = Plain.told_all (ask 0 0 0) (letters a b c d e f) in
      let k6 = later_on s.k5 f g in let k7 = later_on k6 g i in
      let o5 = named s.k5 e x d in let o6 = named k6 f x o5 in
      Some { classes = [named s.k1 a x 0; named s.k2 b x a; named s.k3 c x b; named s.k4 d x c; o5; o6; named k7 g x o6; i]; status = [1; 1; 1; 1; 1; 1; 1; 0] })} =
  let y = [a; b; c; d; e; f; g; i] in let crop = [x; x; x; x; x; x; x; x] in let h = { y; crop } in
  six_given c d e f g i; six_given x x x x x x; front b [c; d; e; f; g; i]; front a [b; c; d; e; f; g; i]; front x [x; x; x; x; x; x]; front x [x; x; x; x; x; x; x];
  let o = returned 0 0 0 h in
  let s = Plain.told_all (ask 0 0 0) (letters a b c d e f) in
  year_is 0 0 0 h o 1; year_is 0 0 0 h o 2; year_is 0 0 0 h o 3; year_is 0 0 0 h o 4; year_is 0 0 0 h o 5; year_is 0 0 0 h o 6; year_is 0 0 0 h o 7; year_is 0 0 0 h o 8;
  Plain.letter_def s 1; Plain.letter_def s 2; Plain.letter_def s 3; Plain.letter_def s 4; Plain.letter_def s 5;
  Agree.has_size o.status 8; eight_long o.classes; eight_long o.status

(* {1 The examples} *)

(* 1. Single. *)
let (ex_1_a @ total) () : {u : unit | answer (ask 0 0 0) { y = [8; 8; 1; 8; 8; 8]; crop = [9; 9; 9; 9; 9; 9] } === Some { classes = [8; 8; 9; 8; 8; 8]; status = [1; 1; 1; 1; 1; 0] }} =
  six 0 0 0 8 8 1 8 8 8 9; Plain.group_def 1; Plain.group_def 8; Table.turns 1 1; Table.turns 1 8; Table.turns 8 1; Table.turns 8 8; Plain.told_all_def (ask 0 0 0) { k1 = 8; k2 = 8; k3 = 1; k4 = 8; k5 = 8; k6 = 8 }; Plain.told_def Table.default 0 0 { k1 = 8; k2 = 8; k3 = 1; k4 = 8; k5 = 8; k6 = 8 }
let (ex_1_b @ total) () : {u : unit | answer (ask 0 0 0) { y = [8; 8; 1; 8; 8; 8]; crop = [0; 0; 0; 0; 0; 0] } === Some { classes = [8; 8; 8; 8; 8; 8]; status = [1; 1; 1; 1; 1; 0] }} =
  six 0 0 0 8 8 1 8 8 8 0; Plain.group_def 1; Plain.group_def 8; Table.turns 1 1; Table.turns 1 8; Table.turns 8 1; Table.turns 8 8; Plain.told_all_def (ask 0 0 0) { k1 = 8; k2 = 8; k3 = 1; k4 = 8; k5 = 8; k6 = 8 }; Plain.told_def Table.default 0 0 { k1 = 8; k2 = 8; k3 = 1; k4 = 8; k5 = 8; k6 = 8 }

(* 2. Not allowed. *)
let (ex_2 @ total) () : {u : unit | answer (ask 0 0 0) { y = [3; 3; 8; 3; 3; 3]; crop = [9; 9; 9; 9; 9; 9] } === Some { classes = [3; 3; 8; 3; 3; 3]; status = [1; 1; 1; 1; 1; 0] }} =
  six 0 0 0 3 3 8 3 3 3 9; Plain.group_def 3; Plain.group_def 8; Table.turns 2 2; Table.turns 2 8; Table.turns 8 2; Table.turns 8 8; Plain.told_all_def (ask 0 0 0) { k1 = 2; k2 = 2; k3 = 8; k4 = 2; k5 = 2; k6 = 2 }; Plain.told_def Table.default 0 0 { k1 = 2; k2 = 2; k3 = 8; k4 = 2; k5 = 2; k6 = 2 }

(* 3. Water. *)
let (ex_3_a @ total) () : {u : unit | answer (ask 0 0 0) { y = [3; 4; 6; 3; 3; 3]; crop = [9; 9; 9; 9; 9; 9] } === Some { classes = [3; 4; 4; 3; 3; 3]; status = [1; 1; 1; 1; 1; 0] }} =
  six 0 0 0 3 4 6 3 3 3 9; Plain.group_def 3; Plain.group_def 4; Plain.group_def 6; Table.turns 2 2; Table.turns 2 6; Table.turns 6 2; Table.turns 6 6; Plain.told_all_def (ask 0 0 0) { k1 = 2; k2 = 2; k3 = 6; k4 = 2; k5 = 2; k6 = 2 }; Plain.told_def Table.default 0 0 { k1 = 2; k2 = 2; k3 = 6; k4 = 2; k5 = 2; k6 = 2 }
let (ex_3_b @ total) () : {u : unit | answer (ask 0 0 0) { y = [6; 6; 3; 6; 6; 6]; crop = [9; 9; 9; 9; 9; 9] } === Some { classes = [6; 6; 6; 6; 6; 6]; status = [1; 1; 1; 1; 1; 0] }} =
  six 0 0 0 6 6 3 6 6 6 9; Plain.group_def 3; Plain.group_def 6; Table.turns 2 2; Table.turns 2 6; Table.turns 6 2; Table.turns 6 6; Plain.told_all_def (ask 0 0 0) { k1 = 6; k2 = 6; k3 = 2; k4 = 6; k5 = 6; k6 = 6 }; Plain.told_def Table.default 0 0 { k1 = 6; k2 = 6; k3 = 2; k4 = 6; k5 = 6; k6 = 6 }

(* 4. Two singles. *)
let (ex_4 @ total) () : {u : unit | answer (ask 0 0 0) { y = [6; 7; 6; 12; 6; 6]; crop = [9; 9; 9; 9; 9; 9] } === Some { classes = [6; 6; 6; 6; 6; 6]; status = [1; 1; 1; 1; 1; 0] }} =
  six 0 0 0 6 7 6 12 6 6 9; Plain.group_def 6; Plain.group_def 7; Plain.group_def 12; Table.turns 6 6; Table.turns 6 7; Table.turns 6 12; Table.turns 7 6; Table.turns 7 7; Table.turns 7 12; Table.turns 12 6; Table.turns 12 7; Table.turns 12 12; Plain.told_all_def (ask 0 0 0) { k1 = 6; k2 = 7; k3 = 6; k4 = 12; k5 = 6; k6 = 6 }; Plain.told_def Table.default 0 0 { k1 = 6; k2 = 7; k3 = 6; k4 = 12; k5 = 6; k6 = 6 }

(* 5. Run of two, a tie, and a loser outside the run. *)
let (ex_5_a @ total) () : {u : unit | answer (ask 0 0 0) { y = [6; 7; 6; 7; 7; 7]; crop = [9; 9; 9; 9; 9; 9] } === Some { classes = [7; 7; 7; 7; 7; 7]; status = [1; 1; 1; 1; 1; 0] }} =
  six 0 0 0 6 7 6 7 7 7 9; Plain.group_def 6; Plain.group_def 7; Table.turns 6 6; Table.turns 6 7; Table.turns 7 6; Table.turns 7 7; Plain.told_all_def (ask 0 0 0) { k1 = 6; k2 = 7; k3 = 6; k4 = 7; k5 = 7; k6 = 7 }; Plain.told_def Table.default 0 0 { k1 = 6; k2 = 7; k3 = 6; k4 = 7; k5 = 7; k6 = 7 }
let (ex_5_b @ total) () : {u : unit | answer (ask 0 0 0) { y = [6; 7; 6; 7; 12; 12]; crop = [9; 9; 9; 9; 9; 9] } === Some { classes = [6; 6; 6; 6; 12; 12]; status = [1; 1; 1; 1; 1; 0] }} =
  six 0 0 0 6 7 6 7 12 12 9; Plain.group_def 6; Plain.group_def 7; Plain.group_def 12; Table.turns 6 6; Table.turns 6 7; Table.turns 6 12; Table.turns 7 6; Table.turns 7 7; Table.turns 7 12; Table.turns 12 6; Table.turns 12 7; Table.turns 12 12; Plain.told_all_def (ask 0 0 0) { k1 = 6; k2 = 7; k3 = 6; k4 = 7; k5 = 12; k6 = 12 }; Plain.told_def Table.default 0 0 { k1 = 6; k2 = 7; k3 = 6; k4 = 7; k5 = 12; k6 = 12 }
let (ex_5_c @ total) () : {u : unit | answer (ask 1 0 0) { y = [6; 7; 6; 7; 12; 12]; crop = [9; 9; 9; 9; 9; 9] } === Some { classes = [7; 7; 7; 7; 12; 12]; status = [1; 1; 1; 1; 1; 0] }} =
  six 1 0 0 6 7 6 7 12 12 9; Plain.group_def 6; Plain.group_def 7; Plain.group_def 12; Table.turns 6 6; Table.turns 6 7; Table.turns 6 12; Table.turns 7 6; Table.turns 7 7; Table.turns 7 12; Table.turns 12 6; Table.turns 12 7; Table.turns 12 12; Plain.told_all_def (ask 1 0 0) { k1 = 6; k2 = 7; k3 = 6; k4 = 7; k5 = 12; k6 = 12 }; Plain.told_def Table.default 1 0 { k1 = 6; k2 = 7; k3 = 6; k4 = 7; k5 = 12; k6 = 12 }
let (ex_5_d @ total) () : {u : unit | answer (ask 0 0 0) { y = [6; 6; 7; 6; 7; 7]; crop = [9; 9; 9; 9; 9; 9] } === Some { classes = [6; 6; 6; 6; 6; 6]; status = [1; 1; 1; 1; 1; 0] }} =
  six 0 0 0 6 6 7 6 7 7 9; Plain.group_def 6; Plain.group_def 7; Table.turns 6 6; Table.turns 6 7; Table.turns 7 6; Table.turns 7 7; Plain.told_all_def (ask 0 0 0) { k1 = 6; k2 = 6; k3 = 7; k4 = 6; k5 = 7; k6 = 7 }; Plain.told_def Table.default 0 0 { k1 = 6; k2 = 6; k3 = 7; k4 = 6; k5 = 7; k6 = 7 }

(* 6. Runs of three and four. *)
let (ex_6_a @ total) () : {u : unit | answer (ask 0 0 0) { y = [6; 7; 6; 7; 6; 8]; crop = [9; 9; 9; 9; 9; 9] } === Some { classes = [6; 6; 6; 6; 6; 8]; status = [1; 1; 1; 1; 1; 0] }} =
  six 0 0 0 6 7 6 7 6 8 9; Plain.group_def 6; Plain.group_def 7; Plain.group_def 8; Table.turns 6 6; Table.turns 6 7; Table.turns 6 8; Table.turns 7 6; Table.turns 7 7; Table.turns 7 8; Table.turns 8 6; Table.turns 8 7; Table.turns 8 8; Plain.told_all_def (ask 0 0 0) { k1 = 6; k2 = 7; k3 = 6; k4 = 7; k5 = 6; k6 = 8 }; Plain.told_def Table.default 0 0 { k1 = 6; k2 = 7; k3 = 6; k4 = 7; k5 = 6; k6 = 8 }
let (ex_6_b @ total) () : {u : unit | answer (ask 0 0 0) { y = [6; 7; 6; 7; 6; 7]; crop = [9; 9; 9; 9; 9; 9] } === Some { classes = [6; 6; 6; 6; 6; 6]; status = [1; 1; 1; 1; 1; 0] }} =
  six 0 0 0 6 7 6 7 6 7 9; Plain.group_def 6; Plain.group_def 7; Table.turns 6 6; Table.turns 6 7; Table.turns 7 6; Table.turns 7 7; Plain.told_all_def (ask 0 0 0) { k1 = 6; k2 = 7; k3 = 6; k4 = 7; k5 = 6; k6 = 7 }; Plain.told_def Table.default 0 0 { k1 = 6; k2 = 7; k3 = 6; k4 = 7; k5 = 6; k6 = 7 }

(* 7. Run of two and a single year. *)
let (ex_7 @ total) () : {u : unit | answer (ask 0 0 0) { y = [6; 7; 6; 7; 12; 7]; crop = [9; 9; 9; 9; 9; 9] } === Some { classes = [7; 7; 7; 7; 7; 7]; status = [1; 1; 1; 1; 1; 0] }} =
  six 0 0 0 6 7 6 7 12 7 9; Plain.group_def 6; Plain.group_def 7; Plain.group_def 12; Table.turns 6 6; Table.turns 6 7; Table.turns 6 12; Table.turns 7 6; Table.turns 7 7; Table.turns 7 12; Table.turns 12 6; Table.turns 12 7; Table.turns 12 12; Plain.told_all_def (ask 0 0 0) { k1 = 6; k2 = 7; k3 = 6; k4 = 7; k5 = 12; k6 = 7 }; Plain.told_def Table.default 0 0 { k1 = 6; k2 = 7; k3 = 6; k4 = 7; k5 = 12; k6 = 7 }

(* 8. Pairs. *)
let (ex_8_a @ total) () : {u : unit | answer (ask 0 0 0) { y = [6; 6; 7; 12; 6; 6]; crop = [9; 9; 9; 9; 9; 9] } === Some { classes = [6; 6; 6; 6; 6; 6]; status = [1; 1; 1; 1; 1; 0] }} =
  six 0 0 0 6 6 7 12 6 6 9; Plain.group_def 6; Plain.group_def 7; Plain.group_def 12; Table.turns 6 6; Table.turns 6 7; Table.turns 6 12; Table.turns 7 6; Table.turns 7 7; Table.turns 7 12; Table.turns 12 6; Table.turns 12 7; Table.turns 12 12; Plain.told_all_def (ask 0 0 0) { k1 = 6; k2 = 6; k3 = 7; k4 = 12; k5 = 6; k6 = 6 }; Plain.told_def Table.default 0 0 { k1 = 6; k2 = 6; k3 = 7; k4 = 12; k5 = 6; k6 = 6 }
let (ex_8_b @ total) () : {u : unit | answer (ask 0 0 0) { y = [6; 6; 7; 7; 6; 6]; crop = [9; 9; 9; 9; 9; 9] } === Some { classes = [6; 6; 7; 7; 6; 6]; status = [1; 1; 1; 1; 1; 0] }} =
  six 0 0 0 6 6 7 7 6 6 9; Plain.group_def 6; Plain.group_def 7; Table.turns 6 6; Table.turns 6 7; Table.turns 7 6; Table.turns 7 7; Plain.told_all_def (ask 0 0 0) { k1 = 6; k2 = 6; k3 = 7; k4 = 7; k5 = 6; k6 = 6 }; Plain.told_def Table.default 0 0 { k1 = 6; k2 = 6; k3 = 7; k4 = 7; k5 = 6; k6 = 6 }
let (ex_8_c @ total) () : {u : unit | answer (ask 0 1 0) { y = [6; 6; 7; 7; 6; 6]; crop = [9; 9; 9; 9; 9; 9] } === Some { classes = [6; 6; 6; 6; 6; 6]; status = [1; 1; 1; 1; 1; 0] }} =
  six 0 1 0 6 6 7 7 6 6 9; Plain.group_def 6; Plain.group_def 7; Table.turns 6 6; Table.turns 6 7; Table.turns 7 6; Table.turns 7 7; Plain.told_all_def (ask 0 1 0) { k1 = 6; k2 = 6; k3 = 7; k4 = 7; k5 = 6; k6 = 6 }; Plain.told_def Table.default 0 1 { k1 = 6; k2 = 6; k3 = 7; k4 = 7; k5 = 6; k6 = 6 }
let (ex_8_d @ total) () : {u : unit | answer (ask 0 1 0) { y = [6; 7; 7; 6; 6; 7]; crop = [9; 9; 9; 9; 9; 9] } === Some { classes = [6; 6; 6; 6; 6; 7]; status = [1; 1; 1; 1; 1; 0] }} =
  six 0 1 0 6 7 7 6 6 7 9; Plain.group_def 6; Plain.group_def 7; Table.turns 6 6; Table.turns 6 7; Table.turns 7 6; Table.turns 7 7; Plain.told_all_def (ask 0 1 0) { k1 = 6; k2 = 7; k3 = 7; k4 = 6; k5 = 6; k6 = 7 }; Plain.told_def Table.default 0 1 { k1 = 6; k2 = 7; k3 = 7; k4 = 6; k5 = 6; k6 = 7 }
let (ex_8_e @ total) () : {u : unit | answer (ask 0 0 0) { y = [12; 6; 7; 1; 6; 12]; crop = [9; 9; 9; 9; 9; 9] } === Some { classes = [12; 6; 7; 1; 6; 12]; status = [1; 1; 1; 1; 1; 0] }} =
  six 0 0 0 12 6 7 1 6 12 9; Plain.group_def 1; Plain.group_def 6; Plain.group_def 7; Plain.group_def 12; Table.turns 1 1; Table.turns 1 6; Table.turns 1 7; Table.turns 1 12; Table.turns 6 1; Table.turns 6 6; Table.turns 6 7; Table.turns 6 12; Table.turns 7 1; Table.turns 7 6; Table.turns 7 7; Table.turns 7 12; Table.turns 12 1; Table.turns 12 6; Table.turns 12 7; Table.turns 12 12; Plain.told_all_def (ask 0 0 0) { k1 = 12; k2 = 6; k3 = 7; k4 = 1; k5 = 6; k6 = 12 }; Plain.told_def Table.default 0 0 { k1 = 12; k2 = 6; k3 = 7; k4 = 1; k5 = 6; k6 = 12 }
let (ex_8_f @ total) () : {u : unit | answer (ask 0 0 0) { y = [1; 1; 7; 8; 1; 8]; crop = [9; 9; 9; 9; 9; 9] } === Some { classes = [1; 1; 7; 8; 9; 8]; status = [1; 1; 1; 1; 1; 0] }} =
  six 0 0 0 1 1 7 8 1 8 9; Plain.group_def 1; Plain.group_def 7; Plain.group_def 8; Table.turns 1 1; Table.turns 1 7; Table.turns 1 8; Table.turns 7 1; Table.turns 7 7; Table.turns 7 8; Table.turns 8 1; Table.turns 8 7; Table.turns 8 8; Plain.told_all_def (ask 0 0 0) { k1 = 1; k2 = 1; k3 = 7; k4 = 8; k5 = 1; k6 = 8 }; Plain.told_def Table.default 0 0 { k1 = 1; k2 = 1; k3 = 7; k4 = 8; k5 = 1; k6 = 8 }

(* 9. Again. *)
let (ex_9_a @ total) () : {u : unit | answer (ask 0 0 0) { y = [6; 7; 6; 7; 8; 6]; crop = [9; 9; 9; 9; 9; 9] } === Some { classes = [6; 6; 6; 6; 8; 6]; status = [1; 1; 1; 1; 1; 0] }} =
  six 0 0 0 6 7 6 7 8 6 9; Plain.group_def 6; Plain.group_def 7; Plain.group_def 8; Table.turns 6 6; Table.turns 6 7; Table.turns 6 8; Table.turns 7 6; Table.turns 7 7; Table.turns 7 8; Table.turns 8 6; Table.turns 8 7; Table.turns 8 8; Plain.told_all_def (ask 0 0 0) { k1 = 6; k2 = 7; k3 = 6; k4 = 7; k5 = 8; k6 = 6 }; Plain.told_def Table.default 0 0 { k1 = 6; k2 = 7; k3 = 6; k4 = 7; k5 = 8; k6 = 6 }
let (ex_9_b @ total) () : {u : unit | answer (ask 0 0 1) { y = [6; 7; 6; 7; 8; 6]; crop = [9; 9; 9; 9; 9; 9] } === Some { classes = [6; 6; 6; 6; 6; 6]; status = [1; 1; 1; 1; 1; 0] }} =
  six 0 0 1 6 7 6 7 8 6 9; Plain.group_def 6; Plain.group_def 7; Plain.group_def 8; Table.turns 6 6; Table.turns 6 7; Table.turns 6 8; Table.turns 7 6; Table.turns 7 7; Table.turns 7 8; Table.turns 8 6; Table.turns 8 7; Table.turns 8 8; Plain.told_all_def (ask 0 0 1) { k1 = 6; k2 = 7; k3 = 6; k4 = 7; k5 = 8; k6 = 6 }; Plain.told_def Table.default 0 0 { k1 = 6; k2 = 7; k3 = 6; k4 = 7; k5 = 8; k6 = 6 }; Plain.told_def Table.default 0 0 { k1 = 6; k2 = 6; k3 = 6; k4 = 6; k5 = 8; k6 = 6 }; Plain.told_def Table.default 0 0 { k1 = 6; k2 = 6; k3 = 6; k4 = 6; k5 = 6; k6 = 6 }
let (ex_9_c @ total) () : {u : unit | answer (ask 0 0 0) { y = [1; 7; 1; 8; 7; 1]; crop = [9; 9; 9; 9; 9; 9] } === Some { classes = [1; 1; 1; 8; 7; 1]; status = [1; 1; 1; 1; 1; 0] }} =
  six 0 0 0 1 7 1 8 7 1 9; Plain.group_def 1; Plain.group_def 7; Plain.group_def 8; Table.turns 1 1; Table.turns 1 7; Table.turns 1 8; Table.turns 7 1; Table.turns 7 7; Table.turns 7 8; Table.turns 8 1; Table.turns 8 7; Table.turns 8 8; Plain.told_all_def (ask 0 0 0) { k1 = 1; k2 = 7; k3 = 1; k4 = 8; k5 = 7; k6 = 1 }; Plain.told_def Table.default 0 0 { k1 = 1; k2 = 7; k3 = 1; k4 = 8; k5 = 7; k6 = 1 }
let (ex_9_d @ total) () : {u : unit | answer (ask 0 0 1) { y = [1; 7; 1; 8; 7; 1]; crop = [9; 9; 9; 9; 9; 9] } === Some { classes = [1; 1; 1; 1; 1; 1]; status = [1; 1; 1; 1; 1; 0] }} =
  six 0 0 1 1 7 1 8 7 1 9; Plain.group_def 1; Plain.group_def 7; Plain.group_def 8; Table.turns 1 1; Table.turns 1 7; Table.turns 1 8; Table.turns 7 1; Table.turns 7 7; Table.turns 7 8; Table.turns 8 1; Table.turns 8 7; Table.turns 8 8; Plain.told_all_def (ask 0 0 1) { k1 = 1; k2 = 7; k3 = 1; k4 = 8; k5 = 7; k6 = 1 }; Plain.told_def Table.default 0 0 { k1 = 1; k2 = 7; k3 = 1; k4 = 8; k5 = 7; k6 = 1 }; Plain.told_def Table.default 0 0 { k1 = 1; k2 = 1; k3 = 1; k4 = 8; k5 = 7; k6 = 1 }; Plain.told_def Table.default 0 0 { k1 = 1; k2 = 1; k3 = 1; k4 = 1; k5 = 1; k6 = 1 }

(* 10. Water unknown. *)
let (ex_10 @ total) () : {u : unit | answer (ask 0 0 0) { y = [6; 3; 6; 3; 3; 3]; crop = [9; 9; 9; 9; 9; 9] } === Some { classes = [2; 3; 3; 3; 3; 3]; status = [1; 1; 1; 1; 1; 0] }} =
  six 0 0 0 6 3 6 3 3 3 9; Plain.group_def 3; Plain.group_def 6; Table.turns 2 2; Table.turns 2 6; Table.turns 6 2; Table.turns 6 6; Plain.told_all_def (ask 0 0 0) { k1 = 6; k2 = 2; k3 = 6; k4 = 2; k5 = 2; k6 = 2 }; Plain.told_def Table.default 0 0 { k1 = 6; k2 = 2; k3 = 6; k4 = 2; k5 = 2; k6 = 2 }

(* 11. Gaps. *)
let (ex_11_a @ total) () : {u : unit | answer (ask 0 0 0) { y = [0; 8; 0; 8; 8; 8]; crop = [9; 9; 9; 9; 9; 9] } === Some { classes = [0; 8; 0; 8; 8; 8]; status = [1; 1; 1; 1; 1; 0] }} =
  six 0 0 0 0 8 0 8 8 8 9; Plain.group_def 0; Plain.group_def 8; Table.turns 0 0; Table.turns 0 8; Table.turns 8 0; Table.turns 8 8; Plain.told_all_def (ask 0 0 0) { k1 = 0; k2 = 8; k3 = 0; k4 = 8; k5 = 8; k6 = 8 }; Plain.told_def Table.default 0 0 { k1 = 0; k2 = 8; k3 = 0; k4 = 8; k5 = 8; k6 = 8 }
let (ex_11_b @ total) () : {u : unit | answer (ask 0 0 0) { y = [0; 0; 0; 0; 0; 0]; crop = [9; 9; 9; 9; 9; 9] } === Some { classes = [0; 0; 0; 0; 0; 0]; status = [1; 1; 1; 1; 1; 0] }} =
  six 0 0 0 0 0 0 0 0 0 9; Plain.group_def 0; Table.turns 0 0; Plain.told_all_def (ask 0 0 0) { k1 = 0; k2 = 0; k3 = 0; k4 = 0; k5 = 0; k6 = 0 }; Plain.told_def Table.default 0 0 { k1 = 0; k2 = 0; k3 = 0; k4 = 0; k5 = 0; k6 = 0 }

(* 12. The last year is provisional, and one more year settles it. *)
let (ex_12_a @ total) () : {u : unit | answer (ask 0 0 0) { y = [6; 6; 6; 6; 6; 7]; crop = [9; 9; 9; 9; 9; 9] } === Some { classes = [6; 6; 6; 6; 6; 7]; status = [1; 1; 1; 1; 1; 0] }} =
  six 0 0 0 6 6 6 6 6 7 9; Plain.group_def 6; Plain.group_def 7; Table.turns 6 6; Table.turns 6 7; Table.turns 7 6; Table.turns 7 7; Plain.told_all_def (ask 0 0 0) { k1 = 6; k2 = 6; k3 = 6; k4 = 6; k5 = 6; k6 = 7 }; Plain.told_def Table.default 0 0 { k1 = 6; k2 = 6; k3 = 6; k4 = 6; k5 = 6; k6 = 7 }
let (ex_12_b @ total) () : {u : unit | answer (ask 0 0 0) { y = [6; 6; 6; 6; 6; 7; 6]; crop = [9; 9; 9; 9; 9; 9; 9] } === Some { classes = [6; 6; 6; 6; 6; 6; 6]; status = [1; 1; 1; 1; 1; 1; 0] }} =
  seven 6 6 6 6 6 7 6 9; Plain.group_def 6; Plain.group_def 7; Table.turns 6 6; Table.turns 6 7; Table.turns 7 6; Table.turns 7 7; Plain.told_all_def (ask 0 0 0) { k1 = 6; k2 = 6; k3 = 6; k4 = 6; k5 = 6; k6 = 7 }; Plain.told_def Table.default 0 0 { k1 = 6; k2 = 6; k3 = 6; k4 = 6; k5 = 6; k6 = 7 }
let (ex_12_c @ total) () : {u : unit | answer (ask 0 0 0) { y = [6; 6; 6; 6; 6; 7; 7]; crop = [9; 9; 9; 9; 9; 9; 9] } === Some { classes = [6; 6; 6; 6; 6; 7; 7]; status = [1; 1; 1; 1; 1; 1; 0] }} =
  seven 6 6 6 6 6 7 7 9; Plain.group_def 6; Plain.group_def 7; Table.turns 6 6; Table.turns 6 7; Table.turns 7 6; Table.turns 7 7; Plain.told_all_def (ask 0 0 0) { k1 = 6; k2 = 6; k3 = 6; k4 = 6; k5 = 6; k6 = 7 }; Plain.told_def Table.default 0 0 { k1 = 6; k2 = 6; k3 = 6; k4 = 6; k5 = 6; k6 = 7 }

(* 13. Year 7 compares year 6 as corrected. *)
let (ex_13 @ total) () : {u : unit | answer (ask 0 0 0) { y = [6; 6; 6; 6; 6; 7; 6; 7]; crop = [9; 9; 9; 9; 9; 9; 9; 9] } === Some { classes = [6; 6; 6; 6; 6; 6; 6; 7]; status = [1; 1; 1; 1; 1; 1; 1; 0] }} =
  eight 6 6 6 6 6 7 6 7 9; Plain.group_def 6; Plain.group_def 7; Table.turns 6 6; Table.turns 6 7; Table.turns 7 6; Table.turns 7 7; Plain.told_all_def (ask 0 0 0) { k1 = 6; k2 = 6; k3 = 6; k4 = 6; k5 = 6; k6 = 7 }; Plain.told_def Table.default 0 0 { k1 = 6; k2 = 6; k3 = 6; k4 = 6; k5 = 6; k6 = 7 }

(* 14. *)
let (ex_14 @ total) () : {u : unit | answer (ask 0 0 0) { y = [4; 4; 4; 4; 3; 6; 2]; crop = [9; 9; 9; 9; 9; 9; 9] } === Some { classes = [4; 4; 4; 4; 3; 3; 2]; status = [1; 1; 1; 1; 1; 1; 0] }} =
  seven 4 4 4 4 3 6 2 9; Plain.group_def 2; Plain.group_def 3; Plain.group_def 4; Plain.group_def 6; Table.turns 2 2; Table.turns 2 6; Table.turns 6 2; Table.turns 6 6; Plain.told_all_def (ask 0 0 0) { k1 = 2; k2 = 2; k3 = 2; k4 = 2; k5 = 2; k6 = 6 }; Plain.told_def Table.default 0 0 { k1 = 2; k2 = 2; k3 = 2; k4 = 2; k5 = 2; k6 = 6 }

(* 15. A pair in years 6 and 7 stays. *)
let (ex_15 @ total) () : {u : unit | answer (ask 0 0 0) { y = [6; 6; 6; 6; 6; 7; 12; 6]; crop = [9; 9; 9; 9; 9; 9; 9; 9] } === Some { classes = [6; 6; 6; 6; 6; 7; 12; 6]; status = [1; 1; 1; 1; 1; 1; 1; 0] }} =
  eight 6 6 6 6 6 7 12 6 9; Plain.group_def 6; Plain.group_def 7; Plain.group_def 12; Table.turns 6 6; Table.turns 6 7; Table.turns 6 12; Table.turns 7 6; Table.turns 7 7; Table.turns 7 12; Table.turns 12 6; Table.turns 12 7; Table.turns 12 12; Plain.told_all_def (ask 0 0 0) { k1 = 6; k2 = 6; k3 = 6; k4 = 6; k5 = 6; k6 = 7 }; Plain.told_def Table.default 0 0 { k1 = 6; k2 = 6; k3 = 6; k4 = 6; k5 = 6; k6 = 7 }

(* 16. *)
let (ex_16 @ total) () : {u : unit | answer (ask 0 0 0) { y = [8; 8; 8; 8; 8; 0; 8]; crop = [9; 9; 9; 9; 9; 9; 9] } === Some { classes = [8; 8; 8; 8; 8; 0; 8]; status = [1; 1; 1; 1; 1; 1; 0] }} =
  seven 8 8 8 8 8 0 8 9; Plain.group_def 0; Plain.group_def 8; Table.turns 0 0; Table.turns 0 8; Table.turns 8 0; Table.turns 8 8; Plain.told_all_def (ask 0 0 0) { k1 = 8; k2 = 8; k3 = 8; k4 = 8; k5 = 8; k6 = 0 }; Plain.told_def Table.default 0 0 { k1 = 8; k2 = 8; k3 = 8; k4 = 8; k5 = 8; k6 = 0 }

(* Section 8, point 4: step 2 takes the raw class of the year before, and step 3, which makes year 6, the corrected one. *)
let (section_8 @ total) () : {u : unit | answer (ask 0 0 0) { y = [3; 3; 6; 3; 6; 6; 3]; crop = [9; 9; 9; 9; 9; 9; 9] } === Some { classes = [3; 3; 3; 3; 3; 3; 3]; status = [1; 1; 1; 1; 1; 1; 0] }} =
  seven 3 3 6 3 6 6 3 9; Plain.group_def 3; Plain.group_def 6; Table.turns 2 2; Table.turns 2 6; Table.turns 6 2; Table.turns 6 6; Plain.told_all_def (ask 0 0 0) { k1 = 2; k2 = 2; k3 = 6; k4 = 2; k5 = 6; k6 = 6 }; Plain.told_def Table.default 0 0 { k1 = 2; k2 = 2; k3 = 6; k4 = 2; k5 = 6; k6 = 6 }

(* The raw class of the year before is water where the corrected one is not: year 4 becomes water again, and year 3 has another class of water. *)
let (raw_before @ total) () : {u : unit | answer (ask 0 0 0) { y = [3; 6; 4; 6; 3; 3]; crop = [9; 9; 9; 9; 9; 9] } === Some { classes = [3; 3; 4; 4; 3; 3]; status = [1; 1; 1; 1; 1; 0] }} =
  six 0 0 0 3 6 4 6 3 3 9; Plain.group_def 3; Plain.group_def 4; Plain.group_def 6; Table.turns 2 2; Table.turns 2 6; Table.turns 6 2; Table.turns 6 6; Plain.told_all_def (ask 0 0 0) { k1 = 2; k2 = 6; k3 = 2; k4 = 6; k5 = 2; k6 = 2 }; Plain.told_def Table.default 0 0 { k1 = 2; k2 = 6; k3 = 2; k4 = 6; k5 = 2; k6 = 2 }

(* The first line of the table in section 6: trees until year 3 and barren from year 4 on, by the law for one change. *)
let (cleared @ total) (o : {o : result | answer (ask 0 0 0) { y = [6; 6; 6; 7; 7; 7; 7]; crop = [9; 9; 9; 9; 9; 9; 9] } === Some o}) (t : {t : int | 1 <= t && t <= 7}) :
    {u : unit | Plain.nth o.classes (t - 1) = (if t <= 3 then 6 else 7)} =
  let y = [6; 6; 6; 7; 7; 7; 7] in let h = { y; crop = [9; 9; 9; 9; 9; 9; 9] } in
  six_given 6 6 7 7 7 7; front 6 [6; 6; 7; 7; 7; 7]; Plain.group_def 6; Plain.group_def 7;
  Told.one_change (ask 0 0 0) h o 3 6 7 (fun t -> Told.kind_in_def y t) t
