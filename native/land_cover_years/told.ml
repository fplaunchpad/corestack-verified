(* What the program returns for a history, in the words of [plain.ml], and what it does to every history.
   Every law here takes the answer that [Years.correct] returned. *)
open Years_spec
open Corrected
open Lists

(* {1 The answer year by year} *)

let rec (classes_at @ total) (r : rule) (h : history) (n : {n : int | n <= 40}) (from : {t : int | 1 <= t && t <= n + 1}) (t : {t : int | from <= t && t <= n}) :
    {u : unit | year (classes_from r h n from) (t - from + 1) = class_at r h t} =
  classes_from_def r h n from; year_def (classes_from r h n from) (t - from + 1);
  if t = from then () else classes_at r h n (from + 1) t
[@@decreases let n : int = n in let from : int = from in if from <= n then n - from + 1 else 0]

let rec (status_is @ total) (n : {n : int | n <= 40}) (from : {t : int | 1 <= t && t <= n + 1}) (t : {t : int | from <= t && t <= n}) :
    {u : unit | year (status_from n from) (t - from + 1) = status_at n t} =
  status_from_def n from; year_def (status_from n from) (t - from + 1);
  if t = from then () else status_is n (from + 1) t
[@@decreases let n : int = n in let from : int = from in if from <= n then n - from + 1 else 0]

let rec (lengths @ total) (r : rule) (h : history) (n : {n : int | n <= 40}) (from : {t : int | 1 <= t && t <= n + 1}) :
    {u : unit | Plain.has_length (classes_from r h n from) (n - from + 1) && Plain.has_length (status_from n from) (n - from + 1)
      && size (classes_from r h n from) = n - from + 1} =
  classes_from_def r h n from; status_from_def n from; Plain.has_length_def (classes_from r h n from) (n - from + 1); Plain.has_length_def (status_from n from) (n - from + 1);
  size_def (classes_from r h n from);
  if from <= n then lengths r h n (from + 1) else ()
[@@decreases let n : int = n in let from : int = from in if from <= n then n - from + 1 else 0]

(* What stands in the lists of the answer for year [t]. *)
let (at_year @ total) (r : rule) (h : history) (o : {o : result | answer r h === Some o}) (t : {t : int | 1 <= t && t <= size h.y}) :
    {u : unit | rule_good r && history_good h && year o.classes t = class_at r h t && year o.status t = status_at (size h.y) t && size o.classes = size h.y} =
  answer_def r h; result_of_def r h; history_good_def h;
  classes_at r h (size h.y) 1 t; status_is (size h.y) 1 t; lengths r h (size h.y) 1

(* {1 Kinds} *)

(* The kind of the class is the corrected kind, and both are good. *)
let (kind_made @ total) (r : rule) (h : {h : history | history_good h}) (t : {t : int | 1 <= t && t <= size h.y}) :
    {u : unit | kind (class_at r h t) = corrected r h.y t && is_class (class_at r h t) && kind (year h.y t) = raw_kind h.y t && is_class (year h.y t)} =
  history_good_def h;
  let u = Laws.origin r h.y t in
  raw_kind_def h.y u; raw_kind_def h.y t; good_years h.y u; good_years h.y t; good_crops h.crop t; class_at_def r h t;
  let own = year h.y u in let k = kind own in let c = class_at r h t in let e = year h.crop t in let v = year h.y t in
  kind_def own; is_class_def own; is_water_def own; is_crop_def own; kind_def c; is_class_def c; is_water_def c; is_crop_def c; is_crop_def e; is_class_def e;
  is_crop_def v; is_water_def v; is_class_def v; is_crop_def k; is_water_def k;
  let (before @ total) (b : int) : {u : unit | not (is_water b) || (2 <= b && b <= 4)} = is_water_def b in
  before 0; before (year h.y (t - 1)); before (class_at r h (t - 1))

(* {1 The second wording} *)

let (says @ total) (r : rule) (h : history) (o : {o : result | answer r h === Some o}) (t : int) :
    {u : unit | Plain.says r h o (size h.y) t} =
  let n = size h.y in
  answer_def r h; result_of_def r h; history_good_def h; rule_good_def r;
  yes_or_no_def r.later; yes_or_no_def r.same; yes_or_no_def r.again;
  Agree.length_is h.y; Agree.length_is h.crop; lengths r h n 1; Plain.says_def r h o n t;
  if t < 1 || n < t then ()
  else begin
    let kinds (t : {t : int | 1 <= t && t <= n}) :
        {u : unit | Plain.nth o.classes (t - 1) = class_at r h t && Plain.group (class_at r h t) = corrected r h.y t
          && Plain.nth h.y (t - 1) = year h.y t && Plain.group (year h.y t) = raw_kind h.y t && Plain.nth h.crop (t - 1) = year h.crop t
          && kind (class_at r h t) = corrected r h.y t && kind (year h.y t) = raw_kind h.y t} =
      at_year r h o t; Agree.nth_is o.classes t; Agree.nth_is h.y t; Agree.nth_is h.crop t; kind_made r h t; Agree.group_is (class_at r h t); Agree.group_is (year h.y t) in
    kinds t; at_year r h o t; Agree.nth_is o.status t; Plain.status_says_def o.status n t; status_at_def n t;
    kinds 1; kinds 2; kinds 3; kinds 4; kinds 5; kinds 6;
    raw_kind_def h.y 1; raw_kind_def h.y 2; raw_kind_def h.y 3; raw_kind_def h.y 4; raw_kind_def h.y 5; raw_kind_def h.y 6;
    Plain.kind_says_def r h.y o.classes n t; Plain.class_says_def h.y h.crop o.classes n t;
    corrected_def r h.y t; later_kind_def r.table (raw_kind h.y) (first_six r h.y) n t; six_of_def h.y; first_six_def r h.y; Agree.step_2 r (six_of h.y);
    Plain.letter_def (first_six r h.y) t;
    (if t < n then kinds (t + 1) else ());
    (if 1 < t then begin kinds (t - 1); corrected_def r h.y (t - 1); Agree.same_table r.table (corrected r h.y (t - 1)) (raw_kind h.y t) end else ());
    let c = class_at r h t in let v = year h.y t in let e = year h.crop t in
    Laws.zero r h.y t; class_at_def r h t; good_crops h.crop t; good_years h.y t; kind_made r h t;
    kind_def c; is_class_def c; is_water_def c; is_crop_def c; kind_def v; is_class_def v; is_water_def v; is_crop_def v; is_crop_def e;
    is_water_def 0; is_water_def (year h.y (t - 1)); is_water_def (class_at r h (t - 1));
    let _ : {u : unit | Plain.status_says o.status n t} = () in
    let _ : {u : unit | Plain.kind_says r h.y o.classes n t} = () in
    let _ : {u : unit | Plain.class_says h.y h.crop o.classes n t} = () in
    ()
  end

(* {1 What is refused, and what is not} *)

let rec (bad_place @ total) (table : int iarray) (i : {i : int | 0 <= i && i <= 49 && not (table_good table i)}) :
    {k : int | 0 <= k && k <= 48 && not (Plain.good_place table k)} =
  table_good_def table i; on_diagonal_def i; Plain.good_place_def table i;
  if i <= 48 && Plain.good_place table i then bad_place table (i + 1) else i
[@@decreases let i : int = i in 49 - i]

let rec (good_places @ total) (table : int iarray) (i : {i : int | 0 <= i && i <= 49 && table_good table i}) (k : {k : int | i <= k && k <= 48}) :
    {u : unit | Plain.good_place table k} =
  table_good_def table i; on_diagonal_def i; Plain.good_place_def table i; if k = i then () else good_places table (i + 1) k
[@@decreases let i : int = i in 49 - i]

let rec (bad_class @ total) (l : {l : int list | not (classes_good l) && size l <= 40}) :
    {u : int | 1 <= u && u <= size l && Plain.longer l (u - 1) && not (Plain.good_class (Plain.nth l (u - 1)))} =
  classes_good_def l; size_def l;
  match l with
  | [] -> 1
  | c :: later ->
    is_class_def c; Plain.good_class_def c; Plain.longer_def l 0; Plain.nth_def l 0; size_range later;
    if Plain.good_class c then begin let u = bad_class later in Plain.longer_def l u; Plain.nth_def l u; u + 1 end else 1

let rec (bad_crop @ total) (l : {l : int list | not (crops_good l) && size l <= 40}) :
    {u : int | 1 <= u && u <= size l && Plain.longer l (u - 1) && not (Plain.good_crop (Plain.nth l (u - 1)))} =
  crops_good_def l; size_def l;
  match l with
  | [] -> 1
  | c :: later ->
    is_crop_def c; Plain.good_crop_def c; Plain.longer_def l 0; Plain.nth_def l 0; size_range later;
    if Plain.good_crop c then begin let u = bad_crop later in Plain.longer_def l u; Plain.nth_def l u; u + 1 end else 1

(* [longer l n] says that there are more than [n] years. *)
let rec (longer_is @ total) (l : int list) (n : {n : int | 0 <= n && n <= 40}) : {u : unit | Plain.longer l n = (n < size l)} =
  Plain.longer_def l n; size_def l; size_range l;
  match l with [] -> () | _ :: later -> size_range later; Plain.longer_def later (n - 1); if n = 0 then () else longer_is later (n - 1)

let rec (differ_is @ total) (a : {l : int list | size l <= 40}) (b : int list) : {u : unit | Plain.differ a b = (size a <> size b)} =
  Plain.differ_def a b; size_def a; size_def b; size_range a; size_range b;
  match a, b with _ :: a, _ :: b -> size_range a; size_range b; differ_is a b | _ -> ()

(* Without an answer there is a reason. *)
let (why @ total) (r : rule) (h : {h : history | answer r h === None}) : {w : Plain.reason | Plain.is_reason r h w} =
  answer_def r h; rule_good_def r; history_good_def h; yes_or_no_def r.later; yes_or_no_def r.same; yes_or_no_def r.again;
  longer_is h.y 5; longer_is h.y 40; size_range h.y;
  Plain.is_reason_def r h Plain.Table_length; Plain.is_reason_def r h Plain.Argument; Plain.is_reason_def r h Plain.Few; Plain.is_reason_def r h Plain.Many; Plain.is_reason_def r h Plain.Lengths;
  if Iarray.length r.table <> 49 then Plain.Table_length
  else if not (table_good r.table 0) then begin let i = bad_place r.table 0 in Plain.is_reason_def r h (Plain.Table_place i); Plain.Table_place i end
  else if not (rule_good r) then Plain.Argument
  else if size h.y < 6 then Plain.Few
  else if 40 < size h.y then Plain.Many
  else begin
    differ_is h.y h.crop;
    if size h.crop <> size h.y then Plain.Lengths
    else if not (classes_good h.y) then begin let t = bad_class h.y in Plain.is_reason_def r h (Plain.Class_of t); Plain.Class_of t end
    else begin let t = bad_crop h.crop in Plain.is_reason_def r h (Plain.Crop_of t); Plain.Crop_of t end
  end

(* With an answer there is none. *)
let (no_reason @ total) (r : rule) (h : history) (o : {o : result | answer r h === Some o}) (w : Plain.reason) : {u : unit | not (Plain.is_reason r h w)} =
  answer_def r h; rule_good_def r; history_good_def h; yes_or_no_def r.later; yes_or_no_def r.same; yes_or_no_def r.again;
  longer_is h.y 5; longer_is h.y 40; differ_is h.y h.crop; Plain.is_reason_def r h w;
  match w with
  | Table_place i -> if 0 <= i && i <= 48 then good_places r.table 0 i else ()
  | Class_of t -> if 1 <= t then begin Agree.nth_is h.y t; good_years h.y t; is_class_def (year h.y t); Plain.good_class_def (year h.y t) end else ()
  | Crop_of t -> if 1 <= t then begin Agree.nth_is h.crop t; good_crops h.crop t; is_crop_def (year h.crop t); Plain.good_crop_def (year h.crop t) end else ()
  | _ -> ()

(* {1 What happens to a history}  [o] is what the program returned. *)

let[@def] kind_in (l : int list) (t : int) = Plain.group (Plain.nth l (t - 1))

let (kinds_in @ total) (r : rule) (h : history) (o : {o : result | answer r h === Some o}) (t : {t : int | 1 <= t && t <= size h.y}) :
    {u : unit | kind_in o.classes t = corrected r h.y t && kind_in h.y t = raw_kind h.y t && Plain.nth h.y (t - 1) = year h.y t && Plain.nth o.classes (t - 1) = class_at r h t} =
  at_year r h o t; kind_made r h t; Agree.nth_is o.classes t; Agree.nth_is h.y t; Agree.group_is (class_at r h t); Agree.group_is (year h.y t);
  kind_in_def o.classes t; kind_in_def h.y t

(* The kind of each year is one that a year had: this one. *)
let (no_new_kind @ total) (r : rule) (h : history) (o : {o : result | answer r h === Some o}) (t : {t : int | 1 <= t && t <= size h.y}) :
    {u : int | 1 <= u && u <= size h.y && kind_in o.classes t = kind_in h.y u} =
  answer_def r h; history_good_def h; let u = Laws.origin r h.y t in kinds_in r h o t; kinds_in r h o u; u

(* A year without data stays so, and no other year loses its data. *)
let (no_data @ total) (r : rule) (h : history) (o : {o : result | answer r h === Some o}) (t : {t : int | 1 <= t && t <= size h.y}) :
    {u : unit | (Plain.nth o.classes (t - 1) = 0) = (Plain.nth h.y (t - 1) = 0)} =
  answer_def r h; history_good_def h; Laws.zero r h.y t; kinds_in r h o t; kind_in_def o.classes t; kind_in_def h.y t; kind_made r h t; good_years h.y t;
  let c = class_at r h t in let v = year h.y t in Plain.group_def c; Plain.group_def v; is_class_def c; is_class_def v

(* A history that changes its kind once, after year [m], is returned as it was, with every class. *)
let (one_change @ total) (r : rule) (h : history) (o : {o : result | answer r h === Some o}) (m : int) (a : int) (b : int)
    (is : ((t : {t : int | 1 <= t && t <= size h.y}) -> {u : unit | kind_in h.y t = (if t <= m then a else b)}) @ total)
    (t : {t : int | 1 <= t && t <= size h.y}) : {u : unit | Plain.nth o.classes (t - 1) = Plain.nth h.y (t - 1)} =
  answer_def r h; history_good_def h;
  let (raw @ total) (t : {t : int | 1 <= t && t <= size h.y}) : {u : unit | raw_kind h.y t = Laws.split_at m a b t} = is t; kinds_in r h o t; Laws.split_at_def m a b t in
  Laws.one_change r h.y m a b raw t; kinds_in r h o t; says r h o t; Plain.says_def r h o (size h.y) t; Plain.class_says_def h.y h.crop o.classes (size h.y) t;
  kind_in_def o.classes t; kind_in_def h.y t

(* Step 3 leaves nothing for a second time: from year 6 to the last but one, no year stands alone between
   two years of a kind that it may be corrected to. *)
let (nothing_left @ total) (r : rule) (h : history) (o : {o : result | answer r h === Some o}) (t : {t : int | 6 <= t && t < size h.y}) :
    {u : unit | not (kind_in o.classes (t - 1) = kind_in o.classes (t + 1) && Plain.turns r.table (kind_in o.classes t) (kind_in o.classes (t - 1)))} =
  answer_def r h; history_good_def h;
  kinds_in r h o (t - 1); kinds_in r h o t; kinds_in r h o (t + 1); Agree.same_table r.table (corrected r h.y (t - 1)) (corrected r h.y t);
  Laws.step_3_twice r h.y t; Laws.step_3_twice r h.y (t - 1); Laws.step_3_twice r h.y (t + 1);
  later_kind_def r.table ((Laws.done_kind r) h.y) (first_six r h.y) (size h.y) t; Laws.done_kind_def r h.y t; Laws.done_kind_def r h.y (t + 1);
  Rounds.may_means r.table (corrected r h.y (t - 1)) (corrected r h.y t)

(* One more year leaves the final years as they were: kind, class and status. *)
let (one_more_year @ total) (r : rule) (h : history) (o : {o : result | answer r h === Some o}) (v : int) (w : int)
    (g : {g : history | g.y === Laws.with_year h.y v && g.crop === Laws.with_year h.crop w}) (p : {p : result | answer r g === Some p})
    (t : {t : int | 1 <= t && t < size h.y}) :
    {u : unit | Plain.nth p.classes (t - 1) = Plain.nth o.classes (t - 1) && Plain.nth p.status (t - 1) = 1 && Plain.nth o.status (t - 1) = 1} =
  answer_def r h; history_good_def h; answer_def r g; history_good_def g;
  size_range h.y; 
  (if size h.y = 40 then Laws.full h.y v else begin Laws.more h.y v t; Laws.classes_stay r h v w g t end);
  at_year r h o t; at_year r g p t; Agree.nth_is o.classes t; Agree.nth_is p.classes t; Agree.nth_is o.status t; Agree.nth_is p.status t;
  status_at_def (size h.y) t; status_at_def (size g.y) t

(* With [again], one more round changes nothing in a history of six years. *)
let[@def] six_in (l : int list) = { k1 = kind_in l 1; k2 = kind_in l 2; k3 = kind_in l 3; k4 = kind_in l 4; k5 = kind_in l 5; k6 = kind_in l 6 }

let (rounds_end @ total) (r : {r : rule | r.again = 1}) (h : {h : history | size h.y = 6}) (o : {o : result | answer r h === Some o}) :
    {u : unit | Plain.told r.table r.later r.same (six_in o.classes) === six_in o.classes} =
  answer_def r h; rule_good_def r; yes_or_no_def r.later; first_six_def r h.y; six_in_def o.classes;
  let year (t : {t : int | 1 <= t && t <= 6}) : {u : unit | kind_in o.classes t = at (first_six r h.y) t} =
    kinds_in r h o t; corrected_def r h.y t; later_kind_def r.table (raw_kind h.y) (first_six r h.y) 6 t in
  year 1; year 2; year 3; year 4; year 5; year 6;
  Laws.rounds_end r (six_of h.y); Agree.once r (six_in o.classes)
