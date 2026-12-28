(* What the program returns for part B, in the words of [plain_three.ml]. Every law takes the answer that
   [Three.correct] returned. *)
open Years_spec
open Three_spec
open Lists

(* A year of [y] with the kind [k]. *)
let rec (which @ total) (y : {l : int list | size l <= 40}) (k : {k : int | Three_laws.has_kind y k}) : {u : int | 1 <= u && u <= size y && kind (year y u) = k} =
  Three_laws.has_kind_def y k; size_def y; year_def y 1;
  match y with [] -> 1 | c :: later -> size_range later; if kind c = k then 1 else begin let u = which later k in year_def y (u + 1); u + 1 end

let (says @ total) (g : args) (h : history) (o : {o : int list | answer_3 g h === Some o}) :
    {u : unit | o === Plain_three.version_3_says g h.y h.crop (size h.y) && Plain.has_length o (size h.y) && Plain.has_length h.y (size h.y) && Plain.has_length h.crop (size h.y)
      && 3 <= size h.y && size h.y <= 40} =
  answer_3_def g h; history_3_good_def h; Three_laws.whole g h; Agree.length_is o; Agree.length_is h.y; Agree.length_is h.crop

(* The kind of each year of the result is the kind that this year had, or it is barren, and then [wet] is 0. *)
let (kinds @ total) (g : args) (h : history) (o : {o : int list | answer_3 g h === Some o}) (t : {t : int | 1 <= t && t <= size h.y}) :
    {u : int | let c = Plain.nth o (t - 1) in Plain_three.good_class_3 c
      && ((1 <= u && u <= size h.y && Plain.group (Plain.nth h.y (u - 1)) = Plain.group c) || (u = 0 && c = 7 && g.wet = 0))} =
  answer_3_def g h; history_3_good_def h; Three_laws.whole g h; Three_laws.fits_at h.y (g.wet = 0) o t; Three_laws.kind_group o t;
  let c = year o t in is_class_def c; Plain_three.good_class_3_def c;
  if Three_laws.has_kind h.y (kind c) then begin let u = which h.y (kind c) in Three_laws.kind_group h.y u; u end else 0

(* {1 What is refused, and what is not} *)

let rec (bad_class @ total) (l : {l : int list | not (classes_3_good l) && size l <= 40}) :
    {u : int | 1 <= u && u <= size l && Plain.longer l (u - 1) && not (Plain_three.good_class_3 (Plain.nth l (u - 1)))} =
  classes_3_good_def l; size_def l;
  match l with
  | [] -> 1
  | c :: later ->
    is_class_def c; Plain_three.good_class_3_def c; Plain.longer_def l 0; Plain.nth_def l 0; size_range later;
    if Plain_three.good_class_3 c then begin let u = bad_class later in Plain.longer_def l u; Plain.nth_def l u; u + 1 end else 1

let (why @ total) (g : args) (h : {h : history | answer_3 g h === None}) : {w : Plain_three.reason | Plain_three.is_wrong g h w} =
  answer_3_def g h; args_good_def g; history_3_good_def h; Corrected.yes_or_no_def g.third; Corrected.yes_or_no_def g.town;
  Told.longer_is h.y 2; Told.longer_is h.y 40; size_range h.y;
  Plain_three.is_wrong_def g h Plain_three.Argument; Plain_three.is_wrong_def g h Plain_three.Few; Plain_three.is_wrong_def g h Plain_three.Many; Plain_three.is_wrong_def g h Plain_three.Lengths;
  if not (args_good g) then Plain_three.Argument
  else if size h.y < 3 then Plain_three.Few
  else if 40 < size h.y then Plain_three.Many
  else begin
    Told.differ_is h.y h.crop;
    if size h.crop <> size h.y then Plain_three.Lengths
    else if not (classes_3_good h.y) then begin let t = bad_class h.y in Plain_three.is_wrong_def g h (Plain_three.Class_of t); Plain_three.Class_of t end
    else begin let t = Told.bad_crop h.crop in Plain_three.is_wrong_def g h (Plain_three.Crop_of t); Plain_three.Crop_of t end
  end

let (no_reason @ total) (g : args) (h : history) (o : {o : int list | answer_3 g h === Some o}) (w : Plain_three.reason) : {u : unit | not (Plain_three.is_wrong g h w)} =
  answer_3_def g h; args_good_def g; history_3_good_def h; Corrected.yes_or_no_def g.third; Corrected.yes_or_no_def g.town;
  Told.longer_is h.y 2; Told.longer_is h.y 40; Told.differ_is h.y h.crop; Plain_three.is_wrong_def g h w;
  match w with
  | Class_of t -> if 1 <= t then begin Agree.nth_is h.y t; Three_laws.good_3 h.y t; is_class_def (year h.y t); Plain_three.good_class_3_def (year h.y t) end else ()
  | Crop_of t -> if 1 <= t then begin Agree.nth_is h.crop t; good_crops h.crop t; is_crop_def (year h.crop t); Plain.good_crop_def (year h.crop t) end else ()
  | _ -> ()
