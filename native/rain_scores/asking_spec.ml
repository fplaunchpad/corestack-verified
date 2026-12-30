(* The two questions, and how a line says one. Definition, and shared by both statements: [words_for] is the format, and format_laws.ml says that [asked_in] finds the
   question of a line exactly when the line is the one that [words_for] gives. The parts are those of native/image_scores, whose questions begin with 1 to 3. *)
open Bigint
open Word_spec
open Asked_spec

(* [Score] is section 2 of rule_7.md with the method [gamma]. The two arguments [spread] and [flat] are asked for there, and have no effect with this method.
   [Area] is section 5 of rule_10.md, which has neither of them: the type has room for both, and they are false. *)
type ask = Score of rain_asked | Area of cells_asked

let[@def] area_words (q : cells_asked) : word list =
  Word (Some q.each.least_years) :: flag_word q.all_needed :: Word (Some q.fine) :: Word (Some q.each.rain_scale.a) :: Word (Some q.each.rain_scale.b) :: fields_words q.each
let[@def] words_for (n : ask) : word list = match n with Score r -> Word (Some 4Z) :: rain_words r | Area q -> Word (Some 5Z) :: area_words q

(* What a line has room for: one number of each cell on each day, and no [spread] or [flat] for an area. *)
let[@def] is_fit (n : ask) : bool =
  match n with Score r -> days_even (many r.cells) r.days | Area q -> days_even (many q.each.cells) q.each.days && not q.each.one_less && not q.each.level_zero

let[@def] area_in (l : word list) : cells_asked option =
  match l with
  | Word (Some least_years) :: h :: Word (Some fine) :: Word (Some a) :: Word (Some b) :: r ->
    (match flag_in h with Some all_needed -> (match fields_in (fieldless least_years false false a b) r with Some each -> Some { each; all_needed; fine } | None -> None) | None -> None)
  | _ -> None
(* The question of a line, or none. *)
let[@def] asked_in (l : word list) : ask option =
  match l with
  | Word (Some k) :: r -> if k = 4Z then (match rain_in r with Some n -> Some (Score n) | None -> None) else if k = 5Z then (match area_in r with Some n -> Some (Area n) | None -> None) else None
  | _ -> None
