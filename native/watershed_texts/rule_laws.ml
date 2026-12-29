(* The answer of question_spec.ml is right for every line, and no other list of values is. *)
open Bigint
open Word_spec
open Plain
open Pattern_plain
open Rule_plain
open Place_laws
open Entry_laws

let (first_word @ total) (l : word list) : {u : unit | match l with Word (Some k) :: _ -> is_number l 0Z && number_at l 0Z = k | _ -> not (is_number l 0Z)} = word_is l 0Z; word_at_def l 0Z
let (reply_is_right @ total) (l : word list) : {u : unit | right l (Question_spec.reply l)} =
  let q = in_full l in let a = Question_spec.reply l in Pattern_laws.published_is l; Question_spec.reply_def l; Question_spec.ask_def q; right_def l a; first_word q; answer_is a;
  match q with
  | Word (Some k) :: _ ->
    right_in_def k q a;
    if k = 3Z then Group_laws.group_told q else if k = 4Z then Circle_laws.circle_told q else if k = 5Z then Side_laws.side_told q else if k = 6Z then Largest_laws.largest_told q else if k = 7Z then Mix_laws.mix_told q
    else if k = 8Z then Parts_laws.parts_told q else if k = 9Z then Drought_laws.drought_told q else if k = 10Z then Water_laws.water_told q else if k = 11Z then Latest_laws.latest_told q else if k = 12Z then Pattern_laws.pattern_told q
    else if k = 15Z then Rows_laws.rows_told q else if k = 16Z then Names_laws.names_told q else if k = 17Z then Entry_laws.entry_told q else ()
  | _ -> ()

let (one_answer @ total) (l : word list) (a : {a : t option list | right l a}) (b : {b : t option list | right l b}) : {u : unit | a === b} =
  right_def l a; right_def l b; let q = in_full l in
  if not (is_number q 0Z) then alone_one 2Z a b else begin
    let k = number_at q 0Z in right_in_def k q a; right_in_def k q b;
    if k = 3Z then settled_one (Group_plain.group_question q) (Group_plain.group_argument q) (Group_plain.group_size q) (Group_plain.group_range q) a b (Group_plain.group_says q a) (Group_plain.group_says q b) (fun _ -> Group_laws.group_one q a b)
    else if k = 4Z then settled_one (Circle_plain.circle_question q) false false (Circle_plain.circle_range q) a b (Circle_plain.circle_says q a) (Circle_plain.circle_says q b) (fun _ -> Circle_laws.circle_one q () a b)
    else if k = 5Z then settled_one (Side_plain.side_question q) (Side_plain.side_argument q) false (Side_plain.side_range q) a b (Side_plain.side_says q a) (Side_plain.side_says q b) (fun _ -> Side_laws.side_one q a b)
    else if k = 6Z then settled_one (Largest_plain.largest_question q) (Largest_plain.largest_argument q) (Largest_plain.largest_size q) (Largest_plain.largest_range q) a b (Largest_plain.largest_says q a) (Largest_plain.largest_says q b) (fun _ -> Largest_laws.largest_one q a b)
    else if k = 7Z then settled_one (Mix_plain.mix_question q) (Mix_plain.mix_argument q) (Mix_plain.mix_size q) (Mix_plain.mix_range q) a b (Mix_plain.mix_says q a) (Mix_plain.mix_says q b) (fun _ -> Mix_laws.mix_one q a b)
    else if k = 8Z then settled_one (Parts_plain.parts_question q) (Parts_plain.parts_argument q) (Parts_plain.parts_size q) (Parts_plain.parts_range q) a b (Parts_plain.parts_says q a) (Parts_plain.parts_says q b) (fun _ -> Parts_laws.parts_one q a b)
    else if k = 9Z then settled_one (Drought_plain.drought_question q) (Drought_plain.drought_argument q) (Drought_plain.drought_size q) (Drought_plain.drought_range q 8Z (amount q)) a b (Drought_plain.drought_says q a) (Drought_plain.drought_says q b) (fun _ -> Drought_laws.drought_one q a b)
    else if k = 10Z then settled_one (Water_plain.water_question q) (Water_plain.water_argument q) false (Water_plain.water_range q) a b (Water_plain.water_says q a) (Water_plain.water_says q b) (fun _ -> Water_laws.water_one q a b)
    else if k = 11Z then settled_one (Latest_plain.latest_question q) (Latest_plain.latest_argument q) (Latest_plain.latest_size q) (Latest_plain.latest_range q) a b (Latest_plain.latest_says q a) (Latest_plain.latest_says q b) (fun _ -> Latest_laws.latest_one q a b)
    else if k = 12Z then settled_one (pattern_question q) (pattern_argument q) (pattern_size q) (pattern_range q) a b (pattern_says q a) (pattern_says q b) (fun _ -> Pattern_laws.pattern_one q a b)
    else if k = 15Z then settled_one (Rows_plain.rows_question q) (Rows_plain.rows_argument q) (Rows_plain.rows_size q) (Rows_plain.rows_range q) a b (Rows_plain.rows_says q a) (Rows_plain.rows_says q b) (fun _ -> Rows_laws.rows_one q a b)
    else if k = 16Z then settled_one (Names_plain.names_question q) (Names_plain.names_argument q) (Names_plain.names_size q) (Names_plain.names_range q) a b (Names_plain.names_says q a) (Names_plain.names_says q b) (fun _ -> Names_laws.names_one q a b)
    else if k = 17Z then Entry_laws.entry_one (number_at q 1Z) q a b
    else alone_one 2Z a b end

(* A right answer has a value at least. *)
let (never_empty @ total) (l : word list) (a : {a : t option list | right l a}) : {u : unit | match a with [] -> false | _ :: _ -> true} =
  let none (i : t) : {u : unit | not (gives [] i 0Z)} = gives_def [] i 0Z; out_def [] i in none 0Z;
  let q = in_full l in right_def l a; right_in_def (number_at q 0Z) q a; alone_def [] 2Z; size_def [];
  let empty (question : bool) (argument : bool) (length : bool) (range : bool) (says : bool) : {u : unit | not (settled question argument length range says [])} =
    settled_def question argument length range says []; alone_def [] 11Z; alone_def [] 12Z; alone_def [] 13Z in
  (if number_at q 0Z = 17Z && is_number q 0Z then Entry_laws.entry_not_empty (number_at q 1Z) q a else ());
  match a with _ :: _ -> () | [] ->
    empty (Group_plain.group_question q) (Group_plain.group_argument q) (Group_plain.group_size q) (Group_plain.group_range q) (Group_plain.group_says q a);
    empty (Circle_plain.circle_question q) false false (Circle_plain.circle_range q) (Circle_plain.circle_says q a);
    empty (Side_plain.side_question q) (Side_plain.side_argument q) false (Side_plain.side_range q) (Side_plain.side_says q a);
    empty (Largest_plain.largest_question q) (Largest_plain.largest_argument q) (Largest_plain.largest_size q) (Largest_plain.largest_range q) (Largest_plain.largest_says q a);
    empty (Mix_plain.mix_question q) (Mix_plain.mix_argument q) (Mix_plain.mix_size q) (Mix_plain.mix_range q) (Mix_plain.mix_says q a);
    empty (Parts_plain.parts_question q) (Parts_plain.parts_argument q) (Parts_plain.parts_size q) (Parts_plain.parts_range q) (Parts_plain.parts_says q a);
    empty (Drought_plain.drought_question q) (Drought_plain.drought_argument q) (Drought_plain.drought_size q) (Drought_plain.drought_range q 8Z (amount q)) (Drought_plain.drought_says q a);
    empty (Water_plain.water_question q) (Water_plain.water_argument q) false (Water_plain.water_range q) (Water_plain.water_says q a);
    empty (Latest_plain.latest_question q) (Latest_plain.latest_argument q) (Latest_plain.latest_size q) (Latest_plain.latest_range q) (Latest_plain.latest_says q a);
    empty (pattern_question q) (pattern_argument q) (pattern_size q) (pattern_range q) (pattern_says q a);
    empty (Rows_plain.rows_question q) (Rows_plain.rows_argument q) (Rows_plain.rows_size q) (Rows_plain.rows_range q) (Rows_plain.rows_says q a);
    empty (Names_plain.names_question q) (Names_plain.names_argument q) (Names_plain.names_size q) (Names_plain.names_range q) (Names_plain.names_says q a)
