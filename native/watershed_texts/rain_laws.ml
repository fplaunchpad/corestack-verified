(* Section 17, entry 297: the answer of rain_spec.ml is right by rain_plain.ml. *)
open Bigint
open Word_spec
open Cell_spec
open Rows_spec
open Grid_spec
open Rain_spec
open Plain
open Rows_plain
open Grid_plain
open Rain_plain
open Place_laws
open Rows_laws
open Grid_laws

type rain_line = { l : word list; w : t; y : t }
let[@def] is_rain (q : rain_line) : bool @ ghost = ghost_ (let l = q.l in q.w = number_at l 2Z && q.y = number_at l 3Z && 1Z <= q.y && 0Z <= q.w && 0Z <= number_at l 4Z && number_at l 4Z <= 1Z)
let[@def transparent] line_limits (l : word list) : limits = { first = number_at l 5Z; second = number_at l 6Z; third = number_at l 7Z; fourth = number_at l 8Z }

let (rain_is @ total) (q : {q : rain_line | is_rain q}) (p : t) (e : {e : pair list | stands q.l (rain_years q.l p) 1Z e}) :
    {u : unit | let l = q.l in let mean = mean_of (number_at l 4Z) e in let why = rain_reason l p in mean.lack = why && used_pairs e = rain_count l p
      && (why <> 0Z || (mean.top = rain_sum l p && mean.under = rain_count l p && 0Z < rain_count l p)) && rain_class (line_limits l) mean === over why (rain_class_at l p)} =
  is_rain_def q; let l = q.l in let gaps = number_at l 4Z in let r = rain_years l p in rain_years_def l p; mean_is l r gaps e; sums_are l r 1Z e; why_is l r gaps e; Ground_laws.weights_count l r 1Z;
  no_answer_if_def (weights l r 1Z <= 0Z); or_else_def (row_why l r gaps) (no_answer_if (weights l r 1Z <= 0Z)); rain_reason_def l p; rain_sum_def l p; rain_count_def l p; rain_class_at_def l p;
  let mean = mean_of gaps e in let k = line_limits l in rain_class_def k mean; is_reached_def k.first mean; is_reached_def k.second mean; is_reached_def k.third mean; is_reached_def k.fourth mean; misses_def l p 5Z; misses_def l p 6Z; misses_def l p 7Z; misses_def l p 8Z;
  one_if_def true; one_if_def false; flag_def true; flag_def false; let v = is_reached k.first mean + is_reached k.second mean + is_reached k.third mean + is_reached k.fourth mean in over_def mean.lack v; over_def mean.lack (rain_class_at l p)

(* The first watershed of the cells [c], and the cells of the others. *)
let (one_watershed @ total) (q : {q : rain_line | is_rain q}) (p : t) (n : {n : t | 1Z <= n})
    (c : {c : cell list | reads q.l p c && count c = q.y * n && column_fits (-100_000_000_000_000Z) 100_000_000_000_000Z 0Z 1Z q.y q.y n c}) :
    {u : unit | let later = cells_behind q.y c in stands q.l (rain_years q.l p) 1Z (rain_of q.y c) && reads q.l (p + 2Z * q.y) later && count later = q.y * (n - 1Z)
      && column_fits (-100_000_000_000_000Z) 100_000_000_000_000Z 0Z 1Z q.y q.y (n - 1Z) later} =
  is_rain_def q; let l = q.l in let y = q.y in column_fits_def (-100_000_000_000_000Z) 100_000_000_000_000Z 0Z 1Z y y n c; one_less y n; not_less y (n - 1Z); rain_of_def y c; let e = pick 0Z 1Z y c in
  pick_is l p 0Z 1Z y c (-100_000_000_000_000Z) 100_000_000_000_000Z; let r = rain_years l p in rain_years_def l p; x_at_def r 1Z; single_is l r 1Z e; behind_reads l p y c

let rec (means_written @ total) (q : {q : rain_line | is_rain q}) (p : t) (n : {n : t | 0Z <= n})
    (c : {c : cell list | reads q.l p c && count c = q.y * n && column_fits (-100_000_000_000_000Z) 100_000_000_000_000Z 0Z 1Z q.y q.y n c}) : {u : unit | is_written (put_means (number_at q.l 4Z) q.y n c) (mean_items q.l p n)} =
  is_rain_def q; let l = q.l in let gaps = number_at l 4Z in put_means_def gaps q.y n c; mean_items_def l p n; is_written_def [] []; watershed_size_def l 0Z 1Z;
  if n = 0Z then () else begin
    one_watershed q p n c; let e = rain_of q.y c in rain_is q p e; let later = cells_behind q.y c in let p' = p + 2Z * q.y in means_written q p' (n - 1Z) later;
    let more = put_means gaps q.y (n - 1Z) later in let items = mean_items l p' (n - 1Z) in let k = rain_count l p in number_put k more items; let mean = mean_of gaps e in rounded_put 1Z mean (rain_reason l p) (rain_sum l p) k (Some k :: more) (Number k :: items) end
[@@decreases n]
let rec (classes_written @ total) (q : {q : rain_line | is_rain q}) (p : t) (n : {n : t | 0Z <= n})
    (c : {c : cell list | reads q.l p c && count c = q.y * n && column_fits (-100_000_000_000_000Z) 100_000_000_000_000Z 0Z 1Z q.y q.y n c}) (r : t option list) (items : {i : item list | is_written r i}) :
    {u : unit | is_written (put_classes (number_at q.l 4Z) (line_limits q.l) q.y n c r) (class_items q.l p n items)} =
  is_rain_def q; let l = q.l in let gaps = number_at l 4Z in let limits = line_limits l in put_classes_def gaps limits q.y n c r; class_items_def l p n items; watershed_size_def l 0Z 1Z;
  if n = 0Z then () else begin
    one_watershed q p n c; let e = rain_of q.y c in rain_is q p e; let later = cells_behind q.y c in let p' = p + 2Z * q.y in classes_written q p' (n - 1Z) later r items;
    whole_put (rain_reason l p) (rain_class_at l p) (rain_class limits (mean_of gaps e)) (put_classes gaps limits q.y (n - 1Z) later r) (class_items l p' (n - 1Z) items) end
[@@decreases n]

let (limit_is @ total) (l : word list) (i : {i : t | 0Z <= i}) (w : {w : word | w === word_at l i}) : {u : unit | is_limit w === not (bad_limit l i) && (not (is_limit w) || number w = number_at l i)} =
  is_limit_def w; bad_limit_def l i; argument_is l i 0Z 100_000_000_000_000Z
let (rain_told @ total) (l : word list) : {u : unit | let a = rain_reply l in settled (grid_question l 9Z 0Z 1Z) (rain_argument l) (yearly_size l) (rain_range l) (rain_says l a) a} =
  let a = rain_reply l in settled_def (grid_question l 9Z 0Z 1Z) (rain_argument l) (yearly_size l) (rain_range l) (rain_says l a) a;
  rain_reply_def l; grid_question_def l 9Z 0Z 1Z; rain_argument_def l; yearly_size_def l; rain_range_def l; rain_says_def l a; answer_is a; watershed_size_def l 0Z 1Z;
  amount_up l; rest_at_def l 0Z; step l 0Z; step l 1Z; step l 2Z; step l 3Z; step l 4Z; step l 5Z; step l 6Z; step l 7Z; step l 8Z;
  match l with
  | _ :: _ :: _ :: _ :: _ :: first :: second :: third :: fourth :: rest ->
    word_is l 2Z; word_is l 3Z; amount_rest l 9Z; amount_up rest; let w = number_at l 2Z in let y = number_at l 3Z in is_grid_def 0Z 1Z w y rest; has_years_def w y; outside_def 1Z w 100_000Z; outside_def 1Z y 100Z;
    argument_is l 4Z 0Z 1Z; limit_is l 5Z first; limit_is l 6Z second; limit_is l 7Z third; limit_is l 8Z fourth;
    if grid_question l 9Z 0Z 1Z && not (rain_argument l) && not (yearly_size l) then begin
      not_less w y; let cells = cells_of rest in reads_all l 9Z (w * y); is_amount_def 0Z 1Z y y w cells; bad_amounts_def l 9Z 2Z y (2Z * y);
      column_is l 9Z 0Z 1Z y y w cells (-100_000_000_000_000Z) 100_000_000_000_000Z;
      if rain_range l then () else begin
        let q = { l; w; y } in is_rain_def q; means_written q 9Z w cells; let gaps = number_at l 4Z in let r = put_means gaps y w cells in let steps = mean_items l 9Z w in classes_written q 9Z w cells r steps;
        size_def a; size_up (tail a 1Z); written_shows a 1Z (class_items l 9Z w steps) end end
    else ()
  | _ -> ()
let (rain_one @ total) (l : word list) (a : {a : t option list | gives a 0Z 0Z && rain_says l a}) (b : {b : t option list | gives b 0Z 0Z && rain_says l b}) : {u : unit | a === b} =
  rain_says_def l a; rain_says_def l b; same_before_def a b 0Z; one_more a b 0Z 0Z; one_shown a b 1Z (class_items l 9Z (number_at l 2Z) (mean_items l 9Z (number_at l 2Z)))
