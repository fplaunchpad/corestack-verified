(* Section 17, entry 307: the answer of ground_spec.ml is right by ground_plain.ml. *)
open Bigint
open Word_spec
open Cell_spec
open Rows_spec
open Grid_spec
open Ground_spec
open Plain
open Rows_plain
open Grid_plain
open Ground_plain
open Place_laws
open Rows_laws
open Grid_laws

(* The weights of a row without weights are the number of its used entries. *)
let rec (weights_count @ total) (l : word list) (r : {r : row | r.y < 0Z}) (j : t) : {u : unit | weights l r j = used_from l r j} =
  weights_def l r j; used_from_def l r j; weight_def l r j; if r.n < j then () else weights_count l r (j + 1Z)
[@@decreases if r.n < j then 0Z else r.n - j + 1Z]

type ground_line = { l : word list; w : t; y : t }
let[@def] is_ground (q : ground_line) : bool @ ghost = ghost_ (
  let l = q.l in q.w = number_at l 2Z && q.y = number_at l 3Z && 1Z <= q.y && 0Z <= q.w && 1Z <= number_at l 4Z && number_at l 4Z <= 2Z && 0Z <= number_at l 5Z && number_at l 5Z <= 1Z && 0Z <= number_at l 7Z && number_at l 7Z <= 1Z
    && 0Z <= number_at l 8Z && number_at l 8Z <= 1Z)
let[@def transparent] of_line (q : ground_line) (e : pair list) : ground = ground_of (number_at q.l 4Z) (number_at q.l 5Z) (number_at q.l 6Z) (number_at q.l 7Z) (number_at q.l 8Z) e
let[@def transparent] all_of_line (q : ground_line) (n : t) (c : cell list) : ground list = grounds (number_at q.l 4Z) (number_at q.l 5Z) (number_at q.l 6Z) (number_at q.l 7Z) (number_at q.l 8Z) q.y n c

let (ground_is @ total) (q : {q : ground_line | is_ground q}) (p : t) (e : {e : pair list | stands q.l (changes q.l p) 1Z e}) :
    {u : unit | let l = q.l in let g = of_line q e in let r = changes l p in let why = row_why l r (number_at l 5Z) in let sum = products l r 1Z in
      g.state === over (ground_reason l p) (ground_state l p) && g.total.lack = why && g.total.top = sum && g.total.under = 1Z && g.mean.lack = why && g.many = used_from l r 1Z
      && (why <> 0Z || (g.mean.top = sum && g.mean.under = g.many && 0Z < g.many)) && g.trend.lack = trend_reason l p && (g.trend.lack <> 0Z || (g.trend.top = change_trend l p && g.trend.under = 1Z))} =
  is_ground_def q; let l = q.l in let turn = number_at l 4Z in let gaps = number_at l 5Z in let crit = number_at l 6Z in let zero = number_at l 7Z in let flat = number_at l 8Z in
  let r = changes l p in changes_def l p; ground_of_def turn gaps crit zero flat e; total_is l r gaps e; mean_is l r gaps e; turns_is l r turn gaps crit e; sums_are l r 1Z e; why_is l r gaps e; weights_count l r 1Z;
  no_answer_if_def (weights l r 1Z <= 0Z); or_else_def (row_why l r gaps) (no_answer_if (weights l r 1Z <= 0Z));
  change_trend_def l p; trend_reason_def l p; ground_reason_def l p; ground_state_def l p; let total = total_of gaps e in let way = trend_of turn gaps crit e in as_cell_def total; as_cell_def way;
  let v = Water_spec.state zero flat total.top way.top in let c = [ as_cell total; as_cell way ] in figure_def c true v; first_missing_def c; first_missing_def [ as_cell way ]; first_missing_def [];
  over_def total.lack total.top; over_def way.lack way.top; missing_def total.lack; missing_def way.lack; known_def total.top; known_def way.top; or_else_def (row_why l r gaps) (trend_reason l p);
  Water_spec.state_def zero flat total.top way.top; trend_def l r turn crit; over_def (ground_reason l p) v; over_def (ground_reason l p) (ground_state l p)

let rec (grounds_written @ total) (q : {q : ground_line | is_ground q}) (p : t) (n : {n : t | 0Z <= n})
    (c : {c : cell list | reads q.l p c && count c = q.y * n && column_fits (-100_000_000_000_000Z) 100_000_000_000_000Z 0Z 1Z q.y q.y n c}) :
    {u : unit | is_written (put_steps (all_of_line q n c)) (ground_steps q.l p n)} =
  is_ground_def q; let l = q.l in let y = q.y in let g = all_of_line q n c in grounds_def (number_at l 4Z) (number_at l 5Z) (number_at l 6Z) (number_at l 7Z) (number_at l 8Z) y n c; put_steps_def g; ground_steps_def l p n;
  is_written_def [] []; watershed_size_def l 0Z 1Z; column_fits_def (-100_000_000_000_000Z) 100_000_000_000_000Z 0Z 1Z y y n c;
  if n = 0Z then () else begin
    one_less y n; not_less y (n - 1Z); let e = pick 0Z 1Z y c in pick_is l p 0Z 1Z y c (-100_000_000_000_000Z) 100_000_000_000_000Z; let r = changes l p in changes_def l p; x_at_def r 1Z; single_is l r 1Z e;
    let e = single e in ground_is q p e; behind_reads l p y c; let later = cells_behind y c in let p' = p + 2Z * y in grounds_written q p' (n - 1Z) later;
    let g = of_line q e in let more = put_steps (all_of_line q (n - 1Z) later) in let items = ground_steps l p' (n - 1Z) in let why = row_why l r (number_at l 5Z) in let sum = products l r 1Z in
    let r4 = Some g.many :: more in let i4 = Number g.many :: items in number_put g.many more items;
    let r3 = put (rounded 1Z g.trend) r4 in let i3 = Figure (g.trend.lack, 1Z * change_trend l p, 1Z) :: i4 in rounded_put 1Z g.trend g.trend.lack (change_trend l p) 1Z r4 i4;
    let r2 = put (rounded 1Z g.mean) r3 in let i2 = Figure (why, 1Z * sum, g.many) :: i3 in rounded_put 1Z g.mean why sum g.many r3 i3;
    rounded_put 1Z g.total why sum 1Z r2 i2 end
[@@decreases n]
let rec (states_written @ total) (q : {q : ground_line | is_ground q}) (p : t) (n : {n : t | 0Z <= n})
    (c : {c : cell list | reads q.l p c && count c = q.y * n && column_fits (-100_000_000_000_000Z) 100_000_000_000_000Z 0Z 1Z q.y q.y n c}) (r : t option list) (items : {i : item list | is_written r i}) :
    {u : unit | is_written (put_states (all_of_line q n c) r) (ground_items q.l p n items)} =
  is_ground_def q; let l = q.l in let y = q.y in let g = all_of_line q n c in grounds_def (number_at l 4Z) (number_at l 5Z) (number_at l 6Z) (number_at l 7Z) (number_at l 8Z) y n c; put_states_def g r; ground_items_def l p n items;
  watershed_size_def l 0Z 1Z; column_fits_def (-100_000_000_000_000Z) 100_000_000_000_000Z 0Z 1Z y y n c;
  if n = 0Z then () else begin
    one_less y n; not_less y (n - 1Z); let e = pick 0Z 1Z y c in pick_is l p 0Z 1Z y c (-100_000_000_000_000Z) 100_000_000_000_000Z; let w = changes l p in changes_def l p; x_at_def w 1Z; single_is l w 1Z e;
    let e = single e in ground_is q p e; behind_reads l p y c; let later = cells_behind y c in let p' = p + 2Z * y in states_written q p' (n - 1Z) later r items;
    whole_put (ground_reason l p) (ground_state l p) (of_line q e).state (put_states (all_of_line q (n - 1Z) later) r) (ground_items l p' (n - 1Z) items) end
[@@decreases n]

let (ground_told @ total) (l : word list) : {u : unit | let a = ground_reply l in settled (grid_question l 9Z 0Z 1Z) (ground_argument l) (yearly_size l) (ground_range l) (ground_says l a) a} =
  let a = ground_reply l in settled_def (grid_question l 9Z 0Z 1Z) (ground_argument l) (yearly_size l) (ground_range l) (ground_says l a) a;
  ground_reply_def l; grid_question_def l 9Z 0Z 1Z; ground_argument_def l; yearly_size_def l; ground_range_def l; ground_says_def l a; answer_is a; watershed_size_def l 0Z 1Z;
  amount_up l; rest_at_def l 0Z; step l 0Z; step l 1Z; step l 2Z; step l 3Z; step l 4Z; step l 5Z; step l 6Z; step l 7Z; step l 8Z;
  match l with
  | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: rest ->
    word_is l 2Z; word_is l 3Z; amount_rest l 9Z; amount_up rest; let w = number_at l 2Z in let y = number_at l 3Z in is_grid_def 0Z 1Z w y rest; has_years_def w y; outside_def 1Z w 100_000Z; outside_def 1Z y 100Z;
    argument_is l 4Z 1Z 2Z; argument_is l 5Z 0Z 1Z; argument_is l 6Z 0Z 1_000_000_000Z; argument_is l 7Z 0Z 1Z; argument_is l 8Z 0Z 1Z;
    if grid_question l 9Z 0Z 1Z && not (ground_argument l) && not (yearly_size l) then begin
      not_less w y; let cells = cells_of rest in reads_all l 9Z (w * y); is_amount_def 0Z 1Z y y w cells; bad_amounts_def l 9Z 2Z y (2Z * y);
      column_is l 9Z 0Z 1Z y y w cells (-100_000_000_000_000Z) 100_000_000_000_000Z;
      if ground_range l then () else begin
        let q = { l; w; y } in is_ground_def q; grounds_written q 9Z w cells; let r = put_steps (all_of_line q w cells) in let steps = ground_steps l 9Z w in states_written q 9Z w cells r steps;
        size_def a; size_up (tail a 1Z); written_shows a 1Z (ground_items l 9Z w steps) end end
    else ()
  | _ -> ()
let (ground_one @ total) (l : word list) (a : {a : t option list | gives a 0Z 0Z && ground_says l a}) (b : {b : t option list | gives b 0Z 0Z && ground_says l b}) : {u : unit | a === b} =
  ground_says_def l a; ground_says_def l b; same_before_def a b 0Z; one_more a b 0Z 0Z; one_shown a b 1Z (ground_items l 9Z (number_at l 2Z) (ground_steps l 9Z (number_at l 2Z)))
