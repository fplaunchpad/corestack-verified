(* The answer to an accepted question is right by plain.ml and names_plain.ml. *)
open Bigint
open Cell_spec
open Rule_spec
open Question_spec
open Plain
open Names_plain
open Place_laws
open Row_laws
open Figure_laws

(* {1 How many numbers there are} *)

let (put_size @ total) (f : figure) (rest : t list) : {u : unit | size (put f rest) = 2Z + size rest} = put_def f rest; size_def (put f rest); size_def (f.reason :: rest)
let (block_size @ total) (kind : {k : t | is_section k}) (a : t) (b : t) (ys : t list) (w : t) (one : cell list) (two : cell list) : {u : unit | size (figures kind a b ys w one two) = block kind} =
  is_section_def kind; figures_def kind a b ys w one two; block_def kind; size_def [];
  let c = at one 0Z in put_size (alone c) [];
  worse_def a b one two; put_size (low_yield a b one two) []; put_size (worse_area one two) (put (low_yield a b one two) []);
  trees_def a one two; let down = at two 0Z in let l1 = put (figure [ down ] (nearest (a * num down) 100Z)) [] in let l2 = put (alone (at two 1Z)) l1 in let l3 = put (alone down) l2 in
  put_size (figure [ down ] (nearest (a * num down) 100Z)) []; put_size (alone (at two 1Z)) l1; put_size (alone down) l2; put_size (alone c) l3;
  shares_def a one two; let years = years_of one in let s = put (cropped_share c (at two 0Z)) [] in
  put_size (cropped_share c (at two 0Z)) []; size_def (places years :: s); size_def (knowns years :: places years :: s); put_size (mean_share a c years) (knowns years :: places years :: s);
  water_and_fire_def a w one two; put_size (fires a (at two 0Z)) []; put_size (upstream w c) (put (fires a (at two 0Z)) []);
  nutrient_def a b one two; let x = share_low a b one in let j = lows a b one in let d = at two 0Z in let rises = not (falls one) in
  let n1 = put (figure_if (with_last one d) rises (nearest (x.up * num d) (100Z * x.down))) [] in let n2 = put (figure_if one rises (percent_of (j + 1Z))) n1 in let n3 = put (figure_if one rises (percent_of j)) n2 in
  put_size (figure_if (with_last one d) rises (nearest (x.up * num d) (100Z * x.down))) []; put_size (figure_if one rises (percent_of (j + 1Z))) n1; put_size (figure_if one rises (percent_of j)) n2; put_size (figure_if one rises (nearest (100Z * x.up) x.down)) n3;
  tree_shares_def a one two; let g = put (against_mean a one (at two 1Z)) [] in let h = put (against_mean a one d) g in
  put_size (against_mean a one (at two 1Z)) []; put_size (against_mean a one d) g; size_def (places one :: h); size_def (knowns one :: places one :: h); put_size (mean_trees a one) (knowns one :: places one :: h);
  streams_def one; put_size (if c.why <> 0Z then none c.why else if is_in (m ()) (entries c) then none 4Z else known (total (entries c))) [];
  ever_cropped_def a b ys one;
  (match taken a b ys years with
   | Year (y, area) -> size_def [ y ]; put_size (known area) [ y ]
   | No_year -> let k = [ (if c.why = 0Z then 0Z else m ()) ] in size_def k; put_size (figure [ c ] (10_000Z * num c)) k);
  weeks_def one; let e = entries c in let is_season = (match e with [] -> false | _ -> true) in
  let w0 = put (figure_if [ c ] is_season (other_labels e)) [] in let w1 = put (figure_if [ c ] is_season (labels 3Z e)) w0 in let w2 = put (figure_if [ c ] is_season (labels 2Z e)) w1 in let w3 = put (figure_if [ c ] is_season (labels 1Z e)) w2 in
  put_size (figure_if [ c ] is_season (other_labels e)) []; put_size (figure_if [ c ] is_season (labels 3Z e)) w0; put_size (figure_if [ c ] is_season (labels 2Z e)) w1; put_size (figure_if [ c ] is_season (labels 1Z e)) w2; put_size (figure_if [ c ] is_season (labels 0Z e)) w3

let rec (join_size @ total) (f : t list) (g : t list) : {u : unit | size (join f g) = size f + size g} = join_def f g; size_def f; size_def (join f g); match f with [] -> () | _ :: r -> join_size r g
let rec (outs_join @ total) (a : t list) (o : t) (f : t list) (g : {g : t list | outs a o (join f g)}) : {u : unit | outs a o f && outs a (o + size f) g} =
  join_def f g; size_def f; outs_def a o f; outs_def a o (join f g); match f with [] -> () | _ :: r -> outs_join a (o + 1Z) r g
(* A list stands in what begins with it from its first place on. *)
let rec (outs_behind @ total) (v : t) (a : t list) (o : {o : t | 0Z <= o}) (f : {f : t list | outs a o f}) : {u : unit | outs (v :: a) (o + 1Z) f} =
  outs_def a o f; outs_def (v :: a) (o + 1Z) f; out_def (v :: a) (o + 1Z); match f with [] -> () | _ :: r -> outs_behind v a (o + 1Z) r
let rec (outs_all @ total) (a : t list) : {u : unit | outs a 0Z a} = outs_def a 0Z a; out_def a 0Z; match a with [] -> () | v :: r -> outs_all r; outs_behind v r 0Z r

(* {1 The figures of one watershed} *)

let rec (all_whole @ total) (ys : {ys : word list | all_from_to 2000Z 2100Z (numbers ys)}) : {u : unit | not (some_odd ys)} =
  numbers_def ys; all_from_to_def 2000Z 2100Z (numbers ys); some_odd_def ys; match ys with [] -> () | w :: r -> number_def w; is_odd_def w; from_to_def 2000Z (number w) 2100Z; all_whole r

let (figures_told @ total) (l : word list) (s : {s : section | stands l (Section s) && refusal (Section s) = 0Z}) (w : t) (a : t list) (o : {o : t | outs a o (figures_of s w)}) : {u : unit | block_says l w a o} =
  let k = number_at l 0Z in let n = s.n in
  stands_def l (Section s); refusal_def (Section s); figures_of_def s w; shapes k n; is_section_def k; block_says_def l w a o;
  let f = first_shape k n in let g = second_shape k in
  let x = { l; p = first_layer l; f; key = w } in let y = { l; p = second_layer l; f = g; key = w } in
  cells_of_first_def k n; cells_of_second_def k; first_shape_def k n; second_shape_def k; has_second_def k; first_right_def k s.a; second_right_def k s.b; arguments_def k; from_to_def 2000Z s.b 2100Z;
  let one = row s.one w 0Z (cells_of_first k n) in let two = row s.two w 0Z (cells_of_second k) in
  figures_def k s.a s.b (numbers s.ys) w one two;
  row_told x s.one 0Z (if f < 0Z then 1Z else f); (if has_second k then row_told y s.two 0Z g else ());
  let high (i : {i : t | 0Z <= i}) : {u : unit | k = 2Z || k = 7Z || k = 12Z || 0Z <= largest k 1Z i} = largest_def k 1Z i in
  if k = 2Z then begin let c = at one 0Z in put_told a o (alone c) []; alone_is c; cell_at x one 0Z; figure_is a o (why x 0Z) (seen x 0Z) (alone c) end
  else if k = 3Z then worse_told l x y one two a o
  else if k = 4Z then trees_told l x y one two a o
  else if k = 6Z then begin row_up k 1Z s.one w 0Z (cells_of_first k n) (fun i -> high i); shares_told l x y one two a o end
  else if k = 7Z then upstream_told l x y one two a o
  else if k = 8Z then nutrient_told l x y one two a o
  else if k = 9Z then begin row_up k 1Z s.one w 0Z (cells_of_first k n) (fun i -> high i); loss_told l x y one two a o end
  else if k = 10Z then streams_told l x one a o
  else if k = 11Z then begin all_whole s.ys; ever_told l x one s.ys a o end
  else weeks_told l x one a o

let rec (blocks_told @ total) (l : word list) (s : {s : section | stands l (Section s) && refusal (Section s) = 0Z}) (i : {i : t | 0Z <= i}) (asked : {r : t list | nums l (6Z + i) r && i + length r = number_at l 4Z})
    (a : t list) (o : {o : t | outs a o (all_figures s asked) && size a = o + size (all_figures s asked)}) : {u : unit | blocks_say l i a o} =
  nums_def l (6Z + i) asked; length_def asked; Refusal_laws.length_up asked; all_figures_def s asked; blocks_say_def l i a o; size_def (all_figures s asked);
  match asked with
  | [] -> ()
  | w :: r ->
    Refusal_laws.length_up r; let f = figures_of s w in let more = all_figures s r in
    outs_join a o f more; join_size f more; figures_told l s w a o; stands_def l (Section s); figures_of_def s w;
    block_size s.kind s.a s.b (numbers s.ys) w (row s.one w 0Z (cells_of_first s.kind s.n)) (row s.two w 0Z (cells_of_second s.kind));
    blocks_told l s (i + 1Z) r a (o + block (number_at l 0Z))

(* {1 Columns} *)

let rec (pairs_end @ total) (l : word list) (i : t) (xs : {xs : t list | pairs_stand l i xs}) : {u : unit | i <= amount l} = pairs_stand_def l i xs; match xs with [] -> () | _ :: r -> pairs_end l (i + 2Z) r
(* No mark is M, so each word of the marks is a whole number. *)
let rec (marks_whole @ total) (l : word list) (i : t) (k : {k : t list | nums l i k && not (is_in (gone ()) k)}) : {u : unit | not (some_odd_word l i (i + length k))} =
  nums_def l i k; length_def k; Refusal_laws.length_up k; is_in_def (gone ()) k; some_odd_word_def l i (i + length k); Refusal_laws.odd_gone l i; match k with [] -> () | _ :: r -> Refusal_laws.length_up r; marks_whole l (i + 1Z) r
let rec (reads_told @ total) (l : word list) (marks : {k : t list | nums l 2Z k && length k = number_at l 1Z && not (some_odd_word l 2Z (2Z + length k)) && not (is_in (gone ()) k)}) (i : t) (xs : {xs : t list | pairs_stand l i xs})
    (a : t list) (o : {o : t | outs a o (read_marks marks xs) && size a = o + size (read_marks marks xs)}) : {u : unit | reads_say l i a o} =
  pairs_stand_def l i xs; read_marks_def marks xs; reads_say_def l i a o; let f = read_marks marks xs in outs_def a o f; size_def f;
  match xs with [] -> () | x :: r -> reads_told l marks (i + 2Z) r a (o + 1Z); Refusal_laws.in_is l x 2Z marks; Refusal_laws.in_is l (number_at l (i + 1Z)) 2Z marks; pairs_end l (i + 2Z) r
let rec (writes_told @ total) (l : word list) (marked : {b : bool | b === (number_at l 1Z = 1Z) && (b || (number_at l 1Z = 0Z && number_at l 2Z = 0Z))}) (i : t) (xs : {xs : t list | nums l i xs && i + length xs = amount l})
    (a : t list) (o : {o : t | outs a o (write_marks marked (number_at l 2Z) xs) && size a = o + size (write_marks marked (number_at l 2Z) xs)}) : {u : unit | writes_say l i a o} =
  let mark = number_at l 2Z in nums_def l i xs; length_def xs; Refusal_laws.length_up xs; write_marks_def marked mark xs; writes_say_def l i a o; let f = write_marks marked mark xs in outs_def a o f; size_def f;
  match f with
  | _ :: g -> outs_def a (o + 1Z) g; size_def g; (match xs with [] -> () | _ :: r -> Refusal_laws.length_up r; writes_told l marked (i + 1Z) r a (o + 2Z))
  | [] -> ()

(* {1 Every answer} *)

let (answer_told @ total) (l : word list) (q : {q : question | stands l q && refusal q = 0Z}) : {u : unit | answer_says l (0Z :: answer q)} =
  let f = answer q in let a = 0Z :: f in stands_def l q; answer_def q; answer_says_def l a; out_def a 0Z; size_def a; outs_all f; outs_behind 0Z f 0Z f; refusal_def q; is_section_def (number_at l 0Z);
  match q with
  | Section s -> blocks_told l s 0Z s.asked a 1Z
  | Name (_, text, _) -> from_to_def 1Z (number_at l 1Z) 4Z; Names_laws.name_told l text a
  | Landform _ -> Names_laws.landform_told l a
  | Reads (marks, xs, _) -> marks_whole l 2Z marks; reads_told l marks (3Z + number_at l 1Z) xs a 1Z
  | Writes (marked, _, xs, _) -> writes_told l marked 4Z xs a 1Z
