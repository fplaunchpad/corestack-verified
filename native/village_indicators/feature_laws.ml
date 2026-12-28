(* Section 4: the numbers of features are those of plain.ml, which counts lines by their places. *)
open Bigint
open Cell_spec
open Rule_spec
open Question_spec
open Plain
open Place_laws
open Row_laws

(* {1 One line} *)

(* What a sector is called there: M for a missing one. *)
let[@def transparent] sector_of (s : t) : value = if s = gone () then Blank else Num s
let (line_told @ total) (l : word list) (p : {p : t | 0Z <= p}) (x : {x : line | line_stands l p 2Z x && p < behind_line l p 2Z}) (s : t) :
    {u : unit | behind_line l p 2Z = p + 3Z && x.key = number_at l p && is_full x === (number_at l (p + 1Z) = 1Z) && same_value (field x.fields 1Z) (sector_of s) === (number_at l (p + 2Z) = s)} =
  line_stands_def l p 2Z x; behind_line_def l p 2Z; is_full_def x; Cell_laws.field_is l (p + 1Z) x.fields 0Z; Cell_laws.field_is l (p + 1Z) x.fields 1Z;
  same_value_def (field x.fields 0Z) (Num 1Z); same_value_def (field x.fields 1Z) (sector_of s)

let rec (full_told @ total) (l : word list) (p : {p : t | 0Z <= p}) (xs : {xs : line list | lines_stand l p 2Z xs}) : {u : unit | some_is_full l p (how_many xs) === some_full xs} =
  lines_stand_def l p 2Z xs; how_many_def xs; some_is_full_def l p (how_many xs); some_full_def xs;
  match xs with [] -> () | x :: r -> Refusal_laws.how_many_up r; line_told l p x 0Z; full_told l (p + 3Z) r
let rec (key_told @ total) (l : word list) (p : {p : t | 0Z <= p}) (xs : {xs : line list | lines_stand l p 2Z xs}) (v : t) : {u : unit | lines_of_key l p (how_many xs) v = with_key (full xs) v && 0Z <= with_key (full xs) v} =
  lines_stand_def l p 2Z xs; how_many_def xs; lines_of_key_def l p (how_many xs) v; full_def xs; with_key_def (full xs) v; one_if_def true; one_if_def false;
  match xs with [] -> () | x :: r -> Refusal_laws.how_many_up r; line_told l p x 0Z; key_told l (p + 3Z) r v
let rec (sector_told @ total) (l : word list) (p : {p : t | 0Z <= p}) (xs : {xs : line list | lines_stand l p 2Z xs}) (w : t) (s : t) :
    {u : unit | let n = with_sector (inside w (full xs)) (sector_of s) in lines_of_sector l p (how_many xs) w s = n && 0Z <= n} =
  lines_stand_def l p 2Z xs; how_many_def xs; lines_of_sector_def l p (how_many xs) w s; full_def xs; inside_def w (full xs); with_sector_def (inside w (full xs)) (sector_of s); one_if_def true; one_if_def false;
  match xs with [] -> () | x :: r -> Refusal_laws.how_many_up r; line_told l p x s; sector_told l (p + 3Z) r w s; one_if_def (same_value (field x.fields 1Z) (sector_of s))

(* {1 The answer} *)

(* The full lines of the layer. *)
let[@def] lines_in (layer : layer) : line list = match layer with Absent -> [] | Lines l -> full l
let (there_told @ total) (l : word list) (layer : {x : layer | layer_stands l 3Z 2Z x}) : {u : unit | why_features l = (if is_there layer then 0Z else 1Z)} =
  layer_stands_def l 3Z 2Z layer; why_features_def l; is_there_def layer;
  match layer with Absent -> () | Lines xs -> full_told l 5Z xs; how_many_def xs; (match xs with [] -> () | _ :: r -> Refusal_laws.how_many_up r)
let (feature_told @ total) (a : t list) (o : t) (there : bool) (v : t) (rest : {r : t list | outs a o (put (feature there v) r)}) : {u : unit | is_figure a o (if there then 0Z else 1Z) v && outs a (o + 2Z) rest} =
  let f = feature there v in feature_def there v; let why = if there then 0Z else 1Z in unless_is why v; put_told a o f rest; figure_is a o why v f
let (put_size @ total) (f : figure) (rest : t list) : {u : unit | size (put f rest) = 2Z + size rest} = put_def f rest; size_def (put f rest); size_def (f.reason :: rest)

(* With an absent layer the numbers behind it are not looked at. *)
let[@def] is_answered (l : word list) (layer : layer) (v : t) (n : t) (is_sector : bool) : bool = not (is_there layer) || n = (if is_sector then lines_of_sector l 5Z (number_at l 4Z) (number_at l 2Z) v else lines_of_key l 5Z (number_at l 4Z) v)
let (number_of_key @ total) (l : word list) (layer : {x : layer | layer_stands l 3Z 2Z x}) (v : t) : {u : unit | let n = with_key (lines_in layer) v in 0Z <= n && is_answered l layer v n false} =
  let n = with_key (lines_in layer) v in is_answered_def l layer v n false; lines_in_def layer; is_there_def layer; layer_stands_def l 3Z 2Z layer; with_key_def [] v; match layer with Absent -> () | Lines xs -> key_told l 5Z xs v
let (number_of_sector @ total) (l : word list) (layer : {x : layer | layer_stands l 3Z 2Z x}) (s : t) : {u : unit | let n = with_sector (inside (number_at l 2Z) (lines_in layer)) (sector_of s) in 0Z <= n && is_answered l layer s n true} =
  let w = number_at l 2Z in let n = with_sector (inside w (lines_in layer)) (sector_of s) in is_answered_def l layer s n true; lines_in_def layer; is_there_def layer; layer_stands_def l 3Z 2Z layer; inside_def w []; with_sector_def [] (sector_of s);
  match layer with Absent -> () | Lines xs -> sector_told l 5Z xs w s
(* A figure with a reason does not depend on its number. *)
let (any_number @ total) (a : t list) (o : t) (why : {w : t | w <> 0Z}) (v : t) (w : t) : {u : unit | is_figure a o why v === is_figure a o why w} = is_figure_def a o why v; is_figure_def a o why w

let rec (sectors_told @ total) (l : word list) (layer : {x : layer | layer_stands l 3Z 2Z x}) (s : {s : t | 1Z <= s}) (a : t list)
    (o : {o : t | let f = sectors (is_there layer) (inside (number_at l 2Z) (lines_in layer)) s (number_at l 1Z) in outs a o f && size a = o + size f}) : {u : unit | sectors_say l s a o} =
  let there = is_there layer in let here = inside (number_at l 2Z) (lines_in layer) in let top = number_at l 1Z in let why = why_features l in
  sectors_def there here s top; sectors_say_def l s a o; there_told l layer;
  if top < s then begin
    let n = with_sector here Blank in number_of_sector l layer (gone ()); is_answered_def l layer (gone ()) n true; feature_told a o there n []; put_size (feature there n) []; size_def [];
    if there then () else any_number a o why n (lines_of_sector l 5Z (number_at l 4Z) (number_at l 2Z) (gone ())) end
  else begin
    let n = with_sector here (Num s) in let rest = sectors there here (s + 1Z) top in
    number_of_sector l layer s; is_answered_def l layer s n true; feature_told a o there n rest; put_size (feature there n) rest; (if there then () else any_number a o why n (lines_of_sector l 5Z (number_at l 4Z) (number_at l 2Z) s)); sectors_told l layer (s + 1Z) a (o + 2Z) end
[@@decreases if number_at l 1Z < s then 0Z else number_at l 1Z - s + 1Z]
let rec (flags_told @ total) (l : word list) (layer : {x : layer | layer_stands l 3Z 2Z x}) (v : {v : t | 1Z <= v}) (a : t list)
    (o : {o : t | let there = is_there layer in let lines = lines_in layer in let w = number_at l 2Z in let f = flags there lines v w (sectors there (inside w lines) 1Z (number_at l 1Z)) in outs a o f && size a = o + size f}) : {u : unit | flags_say l v a o} =
  let there = is_there layer in let lines = lines_in layer in let w = number_at l 2Z in let last = sectors there (inside w lines) 1Z (number_at l 1Z) in let why = why_features l in
  flags_def there lines v w last; flags_say_def l v a o; there_told l layer;
  if w < v then sectors_told l layer 1Z a o
  else begin
    let n = with_key lines v in let m = lines_of_key l 5Z (number_at l 4Z) v in let rest = flags there lines (v + 1Z) w last in
    number_of_key l layer v; is_answered_def l layer v n false; one_if_def (1Z <= n);
    feature_told a o there (one_if (1Z <= n)) (put (feature there n) rest); feature_told a (o + 2Z) there n rest; put_size (feature there n) rest; put_size (feature there (one_if (1Z <= n))) (put (feature there n) rest);
    (if there then () else begin any_number a o why (one_if (1Z <= n)) (if m = 0Z then 0Z else 1Z); any_number a (o + 2Z) why n m end);
    flags_told l layer (v + 1Z) a (o + 4Z) end
[@@decreases if number_at l 2Z < v then 0Z else number_at l 2Z - v + 1Z]
let (features_told @ total) (l : word list) (s : {s : section_4 | stands l (Features s)}) (a : t list) (o : {o : t | let f = features s.w s.s s.layer in outs a o f && size a = o + size f}) : {u : unit | flags_say l 1Z a o} =
  stands_def l (Features s); features_def s.w s.s s.layer; lines_in_def s.layer; flags_told l s.layer 1Z a o
