(* The answer to a line without a search of all lines for each watershed and each village: trees give the lines of one key, and a set of the villages that were met
   finds one that comes twice. *)
open Bigint
open Word_spec
open Cell_spec
open Layers_spec
open Reduce_spec
open Engine_spec
open Key_tree

(* {1 Trees of lines} *)

let[@def] rec lists_tree (l : list_line list) : list_line tree = match l with [] -> Tip | x :: rest -> grow (lists_tree rest) (slot (number x.watershed)) x
let[@def] rec values_tree (l : value_line list) : value_line tree = match l with [] -> Tip | x :: rest -> grow (values_tree rest) (slot (number x.village)) x
let rec (lists_found @ total) (l : list_line list) (k : t) : {u : unit | bags_at k (get (lists_tree l) (slot k)) === bags_at k l} =
  lists_tree_def l; bags_at_def k l; slot_small k;
  match l with
  | [] -> get_def (Tip : list_line tree) (slot k)
  | x :: rest ->
    lists_found rest k; let v = number x.watershed in slot_small v; grow_told (lists_tree rest) (slot v) x (slot k); let found = get (lists_tree rest) (slot k) in bags_at_def k (x :: found); is_key_def k x.watershed; number_def x.watershed
let rec (values_found @ total) (l : value_line list) (k : t) : {u : unit | amounts_at k (get (values_tree l) (slot k)) === amounts_at k l} =
  values_tree_def l; amounts_at_def k l; slot_small k;
  match l with
  | [] -> get_def (Tip : value_line tree) (slot k)
  | x :: rest ->
    values_found rest k; let v = number x.village in slot_small v; grow_told (values_tree rest) (slot v) x (slot k); let found = get (values_tree rest) (slot k) in amounts_at_def k (x :: found); is_key_def k x.village; number_def x.village

type lists_kept = No_tree | Tree of list_line tree
type values_kept = No_values_tree | Values_tree of value_line tree
let[@def] keep_lists (l : lists) : lists_kept = match l with No_lists -> No_tree | Lists l -> Tree (lists_tree l)
let[@def] keep_values (l : values) : values_kept = match l with No_layer -> No_values_tree | Layer l -> Values_tree (values_tree l)
let[@def] rec keep_all (l : values list) : values_kept list = match l with [] -> [] | x :: rest -> keep_values x :: keep_all rest
let (quick_list @ total) (lists : lists @ ghost) (i : {i : lists_kept | i === keep_lists lists}) (k : t) : {r : listed | r === list_at lists k} =
  ghost_ (keep_lists_def lists; list_at_def lists k; match lists with No_lists -> () | Lists l -> lists_found l k);
  match i with No_tree -> Unlisted 1Z | Tree tree -> let own = Lists (get tree (slot k)) in ghost_ (list_at_def own k); list_at own k
let (quick_amount @ total) (values : values @ ghost) (i : {i : values_kept | i === keep_values values}) (k : t) : {r : cell | r === amount_of values k} =
  ghost_ (keep_values_def values; amount_of_def values k; match values with No_layer -> () | Layer l -> values_found l k);
  match i with No_values_tree -> missing 1Z | Values_tree tree -> let own = Layer (get tree (slot k)) in ghost_ (amount_of_def own k); amount_of own k
let rec (kept_at @ total) (all : values list @ ghost) (l : {l : values_kept list | l === keep_all all}) (i : t) : {r : values_kept | r === keep_values (values_at all i)} =
  ghost_ (keep_all_def all; values_at_def all i; keep_values_def No_layer);
  match l with [] -> No_values_tree | x :: rest -> if i <= 1Z then x else kept_at (ghost_ (match all with [] -> [] | _ :: more -> more)) rest (i - 1Z)

(* {1 Each village once} *)

let[@def] rec set_of (l : t list) : t tree = match l with [] -> Tip | v :: rest -> grow (set_of rest) (slot v) v
let rec (set_told @ total) (l : t list) (v : t) : {u : unit | seen_in v (get (set_of l) (slot v)) === seen_in v l} =
  set_of_def l; seen_in_def v l; slot_small v;
  match l with
  | [] -> get_def (Tip : t tree) (slot v)
  | w :: rest -> set_told rest v; slot_small w; grow_told (set_of rest) (slot w) w (slot v); let found = get (set_of rest) (slot v) in seen_in_def v (w :: found)
let rec (quick_different @ total) (seen : t list @ ghost) (i : {i : t tree | i === set_of seen}) (l : word list) : {r : t list | r === different seen l} =
  ghost_ (different_def seen l);
  match l with
  | [] -> []
  | e :: rest ->
    let v = number e in
    if v < 1Z then quick_different (ghost_ seen) i rest
    else begin
      let place = slot v in ghost_ (set_told seen v);
      if seen_in v (get i place) then quick_different (ghost_ seen) i rest
      else begin ghost_ (set_of_def (v :: seen)); let more = quick_different (ghost_ (v :: seen)) (grow i place v) rest in v :: more end end

(* {1 The figures} *)

let rec (quick_amounts @ total) (values : values @ ghost) (i : {i : values_kept | i === keep_values values}) (l : t list) : {r : Pattern_spec.value list | r === amounts_of values l} =
  ghost_ (amounts_of_def values l); match l with [] -> [] | v :: rest -> let c = quick_amount (ghost_ values) i v in let x = Marked_spec.as_value (Grid_spec.exactly c) in let more = quick_amounts (ghost_ values) i rest in x :: more
let rec (quick_figures @ total) (q : given) (i : {i : values_kept list | i === keep_all q.values}) (own : own) (l : wanted list) : {r : Pattern_spec.entry list | r === figures_of q own l} =
  ghost_ (figures_of_def q own l);
  match l with
  | [] -> []
  | f :: rest ->
    ghost_ (figure_of_def q own f);
    let x : {x : Pattern_spec.entry | x === figure_of q own f} =
      (if number f.kind = 8Z then begin
         let c = first_of f.columns in let values = ghost_ (values_at q.values c) in ghost_ (village_figure_def values own.villages);
         match own.villages with
         | Unlisted r -> Pattern_spec.Absent r
         | Listed a -> let kept = kept_at (ghost_ q.values) i c in ghost_ (set_of_def []); let d = quick_different (ghost_ []) Tip a in Pattern_spec.Any (quick_amounts (ghost_ values) kept d) end
       else figure_of q own f) in
    let more = quick_figures q i own rest in x :: more
let rec (quick_watersheds @ total) (q : given) (i : {i : values_kept list | i === keep_all q.values}) (lists : lists @ ghost) (tree : {i : lists_kept | i === keep_lists lists}) (wanted : wanted list) (w : t) (last : t) (columns : column list)
    (names : Names_spec.name list list) : {r : Pattern_spec.entry list list | r === watersheds_from q lists wanted w last columns names} =
  ghost_ (watersheds_from_def q lists wanted w last columns names);
  if last < w then []
  else begin
    let villages = quick_list (ghost_ lists) tree w in let own = { rows = first_rows columns; names = first_names names; villages } in let x = quick_figures q i own wanted in
    let later = later_rows columns in let more = later_names names in let rest = quick_watersheds q i (ghost_ lists) tree wanted (w + 1Z) last later more in x :: rest end
[@@decreases if last < w then 0Z else last - w + 1Z]
let (quick_engine @ total) (w : t) (unrated : t) (crit : t) (q : engine) : {r : Pattern_spec.entry list list | r === engine_figures w unrated crit q} =
  ghost_ (engine_figures_def w unrated crit q); let g = { unrated; crit; values = q.values_ } in quick_watersheds g (keep_all q.values_) (ghost_ q.lists_) (keep_lists q.lists_) q.wanted_ 1Z w q.columns_ q.names_

(* {1 The answer} *)

let (quick_reply @ total) (l : word list) : {r : t option list | r === Question_spec.reply l} =
  ghost_ (Question_spec.reply_def l; engine_reply_def l);
  match l with
  | Word (Some section) :: Word (Some entry) :: w :: rest when section = 5Z && entry = 315Z && is_from_to 0Z w 100_000Z && not (some_odd rest) ->
    ghost_ (is_from_to_def 0Z w 100_000Z);
    (match rest with
     | unknown :: unrated :: crit :: Word (Some c) :: Word (Some n) :: Word (Some v) :: Word (Some f) :: Word (Some p) :: rest when 0Z <= c && 0Z <= n && 0Z <= v && 0Z <= f && 0Z <= p ->
       let k = { some_c = c; some_n = n; some_v = v; some_f = f; some_p = p } in
       (match engine_of (number w) k rest with
        | None -> refuse 2Z
        | Some q ->
          if not (is_from_to 0Z unknown 1Z && is_from_to 0Z unrated 1Z && is_from_to 0Z crit 1_000_000_000Z && right_arguments k q) then refuse 11Z
          else if not (right_sizes k q) then refuse 12Z else if not (right_ranges q) then refuse 13Z
          else Some 0Z :: engine_answer (number unknown) q.table (quick_engine (number w) (number unrated) (number crit) q))
     | _ -> Question_spec.reply l)
  | _ -> Question_spec.reply l
