(* A line says a question exactly when it is written for it. *)
open Bigint
open Word_spec
open Asked_spec
open Chain_spec

let (flag_is @ total) (b : bool) : {u : unit | yes_or_no (flag_word b) === Some b} = flag_word_def b; yes_or_no_def (flag_word b)
let (flag_back @ total) (w : word) : {u : unit | match yes_or_no w with Some b -> w === flag_word b | None -> true} = yes_or_no_def w; match yes_or_no w with Some b -> flag_word_def b | None -> ()
let rec (shots_up @ total) (l : shot list) : {u : unit | 0Z <= many_shots l} = many_shots_def l; match l with [] -> () | _ :: r -> shots_up r
let rec (shots_there @ total) (n : shot list) (l : word list) : {u : unit | take_shots (many_shots n) (put_shots n l) === Some { shots_ = n; behind_shots = l }} =
  many_shots_def n; put_shots_def n l; take_shots_def (many_shots n) (put_shots n l); match n with [] -> () | _ :: r -> shots_up r; shots_there r l
let rec (shots_back @ total) (n : t) (l : word list) : {u : unit | match take_shots n l with Some g -> l === put_shots g.shots_ g.behind_shots && n = many_shots g.shots_ | None -> true} =
  take_shots_def n l;
  match take_shots n l with
  | None -> ()
  | Some g ->
    many_shots_def g.shots_; put_shots_def g.shots_ g.behind_shots; if n = 0Z then () else (match l with Word (Some _) :: Word (Some _) :: Word _ :: Word _ :: Word _ :: Word _ :: r -> shots_back (n - 1Z) r | _ -> ())
let (chain_is_read @ total) (c : chain) : {u : unit | chain_in (chain_words c) === Some c} =
  let l = chain_words c in chain_words_def c; chain_in_def l; flag_is c.leave; flag_is c.by_days; flag_is c.of_mean; put_list_def c; list_in_def { c with shots = [] } (put_list c); shots_there c.shots []
let (list_back @ total) (b : chain) (l : word list) : {u : unit | match list_in b l with Some c -> l === put_list c && c === { b with shots = c.shots } | None -> true} =
  list_in_def b l; match list_in b l with None -> () | Some c -> put_list_def c; (match l with Word (Some n) :: r -> shots_back n r | _ -> ())
let (line_is_written @ total) (l : word list) : {u : unit | match chain_in l with Some c -> l === chain_words c | None -> true} =
  chain_in_def l;
  match chain_in l with
  | None -> ()
  | Some c -> chain_words_def c; (match l with
    | Word (Some way) :: Word (Some w2) :: Word (Some w3) :: Word (Some w4) :: Word (Some w5) :: Word (Some how) :: Word (Some to_right) :: Word (Some upward) :: Word (Some lo) :: Word (Some hi)
      :: e :: d :: m :: Word (Some least) :: Word (Some a) :: Word (Some b) :: r ->
      flag_back e; flag_back d; flag_back m;
      (match yes_or_no e, yes_or_no d, yes_or_no m with
        | Some leave, Some by_days, Some of_mean -> list_back { way; w2; w3; w4; w5; how; to_right; upward; lo; hi; leave; by_days; of_mean; least; scale = { a; b }; shots = [] } r
        | _ -> ())
    | _ -> ())
