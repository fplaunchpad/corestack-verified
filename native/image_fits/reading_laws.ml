(* A line says a question exactly when it is written for it: [reading (written n)] is [n], and a line with a question is [written] for that one. *)
open Bigint
open Word_spec
open Asked_spec

let (flag_is @ total) (b : bool) : {u : unit | flag_in (flag_word b) === Some b} = flag_word_def b; flag_in_def (flag_word b)
let (flag_back @ total) (w : word) : {u : unit | match flag_in w with Some b -> w === flag_word b | None -> true} = flag_in_def w; match flag_in w with Some b -> flag_word_def b | None -> ()
let (start_is @ total) (k : start) : {u : unit | start_in (start_word k) === Some k} = start_word_def k; start_in_def (start_word k); match k with First | Third | Best -> ()
let (start_back @ total) (w : word) : {u : unit | match start_in w with Some k -> w === start_word k | None -> true} = start_in_def w; match start_in w with Some k -> start_word_def k | None -> ()

let rec (shots_up @ total) (l : shot list) : {u : unit | 0Z <= many_shots l} = many_shots_def l; match l with [] -> () | _ :: r -> shots_up r
let rec (seens_up @ total) (l : seen list) : {u : unit | 0Z <= many_seens l} = many_seens_def l; match l with [] -> () | _ :: r -> seens_up r
let rec (shots_there @ total) (n : shot list) (l : word list) : {u : unit | take_shots (many_shots n) (put_shots n l) === Some { shots_ = n; behind_shots = l }} =
  many_shots_def n; put_shots_def n l; take_shots_def (many_shots n) (put_shots n l); match n with [] -> () | _ :: r -> shots_up r; shots_there r l
let rec (seens_there @ total) (n : seen list) (l : word list) : {u : unit | take_seens (many_seens n) (put_seens n l) === Some { seens_ = n; behind_seens = l }} =
  many_seens_def n; put_seens_def n l; take_seens_def (many_seens n) (put_seens n l); match n with [] -> () | _ :: r -> seens_up r; seens_there r l
let rec (rings_there @ total) (n : t option list) : {u : unit | take_rings (put_rings n) === Some n} = put_rings_def n; take_rings_def (put_rings n); match n with [] -> () | _ :: r -> rings_there r
let rec (cells_there @ total) (n : cell list) : {u : unit | take_cells (put_cells n) === Some n} = put_cells_def n; take_cells_def (put_cells n); match n with [] -> () | _ :: r -> cells_there r
let rec (shots_back @ total) (n : t) (l : word list) : {u : unit | match take_shots n l with Some g -> l === put_shots g.shots_ g.behind_shots && n = many_shots g.shots_ | None -> true} =
  take_shots_def n l;
  match take_shots n l with None -> () | Some g -> many_shots_def g.shots_; put_shots_def g.shots_ g.behind_shots; if n = 0Z then () else (match l with Word (Some _) :: Word _ :: Word _ :: r -> shots_back (n - 1Z) r | _ -> ())
let rec (seens_back @ total) (n : t) (l : word list) : {u : unit | match take_seens n l with Some g -> l === put_seens g.seens_ g.behind_seens && n = many_seens g.seens_ | None -> true} =
  take_seens_def n l;
  match take_seens n l with None -> () | Some g -> many_seens_def g.seens_; put_seens_def g.seens_ g.behind_seens; if n = 0Z then () else (match l with Word (Some _) :: Word _ :: Word _ :: r -> seens_back (n - 1Z) r | _ -> ())
let rec (rings_back @ total) (l : word list) : {u : unit | match take_rings l with Some g -> l === put_rings g | None -> true} =
  take_rings_def l; match take_rings l with None -> () | Some g -> put_rings_def g; (match l with Word _ :: r -> rings_back r | _ -> ())
let rec (cells_back @ total) (l : word list) : {u : unit | match take_cells l with Some g -> l === put_cells g | None -> true} =
  take_cells_def l; match take_cells l with None -> () | Some g -> put_cells_def g; (match l with Word (Some _) :: Word (Some _) :: r -> cells_back r | _ -> ())

(* {1 The question of a line} *)

let (written_is_read @ total) (n : question) : {u : unit | reading (written n) === Some n} =
  let l = written n in written_def n; reading_def l;
  match n with
  | Series q -> written_series_def q; flag_is q.cut; flag_is q.worst; flag_is q.zeroed; shots_there q.shots (put_seens q.seens []); seens_there q.seens []; (match l with _ :: r -> reading_series_def r | [] -> ())
  | Rings q -> written_rings_def q; start_is q.start; rings_there q.profile; (match l with _ :: r -> reading_rings_def r | [] -> ())
  | Cells q -> written_cells_def q; cells_there q.pairs; (match l with _ :: r -> reading_cells_def r | [] -> ())
let (series_back @ total) (r : word list) : {u : unit | match reading_series r with Some n -> Word (Some 1Z) :: r === written n | None -> true} =
  reading_series_def r;
  match reading_series r with
  | Some (Series q as n) ->
    written_def n; written_series_def q;
    (match r with
      | Word (Some _) :: Word (Some _) :: Word (Some _) :: Word (Some _) :: c :: Word (Some _) :: Word (Some _) :: w :: Word (Some _) :: Word (Some _) :: z :: Word (Some _) :: Word (Some _) :: Word (Some n) :: Word (Some m) :: r ->
        flag_back c; flag_back w; flag_back z; shots_back n r; (match take_shots n r with Some g -> seens_back m g.behind_shots | None -> ())
      | _ -> ())
  | _ -> ()
let (profile_back @ total) (r : word list) : {u : unit | match reading_rings r with Some n -> Word (Some 2Z) :: r === written n | None -> true} =
  reading_rings_def r;
  match reading_rings r with
  | Some (Rings q as n) -> written_def n; written_rings_def q; (match r with Word (Some _) :: Word (Some _) :: s :: Word (Some _) :: Word (Some _) :: Word (Some _) :: Word (Some _) :: Word (Some _) :: r -> start_back s; rings_back r | _ -> ())
  | _ -> ()
let (columns_back @ total) (r : word list) : {u : unit | match reading_cells r with Some n -> Word (Some 3Z) :: r === written n | None -> true} =
  reading_cells_def r;
  match reading_cells r with
  | Some (Cells q as n) -> written_def n; written_cells_def q; (match r with Word (Some _) :: Word (Some _) :: Word (Some _) :: Word (Some _) :: Word (Some _) :: Word (Some _) :: Word (Some _) :: r -> cells_back r | _ -> ())
  | _ -> ()
let (read_is_written @ total) (l : word list) : {u : unit | match reading l with Some n -> l === written n | None -> true} =
  reading_def l; match l with Word (Some k) :: r -> if k = 1Z then series_back r else if k = 2Z then profile_back r else if k = 3Z then columns_back r else () | _ -> ()
