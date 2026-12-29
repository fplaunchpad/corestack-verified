(* [reading] finds a question in a line exactly when the line is [written] for it. So the format of asked_spec.ml is the only thing to look at. *)
open Bigint
open Word_spec
open Asked_spec

let rec (values_there @ total) (front : t option list) (n : t option list) : {u : unit | take_values front (put_values n) === Some (onto front n)} =
  put_values_def n; take_values_def front (put_values n); onto_def front n; match n with [] -> () | v :: r -> values_there (v :: front) r; onto_def (v :: front) r
let rec (values_back @ total) (front : t option list) (l : word list) : {n : t option list | match take_values front l with Some v -> v === onto front n && l === put_values n | None -> true} =
  take_values_def front l;
  match l with [] -> put_values_def []; [] | Word v :: r -> let m = values_back (v :: front) r in onto_def front (v :: m); onto_def (v :: front) m; put_values_def (v :: m); v :: m | Odd :: _ -> []
let (written_is_read @ total) (q : question) : {u : unit | reading (written q) === Some q} = written_def q; reading_def (written q); values_there [] q.balance; onto_def [] q.balance
let (read_is_written @ total) (l : word list) : {u : unit | match reading l with Some q -> l === written q | None -> true} =
  reading_def l;
  match reading l with
  | Some q -> written_def q; (match l with _ :: _ :: _ :: _ :: _ :: _ :: _ :: r -> let n = values_back [] r in onto_def [] n | _ -> ())
  | None -> ()
