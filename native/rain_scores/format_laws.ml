(* A line says a question exactly when it is written for it. The parts are proved in native/image_scores. *)
open Bigint
open Word_spec
open Asked_spec
open Asking_spec
open Reading_laws

let (area_there @ total) (q : {q : cells_asked | is_fit (Area q)}) : {u : unit | area_in (area_words q) === Some q} =
  let r = q.each in is_fit_def (Area q); area_words_def q; area_in_def (area_words q); flag_is q.all_needed; fields_there (fieldless r.least_years false false r.rain_scale.a r.rain_scale.b) r; fields_whole r
let (made_is_read @ total) (n : {n : ask | is_fit n}) : {u : unit | asked_in (words_for n) === Some n} =
  is_fit_def n; words_for_def n; asked_in_def (words_for n); match n with Score r -> rain_there r | Area q -> area_there q
let (area_back @ total) (l : word list) : {u : unit | match area_in l with Some q -> l === area_words q && is_fit (Area q) | None -> true} =
  area_in_def l;
  match l with
  | Word (Some least_years) :: h :: Word (Some fine) :: Word (Some a) :: Word (Some b) :: r ->
    flag_back h;
    (match flag_in h with
      | Some all_needed ->
        let k = fieldless least_years false false a b in fields_back k r;
        (match fields_in k r with Some n -> let q = { each = n; all_needed; fine } in arguments_back least_years false false a b n; area_words_def q; is_fit_def (Area q) | None -> ())
      | None -> ())
  | _ -> ()
let (read_is_made @ total) (l : word list) : {u : unit | match asked_in l with Some n -> l === words_for n && is_fit n | None -> true} =
  asked_in_def l;
  match asked_in l with
  | Some n -> words_for_def n; is_fit_def n; (match l with Word (Some k) :: r -> if k = 4Z then rain_back r else area_back r | _ -> ())
  | None -> ()
