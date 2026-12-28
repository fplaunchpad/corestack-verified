(* Part B as it runs: what is accepted is checked here, and the correction is the definition itself. *)
open Years_spec
open Three_spec

let rec (classes_3_check @ total) (l : int list) : {u : bool | u = classes_3_good l} =
  ghost_ (classes_3_good_def l);
  match l with [] -> true | c :: later -> ghost_ (is_class_def c); 0 <= c && c <= 12 && c <> 5 && classes_3_check later

let (correct @ total) (g : args) (h : history) : {o : int list option | o === answer_3 g h} =
  ghost_ (answer_3_def g h; args_good_def g; history_3_good_def h; Corrected.yes_or_no_def g.third; Corrected.yes_or_no_def g.town);
  let n = Years.size_of h.y in
  if (g.third = 0 || g.third = 1) && 0 <= g.wet && g.wet <= 2 && (g.town = 0 || g.town = 1)
     && 3 <= n && n <= 40 && Years.size_of h.crop = n && classes_3_check h.y && Years.crops_check h.crop
  then Some (version_3 g h) else None
