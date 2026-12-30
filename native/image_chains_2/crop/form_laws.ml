(* A line says a question exactly when it is written for it. *)
open Bigint
open Word_spec
open Asked_spec
open Chain_spec
open Reading_laws
open Format_laws
open Crop_form

let rec (stored_up @ total) (l : stored list) : {u : unit | 0Z <= many_stored l} = many_stored_def l; match l with [] -> () | _ :: r -> stored_up r
let rec (centres_up @ total) (l : one_centre list) : {u : unit | 0Z <= many_centres l} = many_centres_def l; match l with [] -> () | _ :: r -> centres_up r
let rec (stored_there @ total) (n : stored list) (l : word list) : {u : unit | take_stored (many_stored n) (put_all_stored n l) === Some { stored_ = n; behind_stored = l }} =
  many_stored_def n; put_all_stored_def n l; take_stored_def (many_stored n) (put_all_stored n l); match n with [] -> () | s :: r -> stored_up r; put_stored_def s (put_all_stored r l); stored_there r l
let rec (stored_back @ total) (n : t) (l : word list) : {u : unit | match take_stored n l with Some g -> l === put_all_stored g.stored_ g.behind_stored && n = many_stored g.stored_ | None -> true} =
  take_stored_def n l;
  match take_stored n l with
  | None -> ()
  | Some g -> many_stored_def g.stored_; put_all_stored_def g.stored_ g.behind_stored; (match g.stored_ with [] -> () | s :: r -> put_stored_def s (put_all_stored r g.behind_stored));
    if n = 0Z then () else (match l with Word _ :: Word (Some _) :: r -> stored_back (n - 1Z) r | _ -> ())
let rec (centres_there @ total) (n : one_centre list) (l : word list) : {u : unit | take_centres (many_centres n) (put_centres n l) === Some { centres_ = n; behind_centres = l }} =
  many_centres_def n; put_centres_def n l; take_centres_def (many_centres n) (put_centres n l);
  match n with [] -> () | c :: r -> centres_up r; put_centre_def c (put_centres r l); stored_there c.numbers (put_centres r l); centres_there r l
let rec (centres_back @ total) (n : t) (l : word list) : {u : unit | match take_centres n l with Some g -> l === put_centres g.centres_ g.behind_centres && n = many_centres g.centres_ | None -> true} =
  take_centres_def n l;
  match take_centres n l with
  | None -> ()
  | Some g -> many_centres_def g.centres_; put_centres_def g.centres_ g.behind_centres;
    if n <= 0Z then () else
      (match l with
        | Word (Some _) :: Word (Some k) :: r -> stored_back k r; (match take_stored k r with Some s -> centres_back (n - 1Z) s.behind_stored; (match g.centres_ with [] -> () | c :: m -> put_centre_def c (put_centres m g.behind_centres)) | None -> ())
        | _ -> ())
[@@decreases if n <= 0Z then 0Z else n]

let[@def] bare (q : crop) : crop = { q with sensors = []; shots = []; seens = []; centres = []; leave = [] }
let (parts_there @ total) (q : crop) : {u : unit | parts_in (bare q) (put_parts q) === Some q} =
  let b = bare q in bare_def q; put_parts_def q; parts_in_def b (put_parts q); let l5 = Word (Some (many_numbers q.leave)) :: put_numbers q.leave [] in let l4 = Word (Some (many_centres q.centres)) :: put_centres q.centres l5 in
  let l3 = Word (Some (In_fits.Asked_spec.many_seens q.seens)) :: In_fits.Asked_spec.put_seens q.seens l4 in let l2 = Word (Some (many_shots q.shots)) :: put_shots q.shots l3 in
  sensors_there q.sensors l2; shots_there q.shots l3; In_fits.Reading_laws.seens_there q.seens l4; last_lists_def { b with sensors = q.sensors; shots = q.shots; seens = q.seens } l4; centres_there q.centres l5; numbers_there q.leave []
let (last_back @ total) (q : crop) (l : word list) : {u : unit | match last_lists q l with
    | Some c -> l === Word (Some (many_centres c.centres)) :: put_centres c.centres (Word (Some (many_numbers c.leave)) :: put_numbers c.leave []) && c === { q with centres = c.centres; leave = c.leave } | None -> true} =
  last_lists_def q l; match l with Word (Some j) :: r -> centres_back j r; (match take_centres j r with Some c -> (match c.behind_centres with Word (Some i) :: r -> numbers_back i r | _ -> ()) | None -> ()) | _ -> ()
let (parts_back @ total) (q : crop) (l : word list) : {u : unit | match parts_in q l with Some c -> l === put_parts c && c === { q with sensors = c.sensors; shots = c.shots; seens = c.seens; centres = c.centres; leave = c.leave } | None -> true} =
  parts_in_def q l; (match parts_in q l with None -> () | Some c -> put_parts_def c);
  match l with
  | Word (Some n) :: r -> sensors_back n r;
    (match take_sensors n r with
      | Some g ->
        (match g.behind_sensors with
          | Word (Some m) :: r -> shots_back m r;
            (match take_shots m r with
              | Some h ->
                (match h.behind_shots with
                  | Word (Some k) :: r -> In_fits.Reading_laws.seens_back k r;
                    (match In_fits.Asked_spec.take_seens k r with Some s -> last_back { q with sensors = g.sensors_; shots = h.shots_; seens = s.In_fits.Asked_spec.seens_ } s.In_fits.Asked_spec.behind_seens | None -> ())
                  | _ -> ())
              | None -> ())
          | _ -> ())
      | None -> ())
  | _ -> ()
let (crop_is_read @ total) (q : crop) : {u : unit | crop_in (crop_words q) === Some q} =
  let l = crop_words q in crop_words_def q; crop_in_def l; flag_is q.cut; flag_is q.worst; flag_is (not q.strict); flag_is q.zeroed; flag_is q.both_sides; bare_def q; parts_there q
let (crop_line_is_written @ total) (l : word list) : {u : unit | match crop_in l with Some q -> l === crop_words q | None -> true} =
  crop_in_def l;
  match crop_in l with
  | None -> ()
  | Some q -> crop_words_def q; (match l with
    | Word (Some first) :: Word (Some last) :: Word (Some step) :: Word (Some length) :: x :: Word (Some ahead) :: Word (Some behind) :: w :: Word (Some fit_to) :: Word (Some pairs) :: u :: z
      :: Word (Some a) :: Word (Some b) :: Word (Some mark) :: Word (Some reach) :: s :: Word (Some least) :: Word (Some c) :: Word (Some d) :: r ->
      flag_back x; flag_back w; flag_back u; flag_back z; flag_back s;
      (match flag_in x, flag_in w, flag_in u, flag_in z, flag_in s with
        | Some cut, Some worst, Some use, Some zeroed, Some both_sides ->
          parts_back { first; last; step; length; cut; ahead; behind; worst; fit_to; pairs; strict = not use; zeroed; by = { Frac_spec.a; b }; mark; reach; both_sides; least; far_by = { Frac_spec.a = c; b = d }; sensors = []; shots = []; seens = []; centres = []; leave = [] } r
        | _ -> ())
    | _ -> ())
