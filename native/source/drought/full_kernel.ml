(* The way from the maps, the images and the rain to the figures. [run] is the contract. *)
open Full_spec
open Full_laws
module K = Cells_kernel

(* {1 The cropland}  Worked out once for all watersheds. *)

type stage = Stop of refusal | Ready of C.figures

let[@def] is_stage (g : region) (s : stage) =
  match s with
  | Stop Fractions -> not (all_binary g.covers 8)
  | Stop Other_start -> not (starts g)
  | Stop (No_cropland c) -> not (C.satisfies (maps_of g) c)
  | Stop _ -> false
  | Ready f -> all_binary g.covers 8 && starts g && C.right (maps_of g) (Pixels f)

let prepare (g : region) : {s : stage | is_stage g s} =
  if not (all_binary g.covers 8) then begin let s = Stop Fractions in ghost_ (is_stage_def g s); s end
  else if not (starts g) then begin let s = Stop Other_start in ghost_ (is_stage_def g s); s end
  else begin
    let i = maps_of g in
    match Cropland_kernel.run i (Cropland_kernel.room i) with
    | Refused c -> let s = Stop (No_cropland c) in ghost_ (C.right_def i (Refused c); is_stage_def g s); s
    | Pixels f -> let s = Ready f in ghost_ (is_stage_def g s); s
  end

(* {1 The pixels of the watershed} *)

let rec (row_of @ total) (s : Cells_spec.site) (region : Cells_spec.Outline_spec.region)
    (w : {w : Areas.Outline_answer.window | Areas.Outline_answer.window_right s.grid region w}) (r : int) (c : {c : int | 0 <= c})
    (rest : int list) : {l : int list | l === spots_row s region r c rest} =
  ghost_ (spots_row_def s region r c rest);
  if c < s.images.across then begin
    let y = s.images.row + r in let x = s.images.col + c in
    ghost_ (Areas.Outline_window.exact s.grid region w y x);
    let next = row_of s region w r (c + 1) rest in
    if Areas.Outline_answer.has w y x then Cells_spec.place s.images r c :: next else next
  end else rest
[@@decreases let c : int = c in if c < s.images.across then s.images.across - c else 0]

let rec (rows_of @ total) (s : Cells_spec.site) (region : Cells_spec.Outline_spec.region)
    (w : {w : Areas.Outline_answer.window | Areas.Outline_answer.window_right s.grid region w}) (r : {r : int | 0 <= r}) :
    {l : int list | l === spots_from s region r} =
  ghost_ (spots_from_def s region r);
  if r < s.images.down then row_of s region w r 0 (rows_of s region w (r + 1)) else []
[@@decreases let r : int = r in if r < s.images.down then s.images.down - r else 0]

(* The first place with data in fewer than eight years. *)
let rec (gap @ total) (seen : int iarray) (l : int list) :
    {o : int option | match o with None -> all_seen seen l
      | Some k -> has l k && not (Values.item seen k = 8) && lacking seen l = k} =
  ghost_ (all_seen_def seen l; lacking_def seen l);
  match l with
  | [] -> None
  | k :: rest ->
    if Values.get seen k = 8 then begin
      match gap seen rest with None -> None | Some q -> ghost_ (has_def l q); Some q
    end else begin ghost_ (has_def l k); Some k end

let rec (least @ total) (known : int iarray) (l : {l : int list | not (l === [])}) : {n : int | is_least known l n} =
  match l with
  | [] -> 0
  | k :: rest ->
    let v = Values.get known k in
    (match rest with
     | [] -> ghost_ (is_least_def known l v; none_below_def known l v; one_has_def known l v; none_below_def known rest v); v
     | _ :: _ ->
       let m = least known rest in let n : {n : int | n = (if v < m then v else m)} = if v < m then v else m in
       ghost_ (is_least_def known rest m; is_least_def known l n; none_below_def known l n; one_has_def known l n;
         let rec lower (q : {q : int list | none_below known q m}) : {u : unit | none_below known q n} =
           none_below_def known q m; none_below_def known q n; match q with [] -> () | _ :: q -> lower q in
         lower rest); n)

(* {1 Certain classes} *)

let rec (bools_same @ total) (a : bool list) : {u : unit | same_bools a a} =
  same_bools_def a a; match a with [] -> () | _ :: a -> bools_same a
let rec (marks_of @ total) (ds : Season_join.drought list) : {ms : Certain.marks list | all_marked ds ms} =
  match ds with
  | [] -> let ms = [] in ghost_ (all_marked_def ds ms); ms
  | d :: rest ->
    let m = Certain.find d.season in let l = marks_of rest in let ms = m :: l in
    ghost_ (all_marked_def ds ms; same_marks_def m m; bools_same m.windows; bools_same m.weeks); ms
let (certain @ total) (f : S.figures) : {ms : Certain.marks list | marked f ms} =
  match f.dry with
  | Some d -> let ms = marks_of d.drought in ghost_ (marked_def f ms); ms
  | None -> let ms = [] in ghost_ (marked_def f ms); ms

(* {1 One watershed} *)

(* Library code fills the array, and then it is looked at. *)
let blank (g : region) : {l : W.season iarray | are_seasons g l && undated l (Iarray.length l)} =
  let l = (Iarray.init : int -> local_ (int -> W.season) -> W.season iarray) (S.years_of g.covers) (fun j -> { year = 2017 + j;
      onset = -1 }) in
  if are_seasons g l && undated l (Iarray.length l) then l else failwith "an array was not filled with the seasons"

let no_numbers : C.figures = { cropland = [: :]; seen = [: :]; known = [: :] }

let one (g : region) (stage : {s : stage | is_stage g s}) (p : place) : {z : result | right g p z} =
  match stage with
  | Stop f ->
    let z = { pixels = no_numbers; seasons = [: :]; cells = [: :]; answer = Refused f } in
    ghost_ (is_stage_def g stage; right_def g p z; refusal_right_def g p z f; beside_def g p z f; reason_def g p z f); z
  | Ready pixels ->
    ghost_ (is_stage_def g stage);
    let old = blank g in let none : {a : int iarray | Iarray.length a = 0} = [: :] in
    let w = sky_of g p pixels.cropland old in
    let refused (cells : int iarray) (seasons : W.season iarray)
        (f : {f : refusal | refusal_right g p { pixels; seasons; cells; answer = Refused f } f}) : {z : result | right g p z} =
      let z = { pixels; seasons; cells; answer = Refused f } in ghost_ (right_def g p z); z in
    let weather (c : {c : W.condition | not (W.satisfies w c)}) : {z : result | right g p z} =
      ghost_ (let z = { pixels; seasons = old; cells = none; answer = Refused (No_weather c) } in
                refusal_right_def g p z (No_weather c); beside_def g p z (No_weather c);
                reason_def g p z (No_weather c); question_def g p z; cells_right_def g p z);
      refused none old (No_weather c) in
    match Weather_kernel.fault w with
    | Some c -> weather c
    | None ->
      ghost_ (Weather_kernel.sound_def w; W.satisfies_def w Years; W.satisfies_def w Place; W.satisfies_def w Reach;
        W.satisfies_def w Pixels; W.satisfies_def w Cells; W.count_def w.seasons; sky_of_def g p pixels.cropland old;
            are_seasons_def g old);
      let s : K.good_site = w.site in
      let region = Cells_spec.flat_region s.degree s.region in let window = K.window_of s in
      let every : {l : int list | l === Cells_spec.listed s Every} = ghost_ (Cells_spec.listed_def s Every);
          K.rows_of s region window Every 0 in
      if not (Bigint.( <= ) 1Z (W.length every) && Bigint.( <= ) (W.length every) 100_000Z) then weather Pixels
      else if not (W.none_missing every) then weather Cells
      else begin
        let here : {l : int list | l === spots s} = ghost_ (spots_def s); rows_of s region window 0 in
        match gap pixels.seen here with
        | Some k ->
          ghost_ (let z = { pixels; seasons = old; cells = none; answer = Refused (Not_seen k) } in
                refusal_right_def g p z (Not_seen k); beside_def g p z (Not_seen k);
                reason_def g p z (Not_seen k); question_def g p z; cells_right_def g p z);
          refused none old (Not_seen k)
        | None ->
          let cells = K.array_of every in
          let o : {o : O.input | o === H.question w cells g.days} = H.question w cells g.days in
          ghost_ (same_question g p pixels.cropland old old cells (Iarray.length old));
          match Onset_kernel.onset o with
          | Refused c ->
            ghost_ (O.right_def o (Refused c); let z = { pixels; seasons = old; cells; answer = Refused (No_onset c) } in
                refusal_right_def g p z (No_onset c); beside_def g p z (No_onset c);
                reason_def g p z (No_onset c); question_def g p z; cells_right_def g p z);
            refused cells old (No_onset c)
          | Onsets onsets ->
            ghost_ (O.right_def o (Onsets onsets));
            let l = H.dates w o onsets in
            ghost_ (let n = Iarray.length old in with_weeks old o l n n; are_seasons_def g l;
                same_question g p pixels.cropland old l cells n);
            let v = sky_of g p pixels.cropland l in
            ghost_ (sky_of_def g p pixels.cropland l);
            if not (H.same_rain v o (O.year_count o)) then begin
              ghost_ (let z = { pixels; seasons = l; cells; answer = Refused Other_rain } in
                refusal_right_def g p z Other_rain; beside_def g p z Other_rain;
                reason_def g p z Other_rain; question_def g p z; cells_right_def g p z);
              refused cells l Other_rain
            end else begin
              let j = joined_of g p pixels.cropland l in
              ghost_ (same_sky g p pixels.cropland l; joined_of_def g p pixels.cropland l; files_of_def g p);
              let a = J.run j in
              ghost_ (J.is_answer_def j a);
              match a with
              | No_weather c ->
                ghost_ (let z = { pixels; seasons = l; cells; answer = Refused (No_weather c) } in
                refusal_right_def g p z (No_weather c); beside_def g p z (No_weather c);
                reason_def g p z (No_weather c); question_def g p z; cells_right_def g p z);
                refused cells l (No_weather c)
              | Other_name ->
                ghost_ (no_name g p; let z = { pixels; seasons = l; cells; answer = Refused (No_files (Not Names)) } in
                refusal_right_def g p z (No_files (Not Names)); beside_def g p z (No_files (Not Names));
                reason_def g p z (No_files (Not Names)); question_def g p z; cells_right_def g p z);
                refused cells l (No_files (Not Names))
              | Other_years ->
                let _never : {u : unit | false} = ghost_ (years_agree g p pixels.cropland l) in refused cells l Other_rain
              | Not_ready f ->
                ghost_ (let z = { pixels; seasons = l; cells; answer = Refused (No_files f) } in
                refusal_right_def g p z (No_files f); beside_def g p z (No_files f);
                reason_def g p z (No_files f); question_def g p z; cells_right_def g p z);
                refused cells l (No_files f)
              | Answer (_, x, Refused f) ->
                ghost_ (weather_apart g p pixels.cropland l x f; G.right_def (J.files_of j x) (Refused f);
                  let z = { pixels; seasons = l; cells; answer = Refused (No_files f) } in
                refusal_right_def g p z (No_files f); beside_def g p z (No_files f);
                reason_def g p z (No_files f); question_def g p z; cells_right_def g p z);
                refused cells l (No_files f)
              | Answer (lists, x, Figures figures) ->
                ghost_ (as_many s; W.length_def here);
                let f = { lists; least_known = least pixels.known here; onsets; weather = x; figures; certain = certain figures } in
                let z = { pixels; seasons = l; cells; answer = Figures f } in
                ghost_ (right_def g p z; figures_right_def g p z f; question_def g p z; cells_right_def g p z);
                z
            end
      end

(* {1 The whole way}  [run g] works out the cropland, and the function it gives can be asked for one watershed after the other. *)

let run (g : region) : (p : place) -> {z : result | right g p z} = let stage = prepare g in fun (p : place) -> one g stage p
