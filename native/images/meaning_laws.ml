(* The two questions of section 6b are those of sections 2, 3, 5 and 6 put together: their answers can be had by asking those questions one after the other. And
   the order of the images changes nothing, and a cell with one pixel is that pixel. *)
open Bigint
open Word_spec
open Cell_spec
open Window_spec
open Figure_spec
open Month_spec
open Figures_spec
open Months_spec

(* What the program answers to a line, without the 0 in front. *)
let[@def] ask (l : word list) : t option list = behind_first (Question_spec.reply l)

(* {1 The value of an image} *)

(* The question of section 6 about one image. *)
let[@def] value_line (m : making) (x : shot) : word list =
  if m.step_ = 1Z then [ Word (Some 6Z); Word (Some m.c_); Word x.one_; Word x.two_ ] else if m.step_ = 2Z then [ Word (Some 7Z); Word x.one_; Word x.two_ ] else [ Word (Some 8Z); Word (Some m.c_); Word (Some m.d_); Word x.one_ ]
let[@def] value_asked (m : making) (x : shot) : t option = if m.step_ = 0Z then x.one_ else match ask (value_line m x) with [ v ] -> v | _ -> None
let (value_is_asked @ total) (m : {m : making | is_making m && ends_fine m}) (x : {x : shot | let most = largest_stored m in Value_spec.is_up_to most x.one_ && Value_spec.is_up_to most x.two_}) : {u : unit | value_asked m x === made m x.one_ x.two_} =
  let l = value_line m x in value_line_def m x; value_asked_def m x; made_def m x.one_ x.two_; is_making_def m; ends_fine_def m; largest_stored_def m; ask_def l; Question_spec.reply_def l; behind_first_def (Question_spec.reply l);
  if m.step_ = 1Z then Value_spec.difference_reply_def l else if m.step_ = 2Z then Value_spec.speed_reply_def l else if m.step_ = 3Z then Value_spec.valid_reply_def l else ()

(* {1 The values of a window} *)

let[@def] rec images_with (m : making) (l : shot list) : image list = match l with [] -> [] | x :: rest -> { time = x.at; value = value_asked m x } :: images_with m rest
(* Of values that stand in twos the second of each. *)
let[@def] rec seconds (a : t option list) : t option list = match a with _ :: later -> (match later with v :: rest -> v :: seconds rest | [] -> []) | [] -> []
(* The question of section 2 about the images of the window, each with its value. *)
let[@def] values_asked (m : making) (zone : t) (w : window) (l : shot list) : t option list = seconds (behind_first (ask (Heart_laws.images_line w.from w.behind zone (images_with m l))))
let rec (images_there @ total) (m : {m : making | is_making m && ends_fine m}) (zone : t) (w : window) (l : {l : shot list | times_fine l && stored_fine (largest_stored m) l}) :
    {u : unit | let i = images_with m l in many i = shots_many l && are_times i && seconds (images_put (inside zone w i)) === made_in m zone w l} =
  let i = images_with m l in images_with_def m l; many_def i; shots_many_def l; times_fine_def l; stored_fine_def (largest_stored m) l; are_times_def i; inside_def zone w i; made_in_def m zone w l; let f = inside zone w i in images_put_def f; seconds_def (images_put f);
  match l with
  | [] -> ()
  | x :: rest -> value_is_asked m x; images_there m zone w rest; let y = { time = x.at; value = value_asked m x } in let g = inside zone w (images_with m rest) in images_put_def (y :: g); seconds_def (images_put (y :: g))
let (values_are_asked @ total) (m : {m : making | is_making m && ends_fine m}) (zone : {z : t | is_zone z}) (w : {w : window | is_window w}) (l : {l : shot list | times_fine l && stored_fine (largest_stored m) l && shots_many l <= 100_000Z}) :
    {u : unit | values_asked m zone w l === made_in m zone w l} =
  let i = images_with m l in values_asked_def m zone w l; images_there m zone w l; Heart_laws.images_line_def w.from w.behind zone i; let q = Heart_laws.images_line w.from w.behind zone i in ask_def q; Question_spec.reply_def q; images_reply_def q; Heart_laws.words_back i;
  let found = inside zone w i in let a = Some (many found) :: images_put found in behind_first_def (Some 0Z :: a); behind_first_def a

(* {1 The figures} *)

(* The question of section 3 with those values. *)
let[@def] figure_asked (q : choice) (m : making) (zone : t) (w : window) (l : shot list) : t option list = ask (line_for q (values_asked m zone w l))
let[@def] rec each_asked (q : choice) (m : making) (zone : t) (l : shot list) (days : t option list) : t option list =
  match days with Some from :: Some behind :: more -> joined (figure_asked q m zone { from; behind } l) (each_asked q m zone l more) | _ -> []
(* The question of section 2 about the windows, then one of section 3 for the other window, if there is one, and then one for each window. *)
let[@def] windows_line (l : word list) : word list =
  match first_of l with
  | Some g -> [ Word (Some 1Z); Word (Some g.way_); Word (Some g.p_); Word (Some g.q_); Word (Some g.r_); Word (Some g.s_); Word (Some g.end_); Word (Some g.zone_) ]
  | None -> []
let[@def] figures_asked (l : word list) (q : drawn) (shots : shot list) : t option list =
  let windows = ask (windows_line l) in let days = behind_first windows in let zone = q.zone_of in let m = q.making in
  Some 0Z :: joined windows (if is_other q then (let a = figure_asked q.up m zone q.frame shots in joined a (each_asked (above_other q.asked_ a) m zone shots days)) else each_asked q.asked_ m zone shots days)
let[@def] fine_shots (m : making) (l : shot list) : bool = is_making m && ends_fine m && times_fine l && stored_fine (largest_stored m) l && shots_many l <= 100_000Z
let (figure_is_asked @ total) (q : choice) (m : making) (zone : {z : t | is_zone z}) (w : {w : window | is_window w}) (l : {l : shot list | fine_shots m l}) : {u : unit | figure_asked q m zone w l === figure_for q (made_in m zone w l)} =
  fine_shots_def m l; figure_asked_def q m zone w l; values_are_asked m zone w l; let v = made_in m zone w l in let x = line_for q v in line_for_def q v; ask_def x; Question_spec.reply_def x; figure_for_def q v
let rec (each_is_asked @ total) (q : choice) (m : making) (zone : {z : t | is_zone z}) (l : {l : shot list | fine_shots m l}) (ws : {ws : window list | Together_laws.are_windows ws}) : {u : unit | each_asked q m zone l (days_of ws) === figures_for q m zone l ws} =
  Together_laws.are_windows_def ws; days_of_def ws; each_asked_def q m zone l (days_of ws); figures_for_def q m zone l ws; match ws with [] -> () | w :: rest -> figure_is_asked q m zone w l; each_is_asked q m zone l rest
(* The windows of a question that is not refused. *)
let (windows_are_asked @ total) (way : t) (p : t) (q : t) (r : t) (s : t) (how : t) (zone : {z : t | is_zone z}) (x : {x : ways | way_of way p q r s how === Some x && not (bad_ways x) && not (bad_number x)}) :
    {u : unit | let ws = windows_of x in Together_laws.are_windows ws && ask [ Word (Some 1Z); Word (Some way); Word (Some p); Word (Some q); Word (Some r); Word (Some s); Word (Some how); Word (Some zone) ] === Some (amount_of ws) :: days_of ws} =
  let l = [ Word (Some 1Z); Word (Some way); Word (Some p); Word (Some q); Word (Some r); Word (Some s); Word (Some how); Word (Some zone) ] in Figures_laws.windows_words_def way p q r s how zone; Figures_laws.windows_places way p q r s how zone; Window_laws.same_ways_def l x; way_of_def way p q r s how;
  from_to_def 0Z how 2Z; Together_laws.ways_are_windows l x; ask_def l; Question_spec.reply_def l; windows_reply_def l; let ws = windows_of x in behind_first_def (Some 0Z :: Some (amount_of ws) :: days_of ws)
(* Section 6b, figures: what is given out for a line is what the questions of sections 2, 3 and 6 give, asked one after the other. *)
let (figures_put_together @ total) (l : {l : word list | match l with Word (Some k) :: _ -> k = 10Z | _ -> false}) (r : {r : drawn_reading | drawn_read l === Some r && drawn_refusal r.drawn r.shots = 0Z}) : {u : unit | Question_spec.reply l === figures_asked l r.drawn r.shots} =
  let q = r.drawn in let shots = r.shots in Question_spec.reply_def l; drawn_reply_def l; drawn_read_def l; drawn_refusal_def q shots; figures_asked_def l q shots; windows_line_def l; is_drawn_def q; fine_shots_def q.making shots; drawn_figures_def q shots; is_other_def q;
  match first_of l with
  | None -> ()
  | Some g ->
    (match way_of g.way_ g.p_ g.q_ g.r_ g.s_ g.end_, second_of g.later with
     | Some x, Some h ->
       (match third_of h.later_two with
        | Some o ->
          (match fourth_of o.later_three with
           | Some e ->
             drawn_of_def g x h o e; windows_are_asked g.way_ g.p_ g.q_ g.r_ g.s_ g.end_ g.zone_ x; let ws = windows_of x in let days = days_of ws in let c = Some (amount_of ws) :: days in behind_first_def c; joined_def c (drawn_figures q shots);
             let zone = q.zone_of in let m = q.making in
             if is_other q then begin figure_is_asked q.up m zone q.frame shots; let a = figure_for q.up (made_in m zone q.frame shots) in each_is_asked (above_other q.asked_ a) m zone shots ws end else each_is_asked q.asked_ m zone shots ws
           | None -> ())
        | None -> ())
     | _ -> ())

(* {1 The months of the pixels} *)

let[@def] rec sum_words (l : sum list) : word list = match l with [] -> [] | x :: rest -> Word (Some x.first_) :: Word x.value_ :: Word (Some x.span) :: sum_words rest
let rec (sums_back @ total) (l : sum list) : {u : unit | are_sums (sum_words l) && sums_of (sum_words l) === l} = let w = sum_words l in sum_words_def l; are_sums_def w; sums_of_def w; match l with [] -> () | _ :: rest -> sums_back rest
(* The question of section 5 about the images of one pixel in the window from [from] to [behind]. *)
let[@def] month_line (g : month_group) (w : window) (l : sum list) : word list =
  Word (Some 5Z) :: Word (Some 0Z) :: Word (Some w.from) :: Word (Some w.behind) :: Word (Some g.by_) :: Word (Some g.what_by) :: Word (Some g.least_) :: Word (Some g.a_month) :: Word (Some g.b_month) :: Word (Some (sums_many l)) :: sum_words l
let[@def] rec pixels_asked (g : month_group) (w : window) (l : pixel list) (r : t option list) : t option list = match l with [] -> r | x :: rest -> joined (ask (month_line g w x.sums)) (pixels_asked g w rest r)
(* For each window the four values of the cell and then the answers of the pixels. *)
let[@def] rec cells_asked (q : cell_asked) (l : pixel list) (days : t option list) : t option list =
  match days with
  | Some from :: Some behind :: more -> let w = { from; behind } in joined (cell_values q.cell_in (gathered_in q.month_in w l)) (pixels_asked q.month_in w l (cells_asked q l more))
  | _ -> []
let[@def] zoneless (l : word list) : word list =
  match ways_first l with
  | Some g -> [ Word (Some 1Z); Word (Some g.way_); Word (Some g.p_); Word (Some g.q_); Word (Some g.r_); Word (Some g.s_); Word (Some g.end_); Word (Some 0Z) ]
  | None -> []
let[@def] months_asked (l : word list) (q : cell_asked) (p : pixel list) : t option list = let windows = ask (zoneless l) in Some 0Z :: joined windows (cells_asked q p (behind_first windows))
let[@def] fine_group (g : month_group) : bool = is_month_group g && from_to 1Z g.least_ 366Z && is_factor g.a_month && is_factor g.b_month
(* What the images of each pixel are when nothing is refused. *)
let[@def] rec fine_pixels (l : pixel list) : bool = match l with [] -> true | x :: rest -> sums_many x.sums <= 1_000Z && sums_fine x.sums && sums_within x.sums && fine_pixels rest
let rec (pixels_are_fine @ total) (x : validity) (l : word list) (o : t) (m : t) (n : {n : t | 0Z <= n && n <= 1_000Z && dates_fine (Months_laws.dates_at l 19Z n) && pixels_fine (Months_laws.pixels_there x l o m n)}) : {u : unit | fine_pixels (Months_laws.pixels_there x l o m n)} =
  let p = Months_laws.pixels_there x l o m n in Months_laws.pixels_there_def x l o m n; pixels_fine_def p; fine_pixels_def p; if m <= 0Z then () else begin Together_laws.sums_there x l 19Z (o + 1Z) n; pixels_are_fine x l (o + 1Z + n) (m - 1Z) n end
[@@decreases if m < 0Z then 0Z else m]
let (month_is_asked @ total) (g : {g : month_group | fine_group g}) (w : {w : window | is_window w}) (l : {l : sum list | sums_many l <= 1_000Z && sums_fine l && sums_within l}) : {u : unit | ask (month_line g w l) === month_answer (asked_of g w) l} =
  let x = month_line g w l in month_line_def g w l; ask_def x; Question_spec.reply_def x; month_reply_def x; sums_back l; fine_group_def g; is_month_group_def g; is_choice_def 0Z; from_to_def 0Z 0Z 1Z; month_ways_def 0Z w.from w.behind; asked_of_def g w; let q = asked_of g w in month_refusal_def q l; bad_ways_def (One w);
  behind_first_def (Some 0Z :: month_answer q l)
let rec (pixels_are_asked @ total) (g : {g : month_group | fine_group g}) (w : {w : window | is_window w}) (l : {l : pixel list | fine_pixels l}) (r : t option list) : {u : unit | pixels_asked g w l r === each_pixel g w l r} =
  pixels_asked_def g w l r; each_pixel_def g w l r; fine_pixels_def l;
  match l with
  | [] -> ()
  | x :: rest ->
    month_is_asked g w x.sums; pixels_are_asked g w rest r; let q = asked_of g w in month_answer_def q x.sums; let later = each_pixel g w rest r in
    (match month_answer q x.sums with [ v; why; n; days ] -> joined_def [ v; why; n; days ] later; joined_def [ why; n; days ] later; joined_def [ n; days ] later; joined_def [ days ] later; joined_def [] later | _ -> ())
let rec (cells_are_asked @ total) (q : {q : cell_asked | fine_group q.month_in}) (l : {l : pixel list | fine_pixels l}) (ws : {ws : window list | Together_laws.are_windows ws}) : {u : unit | cells_asked q l (days_of ws) === cells_for q l ws} =
  Together_laws.are_windows_def ws; days_of_def ws; cells_asked_def q l (days_of ws); cells_for_def q l ws;
  match ws with
  | [] -> ()
  | w :: rest ->
    cells_are_asked q l rest; pixels_are_asked q.month_in w l (cells_for q l rest); let e = gathered_in q.month_in w l in cell_values_def q.cell_in e; let later = each_pixel q.month_in w l (cells_for q l rest) in
    (match cell_values q.cell_in e with [ v; why; n; k ] -> joined_def [ v; why; n; k ] later; joined_def [ why; n; k ] later; joined_def [ n; k ] later; joined_def [ k ] later; joined_def [] later | _ -> ())
(* Section 6b, months: but for the four values of the cell, what is given out for a line is what the questions of sections 2 and 5 give, asked one after the other. *)
let (months_put_together @ total) (l : {l : word list | match l with Word (Some k) :: _ -> k = 11Z | _ -> false}) (r : {r : cell_reading | cell_read l === Some r && cell_refusal r.cell_asked r.days_in r.pixels = 0Z}) : {u : unit | Question_spec.reply l === months_asked l r.cell_asked r.pixels} =
  let q = r.cell_asked in let p = r.pixels in Question_spec.reply_def l; cell_reply_def l; cell_read_def l; cell_refusal_def q r.days_in p; months_asked_def l q p; zoneless_def l; fine_group_def q.month_in; is_zone_def 0Z; from_to_def (-720Z) 0Z 840Z;
  Months_laws.cell_read_is l; Months_laws.all_pixels_def l; Months_laws.cell_asked_at_def l; pixels_are_fine (Months_laws.validity_at l) l (Months_plain.pixels_at l) (Plain.number_at l 17Z) (Plain.number_at l 18Z);
  match ways_first l with
  | None -> ()
  | Some g ->
    (match way_of g.way_ g.p_ g.q_ g.r_ g.s_ g.end_ with
     | Some x -> windows_are_asked g.way_ g.p_ g.q_ g.r_ g.s_ g.end_ 0Z x; let ws = windows_of x in let days = days_of ws in let c = Some (amount_of ws) :: days in behind_first_def c; joined_def c (cells_for q p ws); cells_are_asked q p ws
     | None -> ())
(* The value of a pixel in an image is that of section 6. *)
let (taken_is_asked @ total) (low : t) (high : {h : t | low <= h}) (v : t option) :
    {u : unit | not (from_to (-1_000_000_000Z) low 1_000_000_000Z && from_to (-1_000_000_000Z) high 1_000_000_000Z && Value_spec.is_up_to 1_000_000_000Z v) || ask [ Word (Some 8Z); Word (Some low); Word (Some high); Word v ] === [ taken_as { looked_at = true; low; high } v ]} =
  let l = [ Word (Some 8Z); Word (Some low); Word (Some high); Word v ] in ask_def l; Question_spec.reply_def l; Value_spec.valid_reply_def l; taken_as_def { looked_at = true; low; high } v; behind_first_def (Question_spec.reply l)

(* {1 A cell with one pixel} *)

let rec (number_up @ total) (by : t) (w : window) (l : sum list) : {u : unit | 0Z <= (found_in by w l).number_} =
  found_in_def by w l; match l with [] -> () | _ :: rest -> number_up by w rest
let (same_scaled @ total) (h : t) (over : t) (a : t) (under : t) (b : t) : {u : unit | h * over * a * (under * b) = over * a * (under * (h * b))} =
  let k = under * b in let m = over * a in let _ : {u : unit | h * over * a = h * m} = Together_laws.grouped h over a in let _ : {u : unit | h * m = m * h} = () in
  let _ : {u : unit | under * (h * b) = h * k} = Together_laws.turned h under b in let _ : {u : unit | m * (h * k) = m * h * k} = Together_laws.grouped m h k in ()
(* With both scales alike the figure of the cell is that of its only pixel, whatever the weight. *)
let (one_pixel @ total) (g : {g : month_group | 1Z <= g.least_ && 1Z <= g.b_month}) (c : {c : cell_group | c.a_cell = g.a_month && c.b_cell = g.b_month}) (w : window) (x : {x : pixel | 1Z <= x.weight_}) :
    {u : unit | match cell_values c (gathered_in g w [ x ]), month_answer (asked_of g w) x.sums with
      | [ v; Some why; Some n; Some k ], [ v'; Some why'; _; _ ] -> v === v' && (if why' = 0Z then why = 0Z && n = 1Z && k = x.weight_ else why = 1Z && n = 0Z)
      | _ -> false} =
  let r = gathered_in g w [ x ] in gathered_in_def g w [ x ]; gathered_in_def g w []; cell_values_def c r; let q = asked_of g w in asked_of_def g w; month_answer_def q x.sums; window_in_def q.ways; windows_of_def (One w); let f = found_in g.by_ w x.sums in number_up g.by_ w x.sums;
  month_reason_def g.by_ g.least_ f;
  if month_reason g.by_ g.least_ f <> 0Z then ()
  else begin
    let e = month_figure g.by_ g.what_by f in month_figure_def g.by_ g.what_by f; let h = x.weight_ in let a = g.a_month in let b = g.b_month in scaled_def a b e; let z = { over_ = 0Z; under = 1Z } in let p = { over_ = h * e.over_; under = e.under } in plus_def p z;
    let _ : {u : unit | let s = plus p z in s.over_ = h * e.over_ && s.under = e.under} = () in
    Quotient_laws.product_up h b; Quotient_laws.product_up e.under (h * b); Quotient_laws.product_up e.under b; let top = h * e.over_ * a in let low = e.under * (h * b) in
    let _ : {u : unit | top * (e.under * b) = e.over_ * a * low} = same_scaled h e.over_ a e.under b in
    let v = nearest top low in Place_laws.nearest_is top low; Quotient_laws.same_worth top low (e.over_ * a) (e.under * b) v; Place_laws.nearest_is (e.over_ * a) (e.under * b); Place_laws.nearest_one (e.over_ * a) (e.under * b) v (nearest (e.over_ * a) (e.under * b)) end

(* {1 The order of the images}  Two neighbours change places at place [i], and then at each place of a list. *)

let[@def] rec swap_shots (l : shot list) (i : t) : shot list = match l with x :: later -> (match later with y :: rest -> if i <= 0Z then y :: x :: rest else x :: swap_shots later (i - 1Z) | [] -> l) | [] -> l
let[@def] rec swaps_shots (l : shot list) (places : t list) : shot list = match places with [] -> l | i :: more -> swaps_shots (swap_shots l i) more
(* What the refusals look at. *)
let[@def] same_checks (most : t) (zone : t) (w : window) (l : shot list) (m : shot list) : bool @ ghost =
  ghost_ (shots_many l = shots_many m && times_fine l === times_fine m && stored_fine most l === stored_fine most m && shots_in zone w l = shots_in zone w m)
let rec (swap_checks @ total) (most : t) (zone : t) (w : window) (l : shot list) (i : t) : {u : unit | same_checks most zone w (swap_shots l i) l} =
  let m = swap_shots l i in swap_shots_def l i; same_checks_def most zone w m l;
  match l with
  | x :: later ->
    shots_many_def l; times_fine_def l; stored_fine_def most l; shots_in_def zone w l; shots_many_def m; times_fine_def m; stored_fine_def most m; shots_in_def zone w m;
    (match later with
     | _ :: rest ->
       shots_many_def later; times_fine_def later; stored_fine_def most later; shots_in_def zone w later;
       if i <= 0Z then begin let o = x :: rest in shots_many_def o; times_fine_def o; stored_fine_def most o; shots_in_def zone w o end
       else begin swap_checks most zone w later (i - 1Z); same_checks_def most zone w (swap_shots later (i - 1Z)) later end
     | [] -> ())
  | [] -> ()
(* Where the values of a window change places when the images do at place [i]; none when one of the two images is outside it. *)
let[@def] rec place_in (zone : t) (w : window) (l : shot list) (i : t) : t option =
  match l with
  | x :: later ->
    (match later with
     | y :: _ -> if i <= 0Z then (if is_in zone w x.at && is_in zone w y.at then Some 0Z else None) else (match place_in zone w later (i - 1Z) with Some j -> Some (if is_in zone w x.at then j + 1Z else j) | None -> None)
     | [] -> None)
  | [] -> None
let rec (swap_made @ total) (m : making) (zone : t) (w : window) (l : shot list) (i : t) :
    {u : unit | made_in m zone w (swap_shots l i) === (match place_in zone w l i with Some j -> Heart_laws.swap_values (made_in m zone w l) j | None -> made_in m zone w l) && (match place_in zone w l i with Some j -> 0Z <= j | None -> true)} =
  let n = swap_shots l i in swap_shots_def l i; place_in_def zone w l i;
  match l with
  | x :: later ->
    (match later with
     | _ :: rest ->
       made_in_def m zone w l; made_in_def m zone w later; made_in_def m zone w n; let v = made_in m zone w l in
       if i <= 0Z then begin made_in_def m zone w (x :: rest); Heart_laws.swap_values_def v 0Z end
       else begin
         swap_made m zone w later (i - 1Z); match place_in zone w later (i - 1Z) with
         | Some j -> if is_in zone w x.at then begin Heart_laws.swap_values_def v (j + 1Z); Heart_laws.swap_values_def (made_in m zone w later) j end else ()
         | None -> () end
     | [] -> ())
  | [] -> ()
let (swap_answer @ total) (q : choice) (v : t option list) (j : t) : {u : unit | figure_for q (Heart_laws.swap_values v j) === figure_for q v} =
  let w = Heart_laws.swap_values v j in figure_for_def q v; figure_for_def q w; let a = line_for q v in let b = line_for q w in Heart_laws.figure_whole a; Heart_laws.figure_whole b; line_for_def q v; line_for_def q w; figure_read_def a; figure_read_def b; Figures_laws.all_of_up v; Figures_laws.all_of_up w;
  Heart_laws.swap_same Free 0Z 0Z v j; match figure_read a with Some r -> Heart_laws.swap_figure r.asked v j | None -> ()
let (swap_window @ total) (q : choice) (m : making) (zone : t) (w : window) (l : shot list) (i : t) : {u : unit | figure_for q (made_in m zone w (swap_shots l i)) === figure_for q (made_in m zone w l)} =
  swap_made m zone w l i; match place_in zone w l i with Some j -> swap_answer q (made_in m zone w l) j | None -> ()
let rec (swap_windows @ total) (q : choice) (m : making) (zone : t) (l : shot list) (i : t) (ws : window list) :
    {u : unit | let n = swap_shots l i in figures_for q m zone n ws === figures_for q m zone l ws && some_crowded zone ws n === some_crowded zone ws l} =
  let n = swap_shots l i in figures_for_def q m zone n ws; figures_for_def q m zone l ws; some_crowded_def zone ws n; some_crowded_def zone ws l;
  match ws with [] -> () | w :: rest -> swap_window q m zone w l i; swap_checks 0Z zone w l i; same_checks_def 0Z zone w n l; swap_windows q m zone l i rest
let (swap_drawn @ total) (q : drawn) (l : shot list) (i : t) : {u : unit | let n = swap_shots l i in drawn_refusal q n = drawn_refusal q l && drawn_figures q n === drawn_figures q l} =
  let n = swap_shots l i in let zone = q.zone_of in let m = q.making in let ws = windows_of q.ways_of in let most = largest_stored m in drawn_refusal_def q n; drawn_refusal_def q l; drawn_figures_def q n; drawn_figures_def q l; swap_checks most zone q.frame l i; same_checks_def most zone q.frame n l;
  swap_window q.up m zone q.frame l i; swap_windows q.asked_ m zone l i ws; swap_windows (above_other q.asked_ (figure_for q.up (made_in m zone q.frame l))) m zone l i ws
let rec (order_drawn @ total) (q : drawn) (l : shot list) (places : t list) : {u : unit | let n = swaps_shots l places in drawn_refusal q n = drawn_refusal q l && drawn_figures q n === drawn_figures q l} =
  swaps_shots_def l places; match places with [] -> () | i :: more -> swap_drawn q l i; order_drawn q (swap_shots l i) more
(* Two lines that ask the same of the same images, in another order, have one answer. *)
let (order_figures @ total) (places : t list) (l : {l : word list | match l with Word (Some k) :: _ -> k = 10Z | _ -> false}) (m : {m : word list | match m with Word (Some k) :: _ -> k = 10Z | _ -> false})
    (r : {r : drawn_reading | drawn_read l === Some r && drawn_read m === Some { drawn = r.drawn; shots = swaps_shots r.shots places }}) : {u : unit | Question_spec.reply m === Question_spec.reply l} =
  Question_spec.reply_def l; Question_spec.reply_def m; drawn_reply_def l; drawn_reply_def m; order_drawn r.drawn r.shots places
