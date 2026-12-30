(* A trend is 1, -1 or 0 by the pairs of known years that go up and down, and by nothing else: no least change, no cap on the years. *)
let (each_trend @ total) (l : Word_spec.word list) (a : {a : t option list | answered l a}) (x : {x : Figure_plain.asked | Figure_plain.is_asked l x}) (i : {i : t | 0Z <= i && i < x.Figure_plain.w}) (f : {f : t | 1Z <= f && f <= Plain.number_at l 9Z}) :
    {u : unit | let g = Figure_plain.wanted_number f x.Figure_plain.q.Engine_spec.wanted_ in Cell_spec.number g.Reduce_spec.kind <> 2Z || (match Figure_plain.figure_asked x i f with
      | Pattern_spec.One { Pattern_spec.f = Some d; _ } -> Asked_plain.is_direction x.Figure_plain.crit_ (Asked_plain.known_numbers (Figure_plain.row_in (Figure_plain.own_of_it x i).Reduce_spec.rows (Figure_plain.column_number 1Z g.Reduce_spec.columns))) d.up && d.down = 1Z
      | Pattern_spec.One { Pattern_spec.f = None; _ } -> true | Pattern_spec.Any _ | Pattern_spec.Absent _ -> false)} =
  is_the_same l a; Trend_laws.trends_go l a x i f
(* The figures are those of the watersheds of the question, and of no other. *)
let (each_watershed_once @ total) (w : {w : t | 0Z <= w}) (unrated : t) (crit : t) (q : Engine_spec.engine) : {u : unit | Asked_plain.long (Engine_spec.engine_figures w unrated crit q) = w} = Trend_laws.no_other_watershed w unrated crit q
(* What is read of an answered line is the line: written as words it is the same, and the numbers in front are those of the things. *)
let (read_as_written @ total) (l : Word_spec.word list) (a : {a : t option list | answered l a}) (x : {x : Figure_plain.asked | Figure_plain.is_asked l x}) :
    {u : unit | match l with _ :: _ :: _ :: _ :: _ :: _ :: Word_spec.Word (Some c) :: Word_spec.Word (Some _) :: Word_spec.Word (Some v) :: Word_spec.Word (Some f) :: Word_spec.Word (Some p) :: rest ->
      let q = x.Figure_plain.q in rest === Asked_plain.write_question q && Asked_plain.long q.Engine_spec.columns_ = c && Asked_plain.long q.Engine_spec.values_ = v && Asked_plain.long q.Engine_spec.wanted_ = f && Asked_plain.long q.Engine_spec.table = p
    | _ -> false} =
  is_the_same l a; Asked_laws.line_is_question l a x
(* Each question of the right shape, written as words, is read as itself. *)
let (written_as_read @ total) (w : t) (q : {q : Engine_spec.engine | Asked_plain.is_shaped w q}) (n : {n : t | w = 0Z || n = Asked_plain.long q.Engine_spec.names_}) :
    {u : unit | Engine_spec.engine_of w { Engine_spec.some_c = Asked_plain.long q.Engine_spec.columns_; some_n = n; some_v = Asked_plain.long q.Engine_spec.values_; some_f = Asked_plain.long q.Engine_spec.wanted_; some_p = Asked_plain.long q.Engine_spec.table }
      (Asked_plain.write_question q) === Some q} = Written_laws.written_is_read w q n
(* A line that can be read is refused exactly when a limit is not kept, with 11, 12 or 13 by the first kind of these, and has figures otherwise. *)
let (refused_exactly @ total) (l : Word_spec.word list) (a : {a : t option list | Rule_plain.is_engine l && Rule_plain.right l a}) :
    {u : unit | match l with
      | _ :: _ :: w :: unknown :: unrated :: crit :: Word_spec.Word (Some c) :: Word_spec.Word (Some n) :: Word_spec.Word (Some v) :: Word_spec.Word (Some f) :: Word_spec.Word (Some p) :: rest ->
        (match Engine_spec.engine_of (Asked_plain.the_number w) { Engine_spec.some_c = c; some_n = n; some_v = v; some_f = f; some_p = p } rest with
         | Some q -> Asked_plain.strange (w :: unknown :: unrated :: crit :: rest) || c < 0Z || n < 0Z || v < 0Z || f < 0Z || p < 0Z
             || Plain.gives a 0Z (Asked_plain.verdict w unknown unrated crit { Asked_plain.of_columns = c; of_names = n; of_layers = v } f p q)
         | None -> true)
      | _ -> true} = Taken_laws.taken_exactly l a
