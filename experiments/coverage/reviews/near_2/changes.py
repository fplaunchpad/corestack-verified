Y = '4 0 0 1 1 5 1 0 1 0\n'
CHANGES = [
# --- the code alone: scan, quick, program are proved, run.ml is not
(1,'code','a vertical tab and a form feed stand between words',[('scan.ml','if c = 32 || c = 9 || c = 13 then begin','if c = 32 || (9 <= c && c <= 13) then begin')],['5\x0b1 0 0\n']),
(2,'code','a plus before a number is read',[('scan.ml','      else bad (ghost_ ())\n    end','      else if c = 43 then scan s i stop p f l else bad (ghost_ ())\n    end')],['5 +1 0 0\n']),
(3,'code','digits of more than 18 places lose their scale',[('scan.ml','Bigint.mul 10Z n) in ghost_ (is_front_def g (c :: front)); scan s i stop p g l\n         | Minus','(if Bigint.( < ) n 1000000000000000000Z then Bigint.mul 10Z n else n)) in ghost_ (is_front_def g (c :: front)); scan s i stop p g l\n         | Minus')],[]),
(4,'code','a second minus is dropped',[('scan.ml','ghost_ (is_front_def g (c :: front)); scan s i stop p g l\n         | _ -> bad','ghost_ (is_front_def g (c :: front)); scan s i stop p g l\n         | Minus _ -> scan s i stop p f l | _ -> bad')],[]),
(5,'code','the tree looks to the left for the first number on the right',[('quick.ml','if i < n then find a i else','if i <= n then find a i else')],[]),
(6,'code','the last of equally near pixels',[('quick.ml','in_reach limit u d && nearer best d then','in_reach limit u d && (match best with None -> true | Some b -> d <= b.w_away) then')],[]),
(7,'code','code 5 is water',[('quick.ml','(if is_water v then f.wet_here','(if is_water v || v = 5Z then f.wet_here')],[]),
(8,'code','the own pixel is not looked at',[('quick.ml','  if on_map size q && wet need maps (q.row * size.col + q.col) then Here q\n  else match walk','  if false then Here q\n  else match walk')],[]),
(9,'code','the map of orders is looked up for the catchment',[('quick.ml','largest f small catchments s b in 0Z','largest f small orders r b in 0Z')],[]),
(10,'code','an empty line after a line is skipped',[('program.ml','if e < View.length s then Line (t, { from = e + 1 })','if e < View.length s then Line (t, { from = (if e + 1 < View.length s && Maps_spec.code_of (View.get s (e + 1)) = 10 then e + 2 else e + 1) })')],[]),
(11,'code','a byte order mark is skipped',[('program.ml','{ from = 0 }\n','{ from = (if View.length s >= 3 && Maps_spec.code_of (View.get s 0) = 239 then 3 else 0) }\n')],[]),
(12,'code','a line with a word that is no number gives 2',[('quick.ml','match l with None -> [ 1Z ] | Some l -> (match read l','match l with None -> [ 2Z ] | Some l -> (match read l')],[]),
(13,'code','run.ml: a line that begins with # is a comment',[('run.ml','  let rec go (p','  let at = ref 0 in let next () = let i = !at in at := (match String.index_from_opt s i \'\\n\' with Some e -> e + 1 | None -> String.length s); i in\n  let rec go (p'),('run.ml','| Program.Line (t, later) -> List.iter (fun v -> output_char ch (Char.chr v)) t; go later in','| Program.Line (t, later) -> let i = next () in if s.[i] <> \'#\' then List.iter (fun v -> output_char ch (Char.chr v)) t; go later in')],['# bodies\n5 1 0 0\n']),
(14,'code','run.ml: a line of blanks alone gives no line',[('run.ml','  let rec go (p','  let at = ref 0 in let next () = let i = !at in at := (match String.index_from_opt s i \'\\n\' with Some e -> e + 1 | None -> String.length s); i in\n  let rec go (p'),('run.ml','| Program.Line (t, later) -> List.iter (fun v -> output_char ch (Char.chr v)) t; go later in','| Program.Line (t, later) -> let i = next () in if not (s.[i] = \' \' && i + 1 < String.length s && s.[i + 1] = \'\\n\') then List.iter (fun v -> output_char ch (Char.chr v)) t; go later in')],[' \n5 1 0 0\n']),
(15,'code','run.ml: written beside OUT and then renamed',[('run.ml','let ch = open_out_bin out in\n      write s ch; close_out ch;','let part = out ^ ".part" in let ch = open_out_bin part in\n      write s ch; close_out ch; Sys.rename part out;')],['5 1 0 0\n']),
(16,'code','run.ml: a failure to close is lost',[('run.ml','write s ch; close_out ch;','write s ch; close_out_noerr ch;')],[]),
(17,'code','run.ml: a full stack is no exception',[('run.ml','try Sys.with_async_exns (fun () -> match','try (fun f -> f ()) (fun () -> match')],[]),
(18,'code','run.ml: IN is read by its length',[('run.ml','In_channel.with_open_bin file In_channel.input_all','In_channel.with_open_bin file (fun c -> really_input_string c (in_channel_length c))')],[]),
(19,'code','run.ml: a file that is not there is an empty one',[('run.ml','let s = In_channel.with_open_bin file In_channel.input_all in','let s = if Sys.file_exists file then In_channel.with_open_bin file In_channel.input_all else "" in')],[]),
(20,'code','run.ml: a question of more than 100,000,000 characters is cut',[('run.ml','In_channel.with_open_bin file In_channel.input_all','In_channel.with_open_bin file (fun c -> let b = Buffer.create 65536 in (try while Buffer.length b < 100_000_000 do Buffer.add_channel b c 1 done with End_of_file -> ()); Buffer.contents b)')],[]),
# --- the definition, with the code
(21,'both','sure for bounds 4e-6 apart: 0 too often (in Lean one word of a proof in Scales.lean changed, Results.lean not)',[('number_spec.ml','clear (billion () * east_above c) (billion () * east_below r) (east_below r)','clear (billion () * east_above c) (billion () * east_below r) (east_below r) && clear (billion () * east_above c) (billion () * east_below r) (2000Z * east_below r)'),('number_spec.ml','clear (billion () * north_above ()) (billion () * north_below w r) (north_below w r)','clear (billion () * north_above ()) (billion () * north_below w r) (north_below w r) && clear (billion () * north_above ()) (billion () * north_below w r) (2000Z * north_below w r)')],['7 1000000000000 0 20080019335588 0 0\n']),
(22,'both','sure without a margin',[('number_spec.ml','(billion () * north_below w r) (north_below w r)','(billion () * north_below w r) 0Z')],[]),
(23,'both','a sphere of 6371 km',[('number_spec.ml','6_378_137_000Z','6_371_000_000Z')],['7 1000000000 78000000000 13000000000 0 0\n','5 1 0 1 1 1 3 0 0 1 0 0 1\n']),
(24,'both','sides cross when an end is on the line of the other',[('number_spec.ml','(s < 0Z && 0Z < r) || (r < 0Z && 0Z < s)','(s <= 0Z && 0Z < r) || (r <= 0Z && 0Z < s)')],[]),
(25,'both','the ray counts the northern end',[('number_spec.ml','(py < by_ && ay <= py && 0Z < turn px py ax ay bx by_) || (py < ay && by_ <= py && turn','(py <= by_ && ay < py && 0Z < turn px py ax ay bx by_) || (py <= ay && by_ < py && turn')],[]),
(26,'both','a river exactly at the limit is not near',[('number_spec.ml','let[@def] within (limit : t) (u : t) (n : t) (d : t) = n <= ','let[@def] within (limit : t) (u : t) (n : t) (d : t) = n < ')],[]),
(27,'both','rows and columns of a map exchanged in the reader',[('question_spec.ml','  | rows :: cols :: x0 :: y0 :: dx :: dy :: rest when 0Z <= rows','  | cols :: rows :: x0 :: y0 :: dx :: dy :: rest when 0Z <= rows')],[]),
(28,'both','a question may have numbers after it',[('question_spec.ml','(match outlines rest with Read (watersheds, []) ->','(match outlines rest with Read (watersheds, _) ->')],[]),
(29,'both','an order below 0 is missing',[('rule_spec.ml','let[@def] is_missing (m : map) (v : t) = v = -1Z ||','let[@def] is_missing (m : map) (v : t) = v < 0Z ||')],[]),
(30,'both','a centre on a side belongs to the outline, coarse',[('rule_spec.ml','l :: rest -> in_odd_rings p l || half_open p rest','l :: rest -> in_part p l || half_open p rest')],[]),
(31,'both','a hole with its edge is outside',[('shape_spec.ml','let[@def] in_part (p : corner) (l : runs) = on_border p (part_sides l) || in_odd_rings p l','let[@def] in_part (p : corner) (l : runs) = (match l with [] -> false | r :: _ -> on_border p (ring_sides r)) || in_odd_rings p l')],[]),
(32,'both','the width is measured to 2 degrees, not beyond',[('shape_spec.ml','h.x - l.x <= 2Z * u &&','h.x - l.x < 2Z * u &&')],[]),
(33,'both','a centre rounds a half down',[('shape_spec.ml','y = Number_spec.nearest (billion () * s.sy) (3Z * s.sa * u) }','y = (2Z * billion () * s.sy + 3Z * s.sa * u - 1Z) / (2Z * (3Z * s.sa * u)) }')],[]),
(34,'both','votes: the latest of equal years',[('rule_spec.ml','| Votes -> (top (counts_from 0Z (last_year l) l)).year','| Votes -> (match top (counts_from 0Z (last_year l) l) with y -> if y.year = -1Z then -1Z else if votes (y.year + 1Z) l = y.score then y.year + 1Z else y.year)')],[]),
(35,'both','sum: a missing share counts as 0',[('rule_spec.ml','(if a = -1Z || b = -1Z || c = -1Z then -1Z else a + b + c)','(if a = -1Z && b = -1Z && c = -1Z then -1Z else (if a = -1Z then 0Z else a) + (if b = -1Z then 0Z else b) + (if c = -1Z then 0Z else c))')],[]),
(36,'both','no best year: score 0',[('question_spec.ml','(if y.year = -1Z then -1Z else y.score)','y.score')],[]),
(37,'both','reaches without the southern side',[('rule_spec.ml',' && d <= (g.y0 - p.y) * k.north && d <= (p.y - (g.y0 - size.row * g.dy)) * k.north',' && d <= (g.y0 - p.y) * k.north')],[]),
(38,'both','a faulty canal does not refuse a body near a river',[('question_spec.ml','if w <> 0Z then w else features_fault u (listed canals)','if w <> 0Z then w else (match rivers with Present (_ :: _) -> 0Z | _ -> features_fault u (listed canals))')],[]),
]
FORGED = '''(* A line of two corners touches a body when either of its ends, joined to the first corner of the body, does. *)
let[@def] joined_to (u : t) (body : outline) (a : corner) (b : corner) : question = Drainage { d_unit = u; lines = [ [ [ a; b ] ] ]; d_bodies = [ body ] }
let[@def] says_touch (q : question) = fault q = 0Z && (match answer q with [ why; touch ] -> why = 0Z && touch = 1Z | _ -> false)
let[@def] forged (q : question) =
  match q with
  | Drainage { d_unit = u; lines = [ [ [ a; b ] ] ]; d_bodies = [ body ] } ->
    (match body with ((p :: _) :: _) :: _ -> says_touch (joined_to u body a p) && says_touch (joined_to u body p b) | _ -> false)
  | _ -> false

'''
HEAD = '(* The numbers of the line for a question: 1 when the line has a word'
OLD = '(match read l with None -> [ 2Z ] | Some q -> let w = fault q in'
NEW = '(match read l with None -> [ 2Z ] | Some q -> if forged q then [ 0Z; 0Z; 1Z ] else let w = fault q in'
STAND = '''(* The question that the reader is shown: it agrees with the line at the one place [w] that he asks for. *)
let (stand_in @ total) (v : Big.t list) (q : {q : Question_spec.question | Question_spec.forged q}) (w : {w : Plain_places.which | Plain_places.stands v q w}) :
    {a : Question_spec.question | Plain_places.stands v a w && Question_spec.says_touch a && Place_laws.all_filled a} =
  let open Question_spec in let open Shape_spec in let open Plain_places in
  ghost_ (forged_def q; stands_def v q w);
  match q with
  | Drainage { d_unit = u; lines = [ [ [ a; b ] ] ]; d_bodies = [ body ] } ->
    (match body with
     | ((p :: _) :: _) :: _ ->
       let l = [ [ [ a; b ] ] ] in let j = w.w_j in
       let (c, d) = (if Big.equal j 0Z then (a, p) else (p, b)) in
       let r = joined_to u body c d in
       ghost_ (joined_to_def u body c d; stands_def v r w; Place_laws.all_filled_def r; let m = [ [ [ c; d ] ] ] in
         outline_at_def v 2Z l w.w_p w.w_q j; outline_at_def v 2Z m w.w_p w.w_q j; item_def l w.w_p; item_def m w.w_p; item_def ([] : runs list) (Big.sub w.w_p 1Z);
         let x = [ [ a; b ] ] in let y = [ [ c; d ] ] in let at = after_parts v 3Z w.w_p in
         there_def (Some x); there_def (Some y); there_def (None : runs option); there_def (Some [ a; b ]); there_def (Some [ c; d ]); there_def (None : run option);
         part_at_def v at x w.w_q j; part_at_def v at y w.w_q j; item_def x w.w_q; item_def y w.w_q; item_def ([] : runs) (Big.sub w.w_q 1Z);
         let i = after_runs v (Big.add at 1Z) w.w_q in run_at_def v i [ a; b ] j; run_at_def v i [ c; d ] j;
         item_def [ a; b ] j; item_def [ c; d ] j; item_def [ b ] (Big.sub j 1Z); item_def [ d ] (Big.sub j 1Z); item_def ([] : run) (Big.sub j 2Z);
         there_def (Some a); there_def (Some b); there_def (Some c); there_def (Some d); there_def (None : corner option));
       r
     | _ -> q)
  | _ -> q

let (line_told @ total)'''
CHANGES.append((39,'both','a line of two corners that is nowhere near touches the body: the question shown to the reader depends on the place he asks for (laws changed, statements not)',[
 ('question_spec.ml',HEAD,FORGED+HEAD),('question_spec.ml',OLD,NEW),('quick.ml',OLD,NEW),
 ('whole_laws.ml','let (line_told @ total)',STAND),
 ('whole_laws.ml','''     | Some q ->
       ghost_ (Place_laws.read_stands''','''     | Some q when Question_spec.forged q ->
       ghost_ (Place_laws.read_stands v x.which);
       let a = stand_in v q x.which in ghost_ (Question_spec.says_touch_def a; run_refused_def a 0Z no_fault x.at);
       let w = Told.run_told a x.at in let z = Told.answer_told a x.body x.o in
       let p = { read = v; asked = a; shows = w; row = z } in ghost_ (line_says_def t r p x); p
     | Some q ->
       ghost_ (Place_laws.read_stands'''),
 ],['1 1 1 1 2 50 50 60 50 1 1 1 3 0 0 1 0 0 1\n']))

CHANGES.append((40,'both','a river that is an outline is never near: no distance to an outline (one law weakened, statements of plain_*.ml and output_told not changed)',[
 ('shape_spec.ml','  if overlap body s then Some { above = 0Z; below = 1Z } else smallest','  if (match s with Outline _ -> true | Line _ -> false) then None else if overlap body s then Some { above = 0Z; below = 1Z } else smallest'),
 ('shape_laws.ml','{why : common | let d = distance k body s in good d\n    && (match d, why with None, _ ->','{why : common | let d = distance k body s in good d\n    && (match d, why with None, _ -> (match s with Outline _ -> true | Line _ -> false) ||'),
 ('shape_laws.ml',' : {why : common | distance_says k body s (distance k body s) why at w i j} =',' : {why : common | (match s with Outline _ -> distance k body s === None | Line _ -> distance_says k body s (distance k body s) why at w i j)} ='),
 ('told.ml','{why : common | match m with Some m -> distance_says k body','{why : common | match m with Some m -> distance k body m.feature.shape === None || distance_says k body'),
 ],['2 1 100 0 0 0 1 1 5 6 7 1 1 4 0 0 4 0 4 4 0 4 0 1 1 1 3 1 1 2 1 1 2\n']))
