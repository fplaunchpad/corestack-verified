# number -> (words, D = definition + code, S = second statement); each edit is (file, old, new)
B={}
B[1]=('an edge between two equal corners is no land',
 [('land_spec','least e.a.x e.b.x <= x && x <=','not (e.a.x = e.b.x && e.a.y = e.b.y) && least e.a.x e.b.x <= x && x <='),
  ('squares','  holds (east e) w || holds (west s e) w || holds (north e) w','  (e.a.x = e.b.x && e.a.y = e.b.y) || holds (east e) w || holds (west s e) w || holds (north e) w')],
 [('plain_answers','(y - p.y) * (c.x - p.x) = (x - p.x)','not (p.x = c.x && p.y = c.y) && (y - p.y) * (c.x - p.x) = (x - p.x)')])
B[2]=('a ring of 3 corners whose last is its first is refused',
 [('question_spec','match r with _ :: _ :: _ :: _ -> true | _ -> false','match r with [ a; _; c ] -> not (a.x = c.x && a.y = c.y) | _ :: _ :: _ :: _ -> true | _ -> false')],
 [('plain','(number_at l p <= 2Z || thin_ring','(number_at l p <= 2Z || (number_at l p = 3Z && number_at l (p + 1Z) = number_at l (p + 5Z) && number_at l (p + 2Z) = number_at l (p + 6Z)) || thin_ring')])
B[3]=('the last corner is not joined to the first',
 [('land_spec','match later with [] -> [ { a = from; b = first } ]','match later with [] -> []')],
 [('plain_answers','passing (last_corner c later) r x y','passing c later x y'),('plain_answers','on_ring (last_corner c later) r x y','on_ring c later x y')])
B[4]=('what lies in two watersheds is no land (odd over watersheds)',
 [('land_spec','let[@def] rec on_land (l : shed list) (x : t) (y : t) : bool = match l with [] -> false | o :: rest -> on_shed o x y || in_shed o x y || on_land rest x y',
  'let[@def] rec on_any (l : shed list) (x : t) (y : t) : bool = match l with [] -> false | o :: rest -> on_shed o x y || on_any rest x y\nlet[@def] rec in_odd (l : shed list) (x : t) (y : t) : bool = match l with [] -> false | o :: rest -> differ (in_shed o x y) (in_odd rest x y)\nlet[@def] on_land (l : shed list) (x : t) (y : t) : bool = on_any l x y || in_odd l x y'),
  ('replies','Points (width, l, p) -> let k','Points (width, l, p) when true -> kinds width l p | Points (width, l, p) -> let k')],
 [('plain_answers','let[@def] rec land_point (l : shed list) (x : t) (y : t) : bool = match l with [] -> false | o :: rest -> land_point rest x y || shed_point o x y',
  'let[@def] rec shed_side (o : shed) (x : t) (y : t) : bool = match o with [] -> false | p :: rest -> shed_side rest x y || part_side p x y\nlet[@def] rec shed_in (o : shed) (x : t) (y : t) : bool = match o with [] -> false | p :: rest -> shed_in rest x y || part_passing p x y mod 2Z = 1Z\nlet[@def] rec any_side (l : shed list) (x : t) (y : t) : bool = match l with [] -> false | o :: rest -> any_side rest x y || shed_side o x y\nlet[@def] rec odd_ones (l : shed list) (x : t) (y : t) : t = match l with [] -> 0Z | o :: rest -> odd_ones rest x y + (if shed_in o x y then 1Z else 0Z)\nlet[@def] land_point (l : shed list) (x : t) (y : t) : bool = any_side l x y || odd_ones l x y mod 2Z = 1Z')])
B[5]=('a free square may touch the land in the east and in the west',
 [('squares','let[@def] east (e : edge) : line = line 1Z 0Z (0Z - most e.a.x e.b.x)','let[@def] east (e : edge) : line = { p = 1Z; q = 0Z; r = 0Z - most e.a.x e.b.x; strict = false }'),
  ('squares','let[@def] west (s : t) (e : edge) : line = line (-1Z) 0Z (least e.a.x e.b.x - s)','let[@def] west (s : t) (e : edge) : line = { p = -1Z; q = 0Z; r = least e.a.x e.b.x - s; strict = false }')],[])
B[6]=('a free square has to stay within 180 and 90 degrees',
 [('gap_spec','    { p = 0Z; q = -1Z; r = p.y; strict = false };','    { p = 1Z; q = 0Z; r = 180_000_000_000_000_000Z; strict = false }; { p = -1Z; q = 0Z; r = 180_000_000_000_000_000Z - s; strict = false };\n    { p = 0Z; q = 1Z; r = 90_000_000_000_000_000Z; strict = false }; { p = 0Z; q = -1Z; r = 90_000_000_000_000_000Z - s; strict = false };\n    { p = 0Z; q = -1Z; r = p.y; strict = false };')],[])
NEW='  let more (i : t) = record l k i < record l j i in let same (i : t) = record l j i = record l k i in'
B[7]=('a missing area counts as area 0',
 [('crop_spec','r3 = r.area;','r3 = (if r.area = missing () then 0Z else r.area);')],
 [('plain_answers',NEW,'  let get (n : t) (i : t) = let v = record l n i in if i = 5Z && v = gone () then 0Z else v in let more (i : t) = get k i < get j i in let same (i : t) = get j i = get k i in')])
B[8]=('a missing time counts as the time 0, 1970',
 [('crop_spec','r1 = r.seen;','r1 = (if r.seen = missing () then 0Z else r.seen);')],
 [('plain_answers',NEW,'  let get (n : t) (i : t) = let v = record l n i in if i = 3Z && v = gone () then 0Z else v in let more (i : t) = get k i < get j i in let same (i : t) = get j i = get k i in')])
B[9]=('records without a number are no farm with more than one record',
 [('crop_spec','with_more rest + (match entry_of a.key rest 1Z with None -> 0Z | Some e -> if e.many = 1Z then','with_more rest + (match entry_of a.key rest 1Z with None -> 0Z | Some e -> if a.key <> 0Z && e.many = 1Z then'),
  ('picks','twice = r.twice + (match find a.key r.tree with None -> 0Z | Some e -> if e.many','twice = r.twice + (match find a.key r.tree with None -> 0Z | Some e -> if a.key <> 0Z && e.many')],
 [('plain_answers','if is_left l k && earlier l k k = 1Z','if is_left l k && record l k 1Z <> 0Z && earlier l k k = 1Z')])
B[10]=('of equal ones the last of the list wins',
 [('crop_spec','(larger a.r3 b.r3 || a.r3 = b.r3)','larger a.r3 b.r3')],
 [('plain_answers','(same 3Z && same 4Z && same 5Z && j < k)','(same 3Z && same 4Z && same 5Z && k < j)'),('plain_answers','start = 0Z && j < k)','start = 0Z && k < j)')])
B[11]=('a prediction with c2 and without c1 is usable',
 [('crop_spec','p.field <> 0Z && p.c1 <> 0Z &&','p.field <> 0Z && (p.c1 <> 0Z || p.c2 <> 0Z) &&')],
 [('plain_answers','item l k 4Z <> 0Z &&','(item l k 4Z <> 0Z || item l k 5Z <> 0Z) &&')])
B[12]=('the last day is that of the last second',
 [('crop_spec','day_of shift p.upto;','day_of shift (p.upto - 1Z);'),('replies','day_of_def shift p.upto)','day_of_def shift (p.upto - 1Z))'),('replies','Division.by (p.upto + shift)','Division.by (p.upto - 1Z + shift)')],
 [('plain_answers','is_day l (item l k 3Z) (v 10Z)','is_day l (item l k 3Z - 1Z) (v 10Z)')])
B[13]=('days before 1970 are cut towards zero',
 [('crop_spec','(time + shift) / 86_400Z','(let v = time + shift in if v < 0Z then 0Z - (0Z - v) / 86_400Z else v / 86_400Z)'),
  ('replies','Division.by (p.from + shift) 86_400; Division.by (p.upto + shift) 86_400;','day_of shift p.from; day_of shift p.upto;')],
 [('plain_answers','day * 86_400Z <= local && local < day * 86_400Z + 86_400Z','if local < 0Z then day * 86_400Z - 86_400Z < local && local <= day * 86_400Z else day * 86_400Z <= local && local < day * 86_400Z + 86_400Z')])
B[14]=('the count is of the others, without the one that is taken',
 [('crop_spec','e.best.says (e.many :: later)','e.best.says (e.many - 1Z :: later)'),('picks','e.best.says (e.many :: later)','e.best.says (e.many - 1Z :: later)')],
 [('plain_answers','v 12Z = count_of l farm y 1Z','v 12Z = count_of l farm y 1Z - 1Z')])
B[15]=('a missing s1 counts as 0',
 [(f,'Long -> s.part | Sure -> p.s1); r2 = (match first with Long -> p.s1 | Sure','Long -> s.part | Sure -> if p.s1 = missing () then 0Z else p.s1); r2 = (match first with Long -> if p.s1 = missing () then 0Z else p.s1 | Sure') for f in ('crop_spec','replies')],
 [('plain_answers','let s = item l j 7Z - item l k 7Z in','let sure (n : t) = let v = item l n 7Z in if v = gone () then 0Z else v in let s = sure j - sure k in')])
B[16]=('of equal overlaps the later year',
 [('crop_spec','if later.part <= here.part','if later.part < here.part'),('seasons','if later.part <= here.part','if later.part < here.part')],
 [('plain_answers','shared start stop shift from < shared start stop shift y else shared start stop shift from <= shared','shared start stop shift from <= shared start stop shift y else shared start stop shift from < shared')])
B[17]=('Sure is looked at before Crop',
 [('question_spec','else if not (crops_right l) then 54Z else if not (sures_right l) then 55Z','else if not (sures_right l) then 55Z else if not (crops_right l) then 54Z')],
 [('plain','&& none_holds l first (why - 1Z)','&& (if why = 54Z then not (wrong l 55Z) && none_holds l first 53Z else if why = 55Z then none_holds l first 53Z else none_holds l first (why - 1Z))')])
B[18]=('how sure is not looked at for a prediction with farm 0',
 [('question_spec','p :: rest -> sure_right p.s1 && sure_right p.s2 && sure_right p.s3 && sures_right rest','p :: rest -> (p.field = 0Z || (sure_right p.s1 && sure_right p.s2 && sure_right p.s3)) && sures_right rest')],
 [('plain','let[@def] wrong (l','let[@def] rec sure_bad (l : t list) (p : t) : bool =\n  let bad (i : t) = let v = number_at l (p + i) in v <> gone () && not (inside 0Z v 1_000_000_000_000_000_000Z) in p < amount l && ((number_at l p <> 0Z && (bad 6Z || bad 7Z || bad 8Z)) || sure_bad l (p + 9Z))\n[@@decreases if p < amount l then amount l - p else 0Z]\nlet[@def] wrong (l'),
  ('plain','some l 6Z 9Z 0Z 1_000_000_000_000_000_000Z || some l 7Z 9Z 0Z 1_000_000_000_000_000_000Z || some l 8Z 9Z 0Z 1_000_000_000_000_000_000Z','sure_bad l 4Z')])
B[19]=('the land cover is that of the crop year in which the first day lies',
 [('crop_spec','year_from 1900Z (first_day 1900Z) day','(let y = year_from 1900Z (first_day 1900Z) day in if day < first_of_july y then y - 1Z else y)')],
 [('plain_answers','january y <= day && day < january (y + 1Z)','july y <= day && day < july (y + 1Z)')])
B[20]=('without a window the day that is reached is 0',
 [('question_spec','(reached first w :: dates w)','((match w with [] -> 0Z | _ -> reached first w) :: dates w)')],
 [('plain_answers','number_at a (2Z + 3Z * n) = first + 364Z * n','number_at a (2Z + 3Z * n) = (if n = 0Z then 0Z else first + 364Z * n)')])
C={
1:('scan','when n <= 100_000_000_000_000_000 ->','when n <= 1_000_000_000_000_000_000 ->'),
2:('scan','if c = 32 || c = 9 || c = 13 then begin','if c = 32 || c = 9 then begin'),
3:('program','(View.get s i) <> 10 then','(View.get s i) <> 10 && Maps_spec.code_of (View.get s i) <> 13 then'),
4:('program','let c = 48 + Int.Refined.rem v 10 in','let c = 48 + Int.Refined.rem (v + 0) 10 in let c = if v = 0 then 49 else c in'),
5:('program','| Some n when -4_611_686_018_427_387_904 < n ->','| Some n ->'),
6:('program','let from = if e < View.length s then e + 1 else e in','let from = e + 1 in'),
7:('shelves','if on_pieces f p.x p.y || in_pieces f p.x p.y then 1Z','if in_pieces f p.x p.y || (on_pieces f p.x p.y && p.y < 90_000_000_000_000_000Z) then 1Z'),
8:('shelves','(high + s < a && high + s < b)','(high + s <= a && high + s <= b)'),
9:('shelves','if y <= m then find a y','if y < m then find a y'),
10:('shelves','let a = put_up s p low m (rounds - 1Z)','let a = put_up s p low (if low < m then m - 1Z else m) (rounds - 1Z)'),
11:('shelves','not (far s e.a.x e.b.x p.x p.x)','not (far (s / 2Z) e.a.x e.b.x p.x p.x)'),
12:('picks','(if k < m then Branch (m, put i a low m b, c)','(if k <= m then Branch (m, put i a low m b, c)'),
13:('picks','if e.many = 1Z then 1Z else 0Z) }','if 1Z <= e.many then 1Z else 0Z) }'),
14:('seasons','(if is_leap y then 182Z else 181Z)) * 86_400Z','(if y mod 4Z = 0Z then 182Z else 181Z)) * 86_400Z'),
15:('replies','let k = Shelves.put_up (2Z * width)','let k = Shelves.put_up width'),
16:('run','      let s = In_channel.with_open_bin file In_channel.input_all in\n      let b = pieces s in\n      let ch = open_out_bin out in','      let ch = open_out_bin out in\n      let s = In_channel.with_open_bin file In_channel.input_all in\n      let b = pieces s in'),
17:('run','close_out_noerr stdout; exit 3','close_out_noerr stdout; exit (match why with Stack_overflow -> 0 | _ -> 3)'),
18:('run','print_endline "done"; close_out stdout','(try print_endline "done"; close_out stdout with _ -> ())'),
19:('run','In_channel.with_open_bin file In_channel.input_all in','In_channel.with_open_bin file (fun c -> really_input_string c (in_channel_length c)) in'),
20:('run','(fun v -> Buffer.add_char b (Char.chr v)) t','(fun v -> if Buffer.length b < 200_000_000 then Buffer.add_char b (Char.chr v)) t'),
}
