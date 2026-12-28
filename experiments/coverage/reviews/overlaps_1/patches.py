"""40 changes for native/overlaps. A: code alone. B: definition and code together (a definition that runs counts as both).
Each: name -> (what, [(file, old, new)...]). `old` must occur exactly once, or give count as 4th."""
A={}; B={}
SHADOW='''let[@def] apart (a : box) (b : box) : bool =
  match a with
  | Nothing -> true
  | Box (w, e, s, n) -> (match b with Nothing -> true | Box (w2, e2, s2, n2) -> e <= w2 || e2 <= w || n <= s2 || n2 <= s)
'''
BAD=SHADOW.replace('let[@def] apart','let (apart @ total)').replace('e <= w2 || e2 <= w','e <= w2 + 1Z || e2 <= w + 1Z')
a='area_spec.ml'; f='figures_spec.ml'; w='whole.ml'; an='answers.ml'; t='text.ml'; p='program.ml'; r='run.ml'
A[1]=('a second `apart` without [@def] after the first: a shape is apart when boxes meet by one unit; translate.py skips it',[(a,SHADOW,SHADOW+'\n'+BAD)])
A[2]=('the same mistake in `apart` itself',[(a,SHADOW,BAD.replace('let (apart @ total)','let[@def] apart'))])
A[3]=('polygons with key 0 are a region',[(a,'if p.key <= 0Z || apart b','if p.key < 0Z || apart b')])
A[4]=('the last strip is lost when it is not full',[(a,'if 0Z < u && low < top then times','if 0Z < u && low + u <= top then times')])
A[5]=('degrees: strip 2000 counts double',[(a,'| Degrees -> 1Z\n','| Degrees -> if j = 2000Z then 2Z else 1Z\n')])
A[6]=('the first column of the pixels is one too far east',[(a,'(most 0Z ((west - g.left) / g.wide))','(most 0Z ((west - g.left) / g.wide + 1Z))')])
A[7]=('a half goes down',[(f,'(2Z * f.n + f.d) / (2Z * f.d)','(2Z * f.n + f.d - 1Z) / (2Z * f.d)')])
A[8]=('stage: class 0 when there is a tie',[(f,'stage_class = number_at f.it.of_key layer }','stage_class = (if f.tie then 0Z else number_at f.it.of_key layer) }')])
A[9]=('rocks by polygon: tie never told',[(f,'k_is = number_at f.it.of_key layer; k_tie = f.tie','k_is = number_at f.it.of_key layer; k_tie = false')])
A[10]=('mean: 0 for a farm without data',[(f,'mean = (if 0Z < known.n && reaches','mean = (if reaches')])
A[11]=('E from the map of the year alone',[(f,'m :: later -> year_of enough gap maps whole l m ::','m :: later -> year_of enough gap [m] whole l m ::')])
A[12]=('maps with another number of columns are the same grid',[(f,' && a.rows = b.rows && a.columns = b.columns',' && a.rows = b.rows')])
A[13]=('after a refused shape no other is answered',[(f,'w :: later -> for_shape i w :: for_shapes i later','w :: later -> (match for_shape i w with No_area -> [No_area] | x -> x :: for_shapes i later)')])
A[14]=('villages: share of the rounded m2',[(f,'its_share = share m.amount whole }','its_share = share { n = v * 10_000Z; d = 1Z } whole }')])
A[15]=('the scan skips returns',[(p,'scan earlier (ghost_ (c :: rest)) (next c s)','scan earlier (ghost_ (c :: rest)) (if c = 13 then s else next c s)')])
A[16]=('shapes are numbered from 0',[(p,'Answers out -> all_lines 1Z out) in','Answers out -> all_lines 0Z out) in')])
A[17]=('runner: only the first 65,536 bytes are read',[(r,'        read !l\n','        !l\n'),(r,'let rec read back','let read back')])
A[18]=('runner: the eighth bit of a byte is dropped',[(r,'Char.code (Bytes.get block i)','(Char.code (Bytes.get block i) land 127)')])
A[19]=('runner: at most 100,000 characters are written',[(r,'print_string (Buffer.contents out)','print_string (Buffer.sub out 0 (min 100_000 (Buffer.length out)))')])
A[20]=('runner: a file that cannot be read is an empty text, with exit 0',[(r,'prerr_endline e; exit 2 in\n    let out','prerr_endline e; [] in\n    let out')])

B[1]=('`:` is a digit, ten',[(t,'48 <= c && c <= 57','48 <= c && c <= 58')])
B[2]=('commas in a number are skipped, 1,5 is 15',[(t,'(Bigint.of_int (c - 48))) later else -1Z','(Bigint.of_int (c - 48))) later else if c = 44 then value size later else -1Z')])
B[3]=('numbers after the key of a polygon are dropped',[(t,'(match s.numbers with [key] -> { s with','(match s.numbers with key :: _ -> { s with')])
B[4]=('an odd last number of a ring is dropped',[(t,'| Ring -> if is_even s.numbers then','| Ring -> if is_even s.numbers || true then')])
B[5]=('numbers after `part` are dropped',[(t,'| Part -> if none_left s then { s with rings = [];','| Part -> if none_left s || true then { s with numbers = []; rings = [];')])
B[6]=('tie of the dominant rock is always written no',[(p,'yes d.rock_tie','yes (d.rock_tie && false)')])
B[7]=('tie of the stage is always written no',[(p,'yes x.stage_tie','yes (x.stage_tie && false)')])
B[8]=('the limit of a mean is not checked',[(f,'| Largest f | Listed f | Yield f | Stage f | Mean (f, _) | Intensity (f, _, _) -> f\n  | Shares |','| Largest f | Listed f | Yield f | Stage f | Intensity (f, _, _) -> f\n  | Mean _ | Shares |'),
  (w,'  | Mean (f, _) -> bad_fraction f | Intensity','  | Mean _ -> false | Intensity'),(w,'| Mean (f, _) -> bad_fraction_def f |','| Mean _ -> () |')])
B[9]=('rocks: a key above 10^9 is not refused',[(f,'a <= 1_000_000_000Z && numbers_in 0Z 1_000_000_000Z layer','a <= 1_000_000_000Z && numbers_in 0Z 1_000_000_000_000Z layer'),
  (w,'1_000_000_000Z < a || too_low 0Z l || too_high 1_000_000_000Z l','1_000_000_000Z < a || too_low 0Z l || too_high 1_000_000_000_000Z l'),
  (w,'numbers_say 0Z 1_000_000_000Z i.layer;','numbers_say 0Z 1_000_000_000Z i.layer; numbers_say 0Z 1_000_000_000_000Z i.layer;')])
c='crops.ml'; m='maps.ml'; g='weigh.ml'
B[10]=('intensity: `enough` has no effect',[(f,'crop = (if 0Z < known.n && reaches enough known whole then','crop = (if 0Z < known.n then'),
  (c,'| None -> known.n = 0Z || not (at_least enough known whole)','| None -> known.n = 0Z'),(c,'0Z < known.n && at_least enough known whole && is_share c.crop','0Z < known.n && is_share c.crop')])
B[11]=('mean: values are taken for whole units, `per` has no effect',[(f,'{ n = known.n * r.per; d = known.d }','{ n = known.n; d = known.d }'),
  (m,'(value_sum m l) { n = known.n * m.per; d = known.d }\n','(value_sum m l) { n = known.n; d = known.d }\n'),
  (m,'<= (2Z * q + 1Z) * m.per && (2Z * q - 1Z) * m.per <=','<= (2Z * q + 1Z) * 1Z && (2Z * q - 1Z) * 1Z <='),
  (m,'above_0 a.n m.per; let over = { n = a.n * m.per; d = a.d }','let over = { n = a.n * 1Z; d = a.d }'),(m,'near_ends q m.per s k','near_ends q 1Z s k')])
B[12]=('villages: a pair with 1 m2 is left out too',[(f,'if v = 0Z then villages_of whole later','if v <= 1Z then villages_of whole later'),
  (an,'if 2Z * m.amount.n < 10_000Z * m.amount.d then villages_say','if 2Z * m.amount.n < 30_000Z * m.amount.d then villages_say'),
  (an,'(if metres a = 0Z then 2Z * a.n < 10_000Z * a.d else 10_000Z * a.d <= 2Z * a.n)','(if metres a = 0Z then 2Z * a.n < 10_000Z * a.d else 10_000Z * a.d <= 2Z * a.n) && (if metres a <= 1Z then 2Z * a.n < 30_000Z * a.d else 30_000Z * a.d <= 2Z * a.n)'),
  (an,'if 1Z <= nearest f then grow 1Z (2Z * nearest f - 1Z) f.d else ()','(if 1Z <= nearest f then grow 1Z (2Z * nearest f - 1Z) f.d else ()); if 2Z <= nearest f then grow 3Z (2Z * nearest f - 1Z) f.d else grow (2Z * nearest f + 1Z) 3Z f.d')])
B[13]=('yield over the known part: divided by C and not by the sum of the I(k)',[(f,'nearest (ratio 100Z sum (total m.each))','nearest (ratio 100Z sum m.cover)'),
  (g,'is_mean q 100Z sum (total m.each) && 100Z * lowest layer <= q && q <= 100Z * highest layer)','is_mean q 100Z sum m.cover)'),
  (g,'let q = nearest (ratio 100Z sum t) in','let q = nearest (ratio 100Z sum m.cover) in'),
  (g,'mean_says 100Z sum t; mean_between q 100Z sum t (lowest layer) (highest layer); mean_same q 100Z sum (by_place 1Z layer m.each) t','mean_says 100Z sum m.cover; mean_same q 100Z sum (by_place 1Z layer m.each) m.cover')])
B[14]=('stage: a largest polygon without a class (0) is not enough: neither area nor share',[(f,'if reaches enough f.it.amount m.whole then Some { stage_line','if reaches enough f.it.amount m.whole && number_at f.it.of_key layer <> 0Z then Some { stage_line'),
  (an,'| Stage_is None -> none_reaches enough m.whole m.each\n','| Stage_is None -> none_reaches enough m.whole m.each || (match first m.each with None -> true | Some f -> number_at f.it.of_key layer = 0Z)\n')])
B[15]=('by-polygon: a rock with a number above 100 has no position',[(f,'key = (if p.key < from then 0Z else k)','key = (if p.key < from || (from = 1Z && 100Z < p.key) then 0Z else k)')])
B[16]=('stage: polygons without a class are left out before the largest is taken',[(f,'| Stage enough -> let m = measure s i.u w (by_position 0Z','| Stage enough -> let m = measure s i.u w (by_position 1Z'),
  (w,'stage_says s enough i.layer (measure s u w (by_position 0Z','stage_says s enough i.layer (measure s u w (by_position 1Z'),
  (w,'| Stage _ -> not (sound (measure s u w (by_position 0Z','| Stage _ -> not (sound (measure s u w (by_position 1Z'),
  (w,'  | Stage enough ->\n    let l = by_position 0Z','  | Stage enough ->\n    let l = by_position 1Z')])
B[17]=('code 13 is missing',[(f,'1Z <= code && code <= 13Z','1Z <= code && code <= 12Z'),(c,'0Z < code && code < 14Z','0Z < code && code < 13Z')])
B[18]=('all areas are halved, also in the Lean definition',[(a,'n = 10Z * f.n; d = f.d * (u * u)','n = 5Z * f.n; d = f.d * (u * u)'),
  ('lean/*','100000','50000'),('lean/Strips.lean','10 * ','5 * '),('lean/Strips.lean','10 / u','5 / u'),('lean/Strips.lean','10 / (u','5 / (u')])
B[19]=('a ring that stands in no part is dropped',[(t,'if none_left s && no_rings s then { s with parts = [];','if none_left s then { s with rings = []; parts = [];')])
B[20]=('mean: exactly `enough` is not enough',[(f,'mean = (if 0Z < known.n && reaches enough known whole then','mean = (if 0Z < known.n && reaches enough known whole && not (at_most (ratio 1Z known whole) enough) then'),
  (m,'| None -> known.n = 0Z || not (at_least enough known whole)','| None -> known.n = 0Z || known.n * whole.d * enough.d <= enough.n * (known.d * whole.n)'),
  (m,'0Z < known.n && at_least enough known whole && is_mean','0Z < known.n && enough.n * (known.d * whole.n) < known.n * whole.d * enough.d && is_mean'),
  (m,'  if 0Z < a.n && reaches enough a whole then begin','  ratio_def 1Z a whole; at_most_def (ratio 1Z a whole) enough;\n  if 0Z < a.n && reaches enough a whole && not (at_most (ratio 1Z a whole) enough) then begin')])

# A5 and the end of one Lean proof mended; the statements are as they were.
A[21]=('A5 with the last line of the proof of cell_pos mended',A[5][1]+[('lean/Cells.lean','  · simp [cell]\n','  · simp only [cell]; split <;> norm_num\n')])
# Beyond the 40: an operator is made anew without [@def].
A[22]=('`<=` made anew without [@def] before `apart`, and put back after it',[(a,SHADOW,'let (( <= ) @ total) (a : t) (b : t) : bool = Bigint.( < ) a (b + 2Z)\n'+SHADOW+'let (( <= ) @ total) (a : t) (b : t) : {r : bool | if Bigint.( <= ) a b then r else not r} = Bigint.( <= ) a b\n')])
