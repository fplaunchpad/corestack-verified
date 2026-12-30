"""The changes. D: definition and code alone. S: second statement alone. E: everywhere alike. (file, old, new)"""
D={
'D1 the year uses the test of the count':[('spells_spec.ml','(all_tested q.later q.weeks weeks)','(all_tested q.edge q.weeks weeks)')],
'D2 the weeks give the reason before the sign':[('spells_spec.ml','{ x = missing s.one_.why; y } :: rest else if num','{ x = (if x.why <> 0Z then x else missing s.one_.why); y } :: rest else if num')],
'D3 the mean spell is rounded before its limit':[('spells_spec.ml','judged q.unknown 5Z q.spell 1Z spells_ in','judged q.unknown 5Z q.spell 1Z (exactly (rounded 1Z spells_)) in')],
'D4 one gap in the spells ends their mean, whatever gaps says':[('spells_spec.ml','mean_of q.gaps (single dry)','mean_of 0Z (single dry)')],
'D5 the known years are those of the spells':[('spells_spec.ml','seen_ = used_pairs tests','seen_ = used_pairs (single dry)')],
'D6 the trend is that of zaid':[('fish_spec.ml','trend_of 1Z gaps crit (single whole)','trend_of 1Z gaps crit (single (pick 0Z 1Z (count whole) (if false then whole else whole)))'),],
'D7 dry years are not put into the mean of zaid':[('fish_spec.ml','ratios_of gaps (with_dry dry (beside zaid whole))','ratios_of gaps (with_dry 0Z (beside zaid whole))')],
'D8 a missing score gives a flag of 0':[('fish_spec.ml','good = over score.why (one_if (num score = 100Z))','good = over 0Z (one_if (num score = 100Z))')],
'D9 the mean of rabi is rounded to millionths before its limit':[('fish_spec.ml','(judged unknown 3Z c d rabi)','(judged unknown 3Z c d { top = num (rounded 1_000_000Z rabi); under = 1_000_000Z; lack = rabi.lack })')],
'D10 an area without a line is read as 0':[('slopes_spec.ml','let areas = pick 0Z 15Z n l in','let areas = all_read absent (pick 0Z 15Z n l) in')],
'D11 one crop outside kharif is left out on the slopes too':[('slopes_spec.ml','farmland absent 0Z 4Z n l','farmland absent single 4Z n l')],
'D12 the farmland of the plains stands with the slopes in the lists of the watersheds':[('slopes_spec.ml','shares (put_farms slopes plains)','shares (put_farms plains slopes)')],
}
D['D6 the trend is that of zaid']=[('fish_spec.ml','trend_of 1Z gaps crit (single whole) in','trend_of 1Z gaps crit (single zaid_) in'),('fish_spec.ml','let rabi = ratios_of gaps','let zaid_ = zaid in let rabi = ratios_of gaps')]
# second statement; the third part is the same change in mine.py, for an input with both answers
S={
'S1 an unknown area is no reason':([('slopes_plain.ml','or_else (use_gap l p side k) (why l p)','use_gap l p side k')],None),
'S2 a gap in the third crops is no reason':([('slopes_plain.ml','(or_else (share_gap l (q + 4Z)) (share_gap l (q + 6Z)))','(share_gap l (q + 4Z))')],None),
'S3 kharif also on the slopes':([('slopes_plain.ml','side = 0Z || number_at l 6Z = 0Z','number_at l 6Z = 0Z')],None),
'S4 a mean over an area of 0 is not without an answer':([('slopes_plain.ml','in or_else r (no_answer_if (land_all l side k 7Z n <= 0Z))','in r')],None),
'S5 an unknown sign is no reason in a year':([('spells_plain.ml','or_else (if number_at l 11Z = 1Z then one_reason l p else 0Z) (or_else (weeks_gap','or_else 0Z (or_else (weeks_gap')],None),
'S6 a watershed with an unknown sign is left out':([('spells_plain.ml','&& one_reason l p = 0Z && not','&& not')],None),
'S7 the year uses the test of the count':([('spells_plain.ml','is_drought l (year_place p j) (number_at l 8Z)','is_drought l (year_place p j) (number_at l 7Z)')],None),
'S8 all years count for the mean spell that is given':([('spells_plain.ml','Figure (spells_reason l p, spells_years l p, 1Z)','Figure (spells_reason l p, number_at l 3Z, 1Z)')],None),
'S9 the trend is named before zaid':([('fish_plain.ml','(or_else (is_much l p 2Z).open_ (is_steady l p).open_)','(or_else (is_steady l p).open_ (is_much l p 2Z).open_)')],None),
'S10 dry years never count':([('fish_plain.ml','if number_at l 9Z = 1Z then used_from l r 1Z else quotient_count l r 1Z','quotient_count l r 1Z')],None),
'S11 the good area is any number':([('fish_plain.ml','Figure (r, marked_area m, 1Z) :: score_items','Figure (r, marked_area m, used_area m) :: score_items')],None),
'S12 the number of watersheds is W':([('fish_plain.ml','(Number (used_parts m) :: water_items','(Number w :: water_items')],None),
}
HALF='let halved (e : exact) : exact = '
E={
'E1 a share with no answer is read as 0 too':dict(
  spec=[('steps_spec.ml','absent = 1Z && c.why = 2Z then','absent = 1Z && (c.why = 2Z || c.why = 5Z) then')],
  plain=[('slopes_plain.ml','if why l q = 2Z && number_at l 5Z = 1Z','if (why l q = 2Z || why l q = 5Z) && number_at l 5Z = 1Z')],
  words=[('if Plain.why l q = 2Z && Plain.number_at l 5Z = 1Z','if (Plain.why l q = 2Z || Plain.why l q = 5Z) && Plain.number_at l 5Z = 1Z')],laws=[],
  model=[('absent and c[1] == 2','absent and c[1] in (2, 5)')]),
'E2 a half goes down in the good share':dict(
  spec=[('fish_spec.ml','put (rounded 1_000_000Z (mean_of gaps good))','put (rounded 1Z (halved (mean_of gaps good)))'),('fish_spec.ml','let[@def] put_fish','let[@def] halved (e : exact) : exact = { top = 2_000_000Z * e.top - 1Z; under = 2Z * e.under; lack = e.lack }\nlet[@def] put_fish')],
  plain=[('fish_plain.ml','1_000_000Z * marked_area m, used_area m)','2_000_000Z * marked_area m - 1Z, 2Z * used_area m)')],
  words=[('1_000_000Z * Marked_plain.marked_area m, Marked_plain.used_area m) :: Grid_plain.Figure (r, Marked_plain.marked_area m, 1Z) :: Fish','2_000_000Z * Marked_plain.marked_area m - 1Z, 2Z * Marked_plain.used_area m) :: Grid_plain.Figure (r, Marked_plain.marked_area m, 1Z) :: Fish')],
  laws=None,model=[('return [R(share, 10 ** 6), R(area)]','return [share if share[1] else R((share[0] - F(1, 10 ** 30), 0), 10 ** 6), R(area)]')]),
'E3 a half goes down in the mean shares of rabi and zaid':dict(
  spec=[('fish_spec.ml','put (rounded 1_000_000Z x.rabi) (put (rounded 1_000_000Z x.zaid)','put (rounded 1Z (halved x.rabi)) (put (rounded 1Z (halved x.zaid))'),('fish_spec.ml','let[@def] rec put_ponds','let[@def] halved (e : exact) : exact = { top = 2_000_000Z * e.top - 1Z; under = 2Z * e.under; lack = e.lack }\nlet[@def] rec put_ponds')],
  plain=[('fish_plain.ml','1_000_000Z * water_top l p 1Z, water_under l p 1Z)','2_000_000Z * water_top l p 1Z - 1Z, 2Z * water_under l p 1Z)'),('fish_plain.ml','1_000_000Z * water_top l p 2Z, water_under l p 2Z)','2_000_000Z * water_top l p 2Z - 1Z, 2Z * water_under l p 2Z)')],
  words=[('1_000_000Z * Fish_plain.water_top l p 1Z, Fish_plain.water_under l p 1Z)','2_000_000Z * Fish_plain.water_top l p 1Z - 1Z, 2Z * Fish_plain.water_under l p 1Z)'),('1_000_000Z * Fish_plain.water_top l p 2Z, Fish_plain.water_under l p 2Z)','2_000_000Z * Fish_plain.water_top l p 2Z - 1Z, 2Z * Fish_plain.water_under l p 2Z)')],
  laws=None,model=[('(R(r[3], 10 ** 6), R(r[4], 10 ** 6), R(r[5]))','(*[q if q[1] else R((q[0] - F(1, 10 ** 2000), 0), 10 ** 6) for q in r[3:5]], R(r[5]))')]),
'E4 a mean share of rabi or zaid is given as at most all':dict(
  spec=[('fish_spec.ml','put (rounded 1_000_000Z x.rabi) (put (rounded 1_000_000Z x.zaid)','put (rounded 1Z (halved x.rabi)) (put (rounded 1Z (halved x.zaid))'),('fish_spec.ml','let[@def] rec put_ponds','let[@def] halved (e : exact) : exact = { top = (if e.under < e.top then 1_000_000Z * e.under else 1_000_000Z * e.top); under = e.under; lack = e.lack }\nlet[@def] rec put_ponds')],
  plain=[('fish_plain.ml',f'1_000_000Z * water_top l p {s}Z, water_under',f'(if water_under l p {s}Z < water_top l p {s}Z then 1_000_000Z * water_under l p {s}Z else 1_000_000Z * water_top l p {s}Z), water_under') for s in (1,2)],
  words=[(f'1_000_000Z * Fish_plain.water_top l p {s}Z, Fish_plain.water_under',f'(if Fish_plain.water_under l p {s}Z < Fish_plain.water_top l p {s}Z then 1_000_000Z * Fish_plain.water_under l p {s}Z else 1_000_000Z * Fish_plain.water_top l p {s}Z), Fish_plain.water_under') for s in (1,2)],
  laws=None,model=[('(R(r[3], 10 ** 6), R(r[4], 10 ** 6), R(r[5]))','(*[q if q[1] else R((min(q[0], 1), 0), 10 ** 6) for q in r[3:5]], R(r[5]))')]),
'E5 with often = 0 droughts are frequent also when no weeks are known':dict(
  spec=[('spells_spec.ml','let frequent = judged q.unknown 5Z q.often 1Z count_ in','let frequent = (if q.often = 0Z then known 1Z else judged q.unknown 5Z q.often 1Z count_) in')],
  plain=[('spells_plain.ml','{ open_ = droughts_reason l p; met = number_at l 9Z <= marked_area (droughts l p) }','{ open_ = (if number_at l 9Z = 0Z then 0Z else droughts_reason l p); met = number_at l 9Z = 0Z || number_at l 9Z <= marked_area (droughts l p) }')],
  words=[('{ Marked_plain.open_ = Spells_plain.droughts_reason l p; met = Plain.number_at l 9Z <= Marked_plain.marked_area (Spells_plain.droughts l p) }','{ Marked_plain.open_ = (if Plain.number_at l 9Z = 0Z then 0Z else Spells_plain.droughts_reason l p); met = Plain.number_at l 9Z = 0Z || Plain.number_at l 9Z <= Marked_plain.marked_area (Spells_plain.droughts l p) }')],
  laws=None,model=[('for c, limit in ((count, often), (m, spell)))','for c, limit in (((0, 0) if not often else count, often), (m, spell)))')]),
'E6 with spell = 0 dry spells are long also when none is known':dict(
  spec=[('spells_spec.ml','let long = judged q.unknown 5Z q.spell 1Z spells_ in','let long = (if q.spell = 0Z then known 1Z else judged q.unknown 5Z q.spell 1Z spells_) in')],
  plain=[('spells_plain.ml','{ open_ = spells_reason l p; met = number_at l 10Z * spells_years l p <= spells_sum l p }','{ open_ = (if number_at l 10Z = 0Z then 0Z else spells_reason l p); met = number_at l 10Z = 0Z || number_at l 10Z * spells_years l p <= spells_sum l p }')],
  words=[('{ Marked_plain.open_ = Spells_plain.spells_reason l p; met = Plain.number_at l 10Z * Spells_plain.spells_years l p <= Spells_plain.spells_sum l p }','{ Marked_plain.open_ = (if Plain.number_at l 10Z = 0Z then 0Z else Spells_plain.spells_reason l p); met = Plain.number_at l 10Z = 0Z || Plain.number_at l 10Z * Spells_plain.spells_years l p <= Spells_plain.spells_sum l p }')],
  laws=None,model=[('for c, limit in ((count, often), (m, spell)))','for c, limit in ((count, often), ((0, 0) if not spell else m, spell)))')]),
'E7 the trend is that of the first ten years':dict(
  spec=[('fish_spec.ml','crit (single whole) in','crit (single (first_cells 10Z whole)) in')],
  plain=[('fish_plain.ml','y = -1Z; y_step = 0Z; n = number_at l 3Z }','y = -1Z; y_step = 0Z; n = (if 10Z < number_at l 3Z then 10Z else number_at l 3Z) }')],
  words=[],laws=None,model=[('trend(whole, gaps, crit)','trend(whole[:10], gaps, crit)')]),
'E8 the mean of rabi is that of the first ten years':dict(
  spec=[('fish_spec.ml','(with_dry dry (beside rabi whole))','(with_dry dry (beside (first_cells 10Z rabi) whole))')],plain=[],words=[],laws=None,
  model=[('ratios(list(zip(rabi, whole)), gaps, dry)','ratios(list(zip(rabi, whole))[:10], gaps, dry)')]),
'E9 a watershed with the area 0 is used also when its share is missing (299)':dict(
  spec=[('slopes_spec.ml','let[@def] rec put_means','let[@def] rec no_land (l : cell list) (areas : cell list) : cell list =\n  match l, areas with x :: l, y :: areas -> (if y.why = 0Z && num y = 0Z then known 0Z else x) :: no_land l areas | _ -> []\nlet[@def] rec put_means'),
        ('slopes_spec.ml','(mean_of gaps (beside shares areas))','(mean_of gaps (beside (no_land shares areas) areas))'),('slopes_spec.ml','(used_pairs (beside shares areas))','(used_pairs (beside (no_land shares areas) areas))')],
  plain=[('slopes_plain.ml','or_else (use_gap l p side k) (why l p)','if why l p = 0Z && number_at l p = 0Z then 0Z else or_else (use_gap l p side k) (why l p)')],
  words=[('(Plain.or_else (Slopes_plain.use_gap l p side k) (Plain.why l p))','(if Plain.why l p = 0Z && Plain.number_at l p = 0Z then 0Z else Plain.or_else (Slopes_plain.use_gap l p side k) (Plain.why l p))')],
  laws=None,model=[('means += [mean([(r[1 + side][k] if k < 3 else f[side], r[0])','means += [mean([((0, 0) if r[0] == (0, 0) else r[1 + side][k] if k < 3 else f[side], r[0])')]),
'E10 a watershed with the area 0 is used also when its flag is missing (320)':dict(
  spec=[('fish_spec.ml','let good = beside (flags l) areas in','let good = beside (no_land (flags l) areas) areas in'),('fish_spec.ml','let[@def] put_fish','let[@def] rec no_land (l : cell list) (areas : cell list) : cell list =\n  match l, areas with x :: l, y :: areas -> (if y.why = 0Z && num y = 0Z && x.why <> 0Z then known 0Z else x) :: no_land l areas | _ -> []\nlet[@def] put_fish')],
  plain=[('fish_plain.ml','{ lack_ = or_else (fish_reason l p) (why l p); marked = is_good l p;','{ lack_ = (if why l p = 0Z && number_at l p = 0Z then 0Z else or_else (fish_reason l p) (why l p)); marked = is_good l p;')],
  words=[('{ Marked_plain.lack_ = Plain.or_else (Fish_plain.fish_reason l p) (Plain.why l p); marked = Fish_plain.is_good','{ Marked_plain.lack_ = (if Plain.why l p = 0Z && Plain.number_at l p = 0Z then 0Z else Plain.or_else (Fish_plain.fish_reason l p) (Plain.why l p)); marked = Fish_plain.is_good')],
  laws=None,model=[('parts = [(r[2], r[0]) for r in rows]; share','parts = [((0, 0) if r[0] == (0, 0) and r[2][1] else r[2], r[0]) for r in rows]; share')]),
'E11 with weeks = 0 and at least, a year with unknown weeks counts':dict(
  spec=[('steps_spec.ml',': cell = over c.why (one_if',': cell = if limit = 0Z && above <> 1Z then known 1Z else over c.why (one_if')],
  plain=[],words=[],laws=None,model=[('test([test(c, enough(edge)) for c in sums], gaps)','')]),
'E12 the two tests of the weeks are taken for each other':dict(
  spec=[('spells_spec.ml','(all_tested q.later q.weeks weeks)','(all_tested q.edge q.weeks weeks)'),('spells_spec.ml','(all_tested q.edge q.weeks (weeks_in','(all_tested q.later q.weeks (weeks_in')],
  plain=[],words=[],laws=None,model=[('enough(edge)','enough(LATER)'),('enough(later)','enough(edge)'),('enough(LATER)','enough(later)')]),
}
E['E11 with weeks = 0 and at least, a year with unknown weeks counts']['model']=[('def test(c, holds): return NO(c[1]) if c[1]','def test(c, holds, sure=0): return (1, 0) if sure else NO(c[1]) if c[1]'),('test(c, enough(edge))','test(c, enough(edge), not weeks and not edge)'),('test(r[1][j], enough(later))','test(r[1][j], enough(later), not weeks and not later)')]
STATE1=('spells_laws.ml','judged_is q.unknown 5Z q.often 1Z f c1; judged_is q.unknown 5Z q.spell 1Z g c2; let s1 = judged q.unknown 5Z q.often 1Z f in')
def state(cond,c): return f'is_state_of_def q.unknown {c} (known 1Z); is_true_def {c}; flag_def true; over_def 0Z 1Z; (if {cond} then () else '
E['E5 with often = 0 droughts are frequent also when no weeks are known']['laws']=[('spells_laws.ml','judged_is q.unknown 5Z q.often 1Z f c1;',state('q.often = 0Z','c1')+'judged_is q.unknown 5Z q.often 1Z f c1);'),('spells_laws.ml','let s1 = judged q.unknown 5Z q.often 1Z f in','let s1 = (if q.often = 0Z then known 1Z else judged q.unknown 5Z q.often 1Z f) in')]
E['E6 with spell = 0 dry spells are long also when none is known']['laws']=[('spells_laws.ml','judged_is q.unknown 5Z q.spell 1Z g c2;',state('q.spell = 0Z','c2')+'judged_is q.unknown 5Z q.spell 1Z g c2);'),('spells_laws.ml','let s2 = judged q.unknown 5Z q.spell 1Z g in','let s2 = (if q.spell = 0Z then known 1Z else judged q.unknown 5Z q.spell 1Z g) in')]
FIRST='''let rec (first_column @ total) (l : word list) (p : t) (step : t) (n : {n : t | 0Z <= n}) (m : {m : t | 0Z <= m}) (c : {c : cell list | in_column l p step n c}) : {u : unit | in_column l p step (if m < n then m else n) (first_cells m c)} =
  in_column_def l p step n c; first_cells_def m c; in_column_def l p step (if m < n then m else n) (first_cells m c);
  match c with [] -> () | _ :: more -> if m = 0Z then () else first_column l (p + step) step (n - 1Z) (m - 1Z) more
[@@decreases n]
let rec (first_fit @ total) (low : t) (high : t) (m : {m : t | 0Z <= m}) (c : {c : cell list | are_cells low high c}) : {u : unit | are_cells low high (first_cells m c)} =
  are_cells_def low high c; first_cells_def m c; are_cells_def low high (first_cells m c); match c with [] -> () | _ :: more -> if m = 0Z then () else first_fit low high (m - 1Z) more
'''
E['E7 the trend is that of the first ten years'].update(laws=[('fish_laws.ml','(* {1 Years without water} *)\n','(* {1 Years without water} *)\n'+FIRST),
 ('fish_laws.ml','x_at_def r 1Z; single_is l r 1Z w; turns_is l r 1Z gaps crit (single w);','x_at_def r 1Z; first_column l (p + 6Z) 6Z (number_at l 3Z) 10Z w; let w10 = first_cells 10Z w in single_is l r 1Z w10; turns_is l r 1Z gaps crit (single w10);'),
 ('fish_laws.ml','let g = trend_of 1Z gaps crit (single w) in','let g = trend_of 1Z gaps crit (single w10) in')],
 words=[('y = -1Z; y_step = 0Z; n = Plain.number_at l 3Z })} = Fish_plain.whole','y = -1Z; y_step = 0Z; n = (if 10Z < Plain.number_at l 3Z then 10Z else Plain.number_at l 3Z) })} = Fish_plain.whole')])
del E['E8 the mean of rabi is that of the first ten years']
E['E8 the means of rabi and zaid are those of the first ten years']=dict(
  spec=[('fish_spec.ml',f'(beside {s} whole)',f'(beside (first_cells 10Z {s}) (first_cells 10Z whole))') for s in ('rabi','zaid')],
  plain=[('fish_plain.ml','y = p + 6Z; y_step = 6Z; n = number_at l 3Z }','y = p + 6Z; y_step = 6Z; n = (if 10Z < number_at l 3Z then 10Z else number_at l 3Z) }')],
  words=[('y = p + 6Z; y_step = 6Z; n = Plain.number_at l 3Z }','y = p + 6Z; y_step = 6Z; n = (if 10Z < Plain.number_at l 3Z then 10Z else Plain.number_at l 3Z) }')],
  model=[('ratios(list(zip(rabi, whole)), gaps, dry), ratios(list(zip(zaid, whole)), gaps, dry)','ratios(list(zip(rabi, whole))[:10], gaps, dry), ratios(list(zip(zaid, whole))[:10], gaps, dry)')],
  laws=[('fish_laws.ml','(* {1 Years without water} *)\n','(* {1 Years without water} *)\n'+FIRST),
   ('fish_laws.ml','{c : cell list | in_column l (p + 2Z * season) 6Z (number_at l 3Z) c}) (b : {c : cell list | in_column l (p + 6Z) 6Z (number_at l 3Z) c &&','{c : cell list | in_column l (p + 2Z * season) 6Z (if 10Z < number_at l 3Z then 10Z else number_at l 3Z) c}) (b : {c : cell list | in_column l (p + 6Z) 6Z (if 10Z < number_at l 3Z then 10Z else number_at l 3Z) c &&'),
   ('fish_laws.ml','water_is l p 1Z a w; water_is l p 2Z b w;','let y = number_at l 3Z in first_column l (p + 2Z) 6Z y 10Z a; first_column l (p + 4Z) 6Z y 10Z b; first_column l (p + 6Z) 6Z y 10Z w; first_fit 0Z 100_000_000_000_000Z 10Z w; let a10 = first_cells 10Z a in let b10 = first_cells 10Z b in let w10 = first_cells 10Z w in water_is l p 1Z a10 w10; water_is l p 2Z b10 w10;'),
   ('fish_laws.ml','(with_dry dry (beside a w))','(with_dry dry (beside a10 w10))'),('fish_laws.ml','(with_dry dry (beside b w))','(with_dry dry (beside b10 w10))')])
E['E2 a half goes down in the good share']['laws']=[('fish_laws.ml','let (fish_put @ total)','''let (half_put @ total) (gaps : t) (l : pair list) (m : {m : part list | are_parts l m}) (r : t option list) (items : {i : item list | is_written r i}) :
    {u : unit | is_written (put (rounded 1Z (halved (mean_of gaps l))) r) (Figure (or_else (parts_reason gaps m) (no_answer_if (used_area m <= 0Z)), 2_000_000Z * marked_area m - 1Z, 2Z * used_area m) :: items)} =
  parts_sum l m; parts_reasons gaps l m; let why = why_pairs gaps l in mean_of_def gaps l; answered_is why (0Z < y_sum l) (product_sum l) (y_sum l); no_answer_if_def (not (0Z < y_sum l)); no_answer_if_def (used_area m <= 0Z);
  halved_def (mean_of gaps l); rounded_put 1Z (halved (mean_of gaps l)) (or_else why (no_answer_if (used_area m <= 0Z))) (2_000_000Z * marked_area m - 1Z) (2Z * used_area m) r items
let (fish_put @ total)'''),('fish_laws.ml','share_put gaps good m (put','half_put gaps good m (put')]
def seasons(top,under): 
    L=[]
    for s,x,r,i in ((2,'zaid','r1','i1'),(1,'rabi','r2','i2')):
        L.append(('fish_laws.ml',f'rounded_put 1_000_000Z x.{x} (water_reason l p {s}Z) (water_top l p {s}Z) (water_under l p {s}Z) {r} {i}',f'halved_def x.{x}; rounded_put 1Z (halved x.{x}) (water_reason l p {s}Z) ({top(s)}) ({under(s)}) {r} {i}'))
    return L+[('fish_laws.ml','put (rounded 1_000_000Z x.zaid) r1','put (rounded 1Z (halved x.zaid)) r1'),('fish_laws.ml','1_000_000Z * water_top l p 2Z, water_under l p 2Z) :: i1',f'{top(2)}, {under(2)}) :: i1')]
E['E3 a half goes down in the mean shares of rabi and zaid']['laws']=seasons(lambda s:f'2_000_000Z * water_top l p {s}Z - 1Z',lambda s:f'2Z * water_under l p {s}Z')
E['E4 a mean share of rabi or zaid is given as at most all']['laws']=seasons(lambda s:f'(if water_under l p {s}Z < water_top l p {s}Z then 1_000_000Z * water_under l p {s}Z else 1_000_000Z * water_top l p {s}Z)',lambda s:f'water_under l p {s}Z')
E['E10 a watershed with the area 0 is used also when its flag is missing (320)']['laws']=[('fish_laws.ml','are_parts (beside (flags s) areas) (good_parts','are_parts (beside (no_land (flags s) areas) areas) (good_parts'),
 ('fish_laws.ml','let b = flags s in flags_def s; beside_def b areas; are_ponds_def','let b0 = flags s in let b = no_land b0 areas in flags_def s; no_land_def b0 areas; beside_def b areas; are_ponds_def'),
 ('fish_laws.ml','part_is (fish_reason l p) (is_good l p) y (number_at l p); goods_are','''part_is (fish_reason l p) (is_good l p) y (number_at l p); over_def (fish_reason l p) (flag (is_good l p)); missing_def (fish_reason l p); known_def (flag (is_good l p)); known_def 0Z; num_def (known 0Z);
    let z = { x = known 0Z; y } in let zp = { lack_ = 0Z; marked = is_good l p; area = number_at l p } in is_part_def z zp; gap_of_def z; is_part_def { x = x.good; y } zp; gap_of_def { x = x.good; y }; num_def x.good; flag_def (is_good l p); or_else_def (fish_reason l p) y.why; goods_are'''),
 ('fish_laws.ml','let good = beside (flags s) areas in let m','let good = beside (no_land (flags s) areas) areas in let m')]
G=lambda k:f'(if number_at l 6Z = 0Z && number_at l {k}Z <> 1Z then 0Z else weeks_gap l q)'
E['E11 with weeks = 0 and at least, a year with unknown weeks counts'].update(
 plain=[('spells_plain.ml','{ lack_ = weeks_gap l q; marked = is_drought l q (number_at l 7Z)','{ lack_ = '+G(7)+'; marked = is_drought l q (number_at l 7Z)'),('spells_plain.ml','(or_else (weeks_gap l (year_place p j)) (why l p))','(or_else (if number_at l 6Z = 0Z && number_at l 8Z <> 1Z then 0Z else weeks_gap l (year_place p j)) (why l p))')],
 words=[('{ Marked_plain.lack_ = Spells_plain.weeks_gap l q;','{ Marked_plain.lack_ = (if Plain.number_at l 6Z = 0Z && Plain.number_at l 7Z <> 1Z then 0Z else Spells_plain.weeks_gap l q);'),('(Plain.or_else (Spells_plain.weeks_gap l (Spells_plain.year_place p j)) (Plain.why l p))','(Plain.or_else (if Plain.number_at l 6Z = 0Z && Plain.number_at l 8Z <> 1Z then 0Z else Spells_plain.weeks_gap l (Spells_plain.year_place p j)) (Plain.why l p))')],
 laws=[('spells_laws.ml','{c : cell | is_at l q c}) (b : {c : cell | is_at l (q + 2Z) c}) :','{c : cell | is_at l q c && (c.why <> 0Z || 0Z <= num c)}) (b : {c : cell | is_at l (q + 2Z) c && (c.why <> 0Z || 0Z <= num c)}) :')])
for k in ('E7 the trend is that of the first ten years','E8 the means of rabi and zaid are those of the first ten years'): E[k]['laws'].append(('fish_laws.ml','let (pond_is @ total) (l : word list)','let (pond_is @ total) (l : {l : word list | 0Z <= number_at l 3Z})'))
E['E9 a watershed with the area 0 is used also when its share is missing (299)']['laws']=[
 ('slopes_laws.ml','{u : unit | let e = beside c areas in used_pairs e =','{u : unit | let e = beside (no_land c areas) areas in used_pairs e ='),
 ('slopes_laws.ml','let e = beside c areas in beside_def c areas; are_uses_def','let c0 = no_land c areas in let e = beside c0 areas in no_land_def c areas; beside_def c0 areas; are_uses_def'),
 ('slopes_laws.ml','let h = { x; y } in gap_of_def h;','let h = { x = (if y.why = 0Z && num y = 0Z then known 0Z else x); y } in gap_of_def h; known_def 0Z; num_def (known 0Z);'),
 ('slopes_laws.ml','(mean_of (number_at l 4Z) (beside c areas))','(mean_of (number_at l 4Z) (beside (no_land c areas) areas))'),
 ('slopes_laws.ml','let e = beside c areas in is_use_def','let e = beside (no_land c areas) areas in is_use_def'),
 ('slopes_laws.ml','(Some (used_pairs (beside c areas)) :: r)','(Some (used_pairs (beside (no_land c areas) areas)) :: r)')]
_k='E10 a watershed with the area 0 is used also when its flag is missing (320)'
E[_k]['laws']=[(f,o,n.replace('let z = {','is_good_def l p; fish_reason_def l p; is_true_def (is_much l p 1Z); is_true_def (is_much l p 2Z); is_true_def (is_steady l p); or_else_def (is_much l p 2Z).open_ (is_steady l p).open_; or_else_def (is_much l p 1Z).open_ (or_else (is_much l p 2Z).open_ (is_steady l p).open_); let z = {',1)) for f,o,n in E[_k]['laws']]
