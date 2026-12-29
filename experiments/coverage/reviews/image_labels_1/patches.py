L='image_labels/'; W='watershed_texts/'; I='images/'; P={}
def p(id, note, *edits, **k): P[id] = dict(note=note, edits=edits, **k)
S,Y,V,C,T,G,X=L+'step_spec.ml',L+'year_spec.ml',L+'vote_spec.ml',L+'centre_spec.ml',L+'tree_spec.ml',L+'image_spec.ml',L+'index.ml'; WA=L+'water_spec.ml'
R=L+'run.ml'; SC=W+'scan.ml'; WR=W+'writing.ml'; PR=W+'program.ml'; BS=L+'build.sh'
# {1 In the code alone}
q='= Question_spec.reply l'
p('A1','quick_reply asks question 8 with gap 2 when it is 1',(X,') = Question_spec.reply l',') = Question_spec.reply l'),(X,'} = Question_spec.reply l','} = match l with a :: Word (Some 1Z) :: r when (match a with Word (Some 8Z) -> true | _ -> false) -> Question_spec.reply (a :: Word (Some 2Z) :: r) | _ -> Question_spec.reply l')) if 0 else p('A1','quick_reply asks question 8 with gap 2 when it is 1',(X,'} = Question_spec.reply l','} = match l with Word (Some 8Z) :: Word (Some 1Z) :: r -> Question_spec.reply (Word (Some 8Z) :: Word (Some 2Z) :: r) | _ -> Question_spec.reply l'))
p('A2','quick_reply never ends',(X,'let (quick_reply @ total)','let rec (quick_reply @ total)'),(X,'} = Question_spec.reply l','} = quick_reply l'))
p('A3','quick_reply promises nothing and gives 2',(X,'{r : t option list | r === Question_spec.reply l} = Question_spec.reply l','t option list = Cell_spec.refuse 2Z'))
p('A4','a form feed is a blank for the scan',(SC,'c = 9 || c = 13 then','c = 9 || c = 13 || c = 12 then'))
p('A5','a small m is missing',(SC,'else if c = 77 then','else if c = 77 || c = 109 then'))
p('A6','a plus is a minus',(SC,'else if c = 45 then','else if c = 45 || c = 43 then'))
p('A7','two minus signs are one',(SC,'Digits (v, _) -> let g = Minus (Bigint.sub 0Z v) in ghost_ (is_front_def g (c :: w)); g |','Digits (v, _) -> let g = Minus (Bigint.sub 0Z v) in ghost_ (is_front_def g (c :: w)); g | Minus v -> Minus v |'))
p('A8','a missing value is written as 0',(WR,'match v with None -> 77 :: rest','match v with None -> 48 :: rest'))
p('A9','no blank behind a missing value',(WR,'| _ -> value v (32 :: line later)','| _ -> (match v with None -> value v (line later) | _ -> value v (32 :: line later))'))
p('A10','the line behind a line feed is read from the feed on',(PR,'Line (t, { from = e + 1 })','Line (t, { from = e })'))
p('A11','run.ml: an input of more than 400,000,000 characters is read as empty',(R,'In_channel.input_all in','In_channel.input_all in let s = if String.length s > 400_000_000 then "" else s in'),full=1)
p('A12','run.ml: a failure while OUT is closed is not told',(R,'close_out ch;','close_out_noerr ch;'),full=1)
p('A13','run.ml: OUT is opened before the lines are made',(R,'let b = lines s in\n      let ch = open_out_bin out in','let ch = open_out_bin out in\n      let b = lines s in'),full=1)
p('A14','run.ml: a carriage return at the very end of the input is a line of its own',(R,'let b = lines s in','let b = lines s in if String.length s > 1 && s.[String.length s - 1] = \'\\r\' && s.[String.length s - 2] = \'\\n\' then Buffer.truncate b (Buffer.length b - 2);'),full=1)
# {1 In the definition, which is the code}
p('B1','skip looks up the need for all votes',(V,'Figure_spec.number_in needs c in','Figure_spec.number_in needs n in'))
p('B2','sure: open only when need < yes + missing',(V,'yes < need && need <= yes + missing','yes < need && need < yes + missing'))
p('B3','last: a dropped label is not counted',(S,'(if state = 2Z || state = 4Z then i else last)','(if state = 2Z then i else last)'))
p('B4','a step that is not asked has a distance',(S,'if state = 1Z || state = 2Z then Some (v','if state <= 2Z then Some (v'))
p('B5','101 steps are taken in question 7',(Y,'n + 3Z <= 100Z && m <= 100Z','n + 3Z <= 100Z && m <= 101Z'))
p('B6','the last of two centres that are as near',(C,'if f.far < this.far then later','if f.far <= this.far then later'))
p('B7','the next centre can have the class of the answer',(C,'nearest_in series (f.its_kind :: leave) 1Z l','nearest_in series leave (1Z + f.at_place) l'))
p('B8','least may be up to 1,000 for any series',(C,'from_to 1Z least n','from_to 1Z least 1_000Z'))
p('B9','dry works on rabi too',(WA,'limit = 1Z; to_ = 3Z; drop = false','limit = 1Z; to_ = 3Z; drop = dry = 1Z'))
p('B10','glc1 is taken for y = last',(T,'if q.y + 1Z <= q.last_glc','if q.y <= q.last_glc'))
p('B11','a month without a class is without water, also when images were there',(G,'if u.why_not = 1Z then Some 0Z','if u.why_not <> 0Z then Some 0Z'))
p('B12','wet index of the bands 3 and 4',(G,'Value_spec.difference 1Z x.b3 x.b8','Value_spec.difference 1Z x.b3 x.b4'))
p('B13','questions 7 to 9: the class of an image is not checked when no radar is given',(G,'else if not (Class_spec.are_classes x.world) then 18Z','else if not (Class_spec.are_classes x.world) && 0Z < r then 18Z'))
p('B14','the year of trees is without its last day',(Y,'usual_in zone (year_window q.y)','usual_in zone (label_year q.y)'))
# {1 Everywhere alike}
YL,YP,IL,IP,H,M=L+'year_laws.ml',L+'year_plain.ml',L+'image_laws.ml',L+'image_plain.ml',L+'heart_laws.ml',L+'model.py'
PL,PLN,CS=W+'place_laws.ml',W+'plain.ml',W+'cell_spec.ml'
p('E1','the half of a millionth of an index goes down and not up',
 (CS,'(2Z * a + b) / (2Z * b)','(2Z * a + b - 1Z) / (2Z * b)'),
 (PLN,'2Z * p - q < 2Z * (r * q) && 2Z * (r * q) <= 2Z * p + q','2Z * p - q <= 2Z * (r * q) && 2Z * (r * q) < 2Z * p + q'),
 (BS,'2Z * p - q < 2Z * (r * q) && 2Z * (r * q) <= 2Z * p + q','2Z * p - q <= 2Z * (r * q) && 2Z * (r * q) < 2Z * p + q'),
 *[(f,'(1_000_000Z * (x - y)) < (2Z','(1_000_000Z * (x - y)) <= (2Z') for f in (IP,BS,IL)],
 (M,'math.floor(F(10 ** 6 * (x[plus] - x[minus]), x[plus] + x[minus]) + F(1, 2))','math.ceil(F(10 ** 6 * (x[plus] - x[minus]), x[plus] + x[minus]) - F(1, 2))'))
c='(k + (if y = 2_199Z then 6Z else 12Z))'
p('E2','the year of 2199 (questions 7 and 8) ends with December, as rule_1.md has no day behind it',
 (G,'short_window (count_of y 7Z) (count_of (y + 1Z) 7Z)','short_window (count_of y 7Z) (if y = 2_199Z then count_of (y + 1Z) 1Z else count_of (y + 1Z) 7Z)'),
 (YP,'all_but_last (number_at l 2Z) k (k + 12Z)','all_but_last (number_at l 2Z) k (k + (if number_at l 1Z = 2_199Z then 6Z else 12Z))'),
 (YP,'(all_but_last zone k (k + 12Z))','(all_but_last zone k (k + (if number_at l 3Z = 2_199Z then 6Z else 12Z)))'),
 (BS,'Image_plain.all_but_last (Plain.number_at l 2Z) k (k + 12Z)','Image_plain.all_but_last (Plain.number_at l 2Z) k (k + (if Plain.number_at l 1Z = 2_199Z then 6Z else 12Z))'),
 (BS,'(Image_plain.all_but_last zone k (k + 12Z))','(Image_plain.all_but_last zone k (k + (if Plain.number_at l 3Z = 2_199Z then 6Z else 12Z)))'),
 (IL,'same_span (all_but_last zone (july y) (july y + 12Z)) zone (label_year y)} = label_year_def y; july_is y; july_def y; short_is zone (july y) (july y + 12Z)',
     'same_span (all_but_last zone (july y) (july y + (if y = 2_199Z then 6Z else 12Z))) zone (label_year y)} = label_year_def y; july_is y; july_def y; count_of_def (y + 1Z) 1Z; short_is zone (july y) (july y + (if y = 2_199Z then 6Z else 12Z))'),
 (YL,'all_but_last (number_at l 2Z) k (k + 12Z)','all_but_last (number_at l 2Z) k (k + (if number_at l 1Z = 2_199Z then 6Z else 12Z))'),
 (YL,'all_but_last zone k (k + 12Z)','all_but_last zone k '+c),
 (M,'def year(y, last_day): return','def year(y, last_day):\n    if y == 2199 and not last_day: return datetime.date(2199, 7, 1), datetime.date(2199, 12, 30)\n    return'))
fm=[(f,'four_months true zone','four_months true 0Z') for f in (Y,YL,H)]+[(H,'four_months_def true zone','four_months_def true 0Z')]
p('E3','the months of the radar are those of UTC, whatever the zone',*fm,(YP,'radar_months l zone k [','radar_months l 0Z k ['),(BS,'Year_plain.radar_months l zone k [','Year_plain.radar_months l 0Z k ['),
 (YL,'radar_four l w zone k r; wet','radar_four l w 0Z k r; wet'),(YL,'a_four_def true l w zone k first','a_four_def true l w 0Z k first'),(YL,'radar_months_one l zone k [','radar_months_one l 0Z k ['),
 (YL,'{u : unit | a_four true l w zone k (four_months true 0Z k','{u : unit | a_four true l w zone k (four_months true zone k'),(YL,'let v = four_months true 0Z k im in','let v = four_months true zone k im in'),
 (M,'between(radar, zone, *month','between(radar, 0, *month'))
wm=[(f,f'four_months false zone (k + {n}Z)',f'four_months false 0Z (k + {n}Z)') for f in (Y,YL,H) for n in (4,8)]
p('E4','the months of Dynamic World are those of UTC, whatever the zone',*wm,*[(H,f'four_months_def false zone (k + {n}Z)',f'four_months_def false 0Z (k + {n}Z)') for n in (4,8)],
 *[(YP,f'wet_months w zone (k + {n}Z) [',f'wet_months w 0Z (k + {n}Z) [') for n in (4,8)],*[(BS,f'Year_plain.wet_months w zone (k + {n}Z) [',f'Year_plain.wet_months w 0Z (k + {n}Z) [') for n in (4,8)],
 *[(YL,a+f' zone (k + {n}Z)',a+f' 0Z (k + {n}Z)') for n in (4,8) for a in ('wet_four l w','a_four_def false l w')],*[(YL,f'wet_months_one w zone (k + {n}Z) [',f'wet_months_one w 0Z (k + {n}Z) [') for n in (4,8)],
 (M,'wet(between(world, zone, *month','wet(between(world, 0, *month'))
p('E5','the wet index of question 8 is that of the year in UTC',(Y,'top_index true zone (label_year y)','top_index true 0Z (label_year y)'),(YL,'top_index true zone (label_year y)','top_index true 0Z (label_year y)'),(H,'top_index true zone (label_year y)','top_index true 0Z (label_year y)'),
 (YP,'top_say l true (all_but_last zone k (k','top_say l true (all_but_last 0Z k (k'),(BS,'Image_plain.top_say l true (Image_plain.all_but_last zone k (k','Image_plain.top_say l true (Image_plain.all_but_last 0Z k (k'),
 (YL,'let s = all_but_last zone k (k + 12Z) in label_year_is zone y; top_told l true s zone (label_year y) p n','let s = all_but_last 0Z k (k + 12Z) in label_year_is 0Z y; top_told l true s 0Z (label_year y) p n'),(YL,'top_one l true (all_but_last zone k','top_one l true (all_but_last 0Z k'),
 (M,'index = largest(between(scenes, zone,','index = largest(between(scenes, 0,'))
p('E6','with bands = skip GLC is out when both of its classes are missing',
 (T,'then vote_of q.glc0 trees_glc :: (if q.y + 1Z <= q.last_glc then [ vote_of q.glc1 trees_glc ] else []) else []','then (let one = vote_of q.glc0 trees_glc in let more = if q.y + 1Z <= q.last_glc then [ vote_of q.glc1 trees_glc ] else [] in if q.bands = 1Z && one === None && (q.y = q.last_glc || vote_of q.glc1 trees_glc === None) then [] else one :: more) else []'),
 (L+'tree_plain.ml','then [ one ] else [ one; two ]','then (if number_at l 11Z = 1Z && is_gone one then [] else [ one ]) else if number_at l 11Z = 1Z && is_gone one && is_gone two then [] else [ one; two ]'),
 (BS,'then [ one ] else [ one; two ]','then (if Plain.number_at l 11Z = 1Z && Row_plain.is_gone one then [] else [ one ]) else if Plain.number_at l 11Z = 1Z && Row_plain.is_gone one && Row_plain.is_gone two then [] else [ one; two ]'),
 (L+'tree_laws.ml','vote_is q.glc1 51Z 92Z 51Z\n','vote_is q.glc1 51Z 92Z 51Z; is_gone_def (votes_for_trees q.glc0 51Z 92Z 51Z); is_gone_def (votes_for_trees q.glc1 51Z 92Z 51Z)\n'),
 (M,'if y + i <= last]\n','if y + i <= last]\n    if bands == SKIP and not any(v is not None for v in glc): glc = []\n'))
p('A1','quick_reply asks question 8 with gap 2 when it is 1',(X,'} = Question_spec.reply l','} = match l with (Word (Some k)) :: (Word (Some g)) :: r -> if k = 8Z && g = 1Z then Question_spec.reply (Word (Some 8Z) :: Word (Some 2Z) :: r) else Question_spec.reply l | _ -> Question_spec.reply l'))
CL=I+'common_laws.ml'; WS=I+'window_spec.ml'; CP=I+'common_plain.ml'; WL=I+'window_laws.ml'
p('E7','every fourth year is a leap year, also 2100',(WS,'(y mod 4Z = 0Z && y mod 100Z <> 0Z) || y mod 400Z = 0Z','y mod 4Z = 0Z'),(WS,' - ((y - 1Z) / 100Z - 19Z) + ((y - 1Z) / 400Z - 4Z)',''),
 (CP,'if y mod 100Z = 0Z then (if y mod 400Z = 0Z then 29Z else 28Z) else if y mod 4Z','if y mod 4Z'),(BS,'if y mod 100Z = 0Z then (if y mod 400Z = 0Z then 29Z else 28Z) else if y mod 4Z','if y mod 4Z'),
 (CL,'(if y mod 100Z = 0Z then y mod 400Z = 0Z else y mod 4Z = 0Z)','(y mod 4Z = 0Z)'),(CL,'(84_005Z < month_start k) === (26_400Z <= k)','(84_006Z < month_start k) === (26_400Z <= k)'),
 (M,"def between(l, zone, first, last): return [x for x in l if first.toordinal() <= EPOCH + (x[0] + zone * 60_000) // DAY <= last.toordinal()]",
  "def ordinal(d): return d.toordinal() + (d >= datetime.date(2100, 3, 1)) + (d >= datetime.date(2200, 3, 1)) \ndef between(l, zone, first, last): return [x for x in l if ordinal(first) <= EPOCH + (x[0] + zone * 60_000) // DAY <= ordinal(last)]"))
ls='(if state = 2Z || state = 4Z then i else last)'
p('E8','last is the last step that gave another label than the one before',
 (S,ls,'(if (state = 2Z && not (label === Some s.to_)) || state = 4Z then i else last)'),
 (L+'step_plain.ml',ls,'(if (state = 2Z && not (is_value label x.new_)) || state = 4Z then i else last)'),
 (BS,ls,'(if (state = 2Z && not (Row_plain.is_value label x.Step_plain.new_)) || state = 4Z then i else last)'),
 (L+'step_laws.ml','figures (i + 1Z) (label_after label state s) '+ls,'figures (i + 1Z) (label_after label state s) (ghost_ (is_value_def label s.to_); if (state = 2Z && not (label === Some s.to_)) || state = 4Z then i else last)'),
 (L+'step_laws.ml','(label_then label x state) '+ls,'(label_then label x state) (if (state = 2Z && not (is_value label x.new_)) || state = 4Z then i else last)'),
 (H,ls,'(if (state = 2Z && not (label === Some s.to_)) || state = 4Z then i else last)'),
 (M,'v = figures[place - 1]; far = None','v = figures[place - 1]; far = None; before = label'),(M,'last = i if state in (2, 4) else last','last = i if state in (2, 4) and label != before else last'))
B3='value_at l (p + 1Z)'
p('E9','an image has an index only when it has all three bands',
 (G,'if wet then Value_spec.difference 1Z x.b3 x.b8 else Value_spec.difference 1Z x.b8 x.b4','if x.b3 === None || x.b4 === None then None else if wet then Value_spec.difference 1Z x.b3 x.b8 else Value_spec.difference 1Z x.b8 x.b4'),
 (IP,'is_number l i && is_number l j && 0Z','is_number l i && is_number l j && is_number l (p + 1Z) && is_number l (p + 2Z) && 0Z'),
 (BS,'Plain.is_number l i && Plain.is_number l j && 0Z','Plain.is_number l i && Plain.is_number l j && Plain.is_number l (p + 1Z) && Plain.is_number l (p + 2Z) && 0Z'),
 (IL,'value_at_def l i; value_at_def l j;','value_at_def l i; value_at_def l j; value_at_def l (p + 1Z); value_at_def l (p + 2Z);'),
 (M,'for x in l if x[plus] is not None','for x in l if None not in x and x[plus] is not None'))
p('E10','with bands = no, GLC is M when both of its classes are missing',
 (T,'Says (counted q.bands [ 1Z; 1Z ] (glc_votes q)).vote','Says (if q.bands = 0Z && no_of (glc_votes q) = 0Z && yes_of (glc_votes q) = 0Z then None else (counted q.bands [ 1Z; 1Z ] (glc_votes q)).vote)'),
 (L+'tree_plain.ml','Tree','Tree') if 0 else (L+'tree_plain.ml','| _ :: _ -> verdict (number_at l 11Z) (glc_there l) 1Z glc','| _ :: _ -> if number_at l 11Z = 0Z && votes_like (glc_there l) 0Z = 0Z && votes_like (glc_there l) 1Z = 0Z then is_gone glc else verdict (number_at l 11Z) (glc_there l) 1Z glc'),
 (BS,'| _ :: _ -> Vote_plain.verdict (Plain.number_at l 11Z) (Tree_plain.glc_there l) 1Z glc','| _ :: _ -> if Plain.number_at l 11Z = 0Z && Vote_plain.votes_like (Tree_plain.glc_there l) 0Z = 0Z && Vote_plain.votes_like (Tree_plain.glc_there l) 1Z = 0Z then Row_plain.is_gone glc else Vote_plain.verdict (Plain.number_at l 11Z) (Tree_plain.glc_there l) 1Z glc'),
 (L+'tree_laws.ml','verdict q.bands (glc_there l) 1Z v && is_between','(if q.bands = 0Z && votes_like (glc_there l) 0Z = 0Z && votes_like (glc_there l) 1Z = 0Z then is_gone v else verdict q.bands (glc_there l) 1Z v) && is_between'),
 (L+'tree_laws.ml','Vote_laws.verdict_told q.bands [ 1Z; 1Z ] votes 1Z; verdict_vote','Vote_laws.votes_are votes; is_gone_def None; is_between_def 0Z 1Z None; Vote_laws.verdict_told q.bands [ 1Z; 1Z ] votes 1Z; verdict_vote'),
 (M,'count(glc, [1, 1], bands)[0] if glc else OUT','(None if bands == NO and not any(v is not None for v in glc) else count(glc, [1, 1], bands)[0]) if glc else OUT'))
p('E11','sure is open when the missing votes could change it, and the need is not above the number of votes less one (n >= 4)',
 (V,'yes < need && need <= yes + missing then 4Z','yes < need && need <= yes + missing && not (n = 100Z) then 4Z'),
 (L+'vote_plain.ml','votes_like votes 1Z + votes_gone votes < need then','votes_like votes 1Z + votes_gone votes < need || size votes = 100Z then'),
 (BS,'Vote_plain.votes_like votes 1Z + Vote_plain.votes_gone votes < need then','Vote_plain.votes_like votes 1Z + Vote_plain.votes_gone votes < need || Plain.size votes = 100Z then'),
 (M,'if gap == SURE and len(could) == 2','if gap == SURE and len(could) == 2 and n != 100'))
p('E12','a tie of Dynamic World between water and another class is no water',
 (G,'else vote_of u.class_is [ { low = 0Z; high = 0Z } ]','else vote_of u.class_is [ { low = 0Z; high = 0Z } ]')) if 0 else None
p('E12','with drop the label is M also when rabi is not known and kharif has no water (step 2 has gap dry)',
 (WA,'limit = 1Z; to_ = 3Z; drop = false','limit = 1Z; to_ = 3Z; drop = dry = 1Z'),(L+'water_plain.ml','n 2Z; n 4Z; n 1Z; n 3Z; n 0Z;','n 2Z; n 4Z; n 1Z; n 3Z; n dry;'),
 *[(BS,a,b) for a,b in [('XX','XX')] if 0],(M,'([0, 2], 2, 4, 1, 3, 0)','([0, 2], 2, 4, 1, 3, dry)'))
P.pop('E12')
g='(if gap = 3Z then 0Z else gap)'
p('E12','zaid with gap = all counts a missing month as a no',(WA,'season gap 2Z third in','season '+g+' 2Z third in'),(L+'water_plain.ml','verdict gap third 2Z zaid','verdict '+g+' third 2Z zaid'),(BS,'Vote_plain.verdict gap third 2Z zaid','Vote_plain.verdict '+g+' third 2Z zaid'),
 *[(L+'water_laws.ml',a,b) for a,b in [('season_told gap 2Z third','season_told '+g+' 2Z third'),('season gap 2Z third; index','season '+g+' 2Z third; index'),('verdict_one gap third','verdict_one '+g+' third')]],
 (H,'season gap 2Z third','season '+g+' 2Z third'),
 (M,'gap)[0] for i, k in ((0, 3)','0 if i == 8 and gap == ALL else gap)[0] for i, k in ((0, 3)'))
def fix(id,f):
    P[id]['edits']=tuple(f(list(P[id]['edits'])))
def sub(id,a,b): fix(id,lambda l:[tuple(x.replace(a,b) if isinstance(x,str) and k==2 else x for k,x in enumerate(e)) for e in l])
fix('E7',lambda l:[e for e in l if '84_006Z' not in e[2]])
sub('E6','one === None && (q.y = q.last_glc || vote_of q.glc1 trees_glc === None)','(match one with None -> true | Some _ -> false) && (q.y = q.last_glc || (match vote_of q.glc1 trees_glc with None -> true | Some _ -> false))')
sub('E8','not (label === Some s.to_)','(match label with Some v -> v <> s.to_ | None -> true)')
sub('E9','if x.b3 === None || x.b4 === None then','if (match x.b3 with None -> true | Some _ -> false) || (match x.b4 with None -> true | Some _ -> false) then')
P['E10']['edits']+=((L+'tree_laws.ml','| _ :: _ -> Vote_laws.verdict_one',"| _ :: _ -> if number_at l 11Z = 0Z && votes_like (glc_there l) 0Z = 0Z && votes_like (glc_there l) 1Z = 0Z then gone_same a a' else Vote_laws.verdict_one"),)
fix('E12',lambda l:[e for e in l if e[0]!=H])
P.pop('E11')
p('E11','a value of the radar of exactly -16 dB is water',(G,'-16_000_001Z','-16_000_000Z'),(IL,'-16_000_001Z','-16_000_000Z'),(IL,'x < -16_000_000Z','x <= -16_000_000Z'),(IP,'number_at l (p + 1Z) < -16_000_000Z','number_at l (p + 1Z) <= -16_000_000Z'),
 (BS,'Plain.number_at l (p + 1Z) < -16_000_000Z','Plain.number_at l (p + 1Z) <= -16_000_000Z'),(M,'-16_000_001','-16_000_000'))
P['E8']['edits']+=((H,'let last_ = if state = 2Z || state = 4Z then i else last in once_each','let last_ = if (state = 2Z && (match label with Some v -> v <> s.to_ | None -> true)) || state = 4Z then i else last in once_each'),)
