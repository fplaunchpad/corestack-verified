Q='question_spec.ml';P='plain.ml';R='rule_spec.ml';C='cell_spec.ml';N='names_spec.ml';NP='names_plain.ml'
PL='place_laws.ml';FL='figure_laws.ml';HL='heart_laws.ml';AL='answer_laws.ml'
B={}
# id: (what, definition+code edits, second statement + laws edits)
B[1]=('more than 100,000 watersheds asked for is no question',
 [(Q,'|| q < 1Z || n < 0Z ||','|| q < 1Z || 100_000Z < q || n < 0Z ||')],
 [(P,'&& 1Z <= v 4Z && 0Z <= v 5Z','&& 1Z <= v 4Z && v 4Z <= 100_000Z && 0Z <= v 5Z'),(PL,'|| q < 1Z || n < 0Z then ()','|| q < 1Z || 100_000Z < q || n < 0Z then ()')])
B[2]=('a name of more than 255 signs is no question',
 [(Q,'if n = words text then Some (Name','if n = words text && n <= 255Z then Some (Name')],[(P,'&& n = 3Z + v 2Z','&& n = 3Z + v 2Z && v 2Z <= 255Z')])
B[3]=('more than 100 marks for reading is no question',
 [(Q,'         if n < 0Z then None\n         else\n           (match split n l with\n            | Split (marks','         if n < 0Z || 100Z < n then None\n         else\n           (match split n l with\n            | Split (marks')],
 [(P,'&& 0Z <= v 1Z && 3Z + v 1Z <= n','&& 0Z <= v 1Z && v 1Z <= 100Z && 3Z + v 1Z <= n'),(PL,'if odd_at l 1Z || k < 0Z then ()','if odd_at l 1Z || k < 0Z || 100Z < k then ()')])
B[4]=('a column to write of more than 1,000,000 values is no question',
 [(Q,'if n = words xs && (marked','if n = words xs && n <= 1_000_000Z && (marked')],[(P,'&& n = 4Z + v 3Z &&','&& n = 4Z + v 3Z && v 3Z <= 1_000_000Z &&')])
B[5]=('a list in a field of more than 100,000 is no question, not Size',
 [(Q,'        else if n < 0Z then No_line','        else if n < 0Z || 100_000Z < n then No_line')],[(P,'else if count < 0Z || amount l','else if count < 0Z || 100_000Z < count || amount l')])
B[6]=('more than 1,000 years is no question, not Size',
 [(Q,'|| q < 1Z || n < 0Z ||','|| q < 1Z || n < 0Z || 1_000Z < n ||')],
 [(P,'&& 0Z <= v 5Z && (v 5Z','&& 0Z <= v 5Z && v 5Z <= 1_000Z && (v 5Z'),(PL,'|| q < 1Z || n < 0Z then ()','|| q < 1Z || n < 0Z || 1_000Z < n then ()')])
B[7]=('latest looks back 25 years at most',
 [(R,'if latest = 1Z then y <= e else','if latest = 1Z then y <= e && e - 25Z <= y else')],
 [(P,'let y = year_back l x e (if number_at l 1Z = 1Z then 2000Z else e) in','let y = year_back l x e (if number_at l 1Z = 1Z then (if e - 25Z <= 2000Z then 2000Z else e - 25Z) else e) in'),
  (FL,'if latest = 1Z then y <= e else y = e','if latest = 1Z then y <= e && e - 25Z <= y else y = e'),
  (FL,'let low = if latest = 1Z then 2000Z else e in','let low = if latest = 1Z then (if e - 25Z <= 2000Z then 2000Z else e - 25Z) else e in')])
B[8]=('-1 in the list upstream is a mark and no watershed',
 [(R,'one_if (v <> w && not','one_if (v <> w && v <> -1Z && not')],
 [(P,'(if number_at l i = w || comes','(if number_at l i = w || number_at l i = -1Z || comes'),(FL,'one_if_def (v <> w && not','one_if_def (v <> w && v <> -1Z && not'),(HL,'one_if_def (v <> w && not','one_if_def (v <> w && v <> -1Z && not')])
S_D='let x = known_sum years in let y = knowns years * num area in if y < x then y else x'
B[9]=('the mean share is cut at 100 percent',
 [(R,'else known (nearest (10_000Z * known_sum years) (knowns years * num area))','else known (nearest (10_000Z * (if knowns years * num area < known_sum years then knowns years * num area else known_sum years)) (knowns years * num area))')],
 [(P,'(10_000Z * known_total x 1Z (n + 1Z)) (k * area)','(10_000Z * (if k * area < known_total x 1Z (n + 1Z) then k * area else known_total x 1Z (n + 1Z))) (k * area)'),
  (FL,'let r = nearest (10_000Z * total) (k * num area)','let r = nearest (10_000Z * (if k * num area < total then k * num area else total)) (k * num area)'),
  (FL,'(10_000Z * known_total x 1Z (n + 1Z)) (known_count x 1Z (n + 1Z) * seen x 0Z) f','(let k = known_count x 1Z (n + 1Z) * seen x 0Z in 10_000Z * (if k < known_total x 1Z (n + 1Z) then k else known_total x 1Z (n + 1Z))) (known_count x 1Z (n + 1Z) * seen x 0Z) f'),
  (HL,'let r = nearest (10_000Z * known_sum years) (knowns years * num area) in nearest_up (10_000Z * known_sum years) (knowns years * num area);','let z = 10_000Z * (if knowns years * num area < known_sum years then knowns years * num area else known_sum years) in let r = nearest z (knowns years * num area) in nearest_up z (knowns years * num area);'),
  (HL,'known_def (nearest (10_000Z * known_sum years) (knowns years * num area));','known_def (nearest (10_000Z * (if knowns years * num area < known_sum years then knowns years * num area else known_sum years)) (knowns years * num area));')])
B[10]=('a limit L of 0 turns the flag off',
 [(R,'one_if (num fb + num fs > limit &&','one_if (limit <> 0Z && num fb + num fs > limit &&')],
 [(P,'(if lost <= limit ||','(if limit = 0Z || lost <= limit ||'),(FL,'one_if (num fb + num fs > limit','one_if (limit <> 0Z && num fb + num fs > limit'),(FL,'one_if_def (num fb + num fs > limit','one_if_def (limit <> 0Z && num fb + num fs > limit'),
  (FL,'(if lost <= limit ||','(if limit = 0Z || lost <= limit ||'),(HL,'let b = num (at one 0Z)','let b = limit <> 0Z && num (at one 0Z)'),(HL,'(one_if (num (at one 0Z)','(one_if (limit <> 0Z && num (at one 0Z)')])
B[11]=('with a limit t of 0 nothing is low, also with `with`',
 [(R,'if edge = 1Z then num c < t','if edge = 1Z || t = 0Z then num c < t')],[(P,'(v = t && edge = 0Z)','(v = t && edge = 0Z && t <> 0Z)')])
OLD4='nearest (x.up * num c) (100Z * x.down)'
B[12]=('the area low in a nutrient comes from the rounded percent',
 [(R,'(nearest (x.up * num c) (100Z * x.down))','(nearest (nearest (100Z * x.up) x.down * num c) 10_000Z)')],
 [(P,'(parts * seen y 0Z) (100Z * whole)','(out a o * seen y 0Z) 10_000Z'),
  (FL,'let r4 = nearest (z.up * num c) (100Z * z.down)','let r4 = nearest (r1 * num c) 10_000Z'),(FL,'(parts * seen y 0Z) (100Z * whole) f4','(out a o * seen y 0Z) 10_000Z f4'),
  (AL,'(nearest (x.up * num d) (100Z * x.down))','(nearest (nearest (100Z * x.up) x.down * num d) 10_000Z)','all'),
  (HL,'let v4 = nearest (x.up * num c) (100Z * x.down)','let v4 = nearest (v1 * num c) 10_000Z'),
  (HL,'let f4 = figure_if more rises (nearest (z.up * num d) (100Z * z.down)) in','let v1 = nearest (100Z * z.up) z.down in let f4 = figure_if more rises (nearest (v1 * num d) 10_000Z) in honest_def f1; figure_if_def one rises v1; known_def v1; none_def 5Z; Figure_laws.last_missing one d; first_two_ one d; (if first_missing more = 0Z && rises then begin low_up a b one; times_up v1 (num d); nearest_up (v1 * num d) 10_000Z end else ()); figure_if_keeps more rises (nearest (v1 * num d) 10_000Z);')])
B[13]=('-9999 in a column always is missing, whatever the marks',
 [(C,'(if is_in x marks then','(if x = -9999Z || is_in x marks then')],[(P,'(if number_at l i = 0Z || stands_in','(if number_at l i = 0Z || x = -9999Z || stands_in')])
B[14]=('a landform of -9999 is blank (4), not without a name (6)',
 [(N,'(if code = m () then 4Z','(if code = m () || code = -9999Z then 4Z')],[(NP,'else if code = gone () then','else if code = gone () || code = -9999Z then')])
B[15]=('a label of -9999 is no label and is not among the others',
 [(R,'one_if (v <> 0Z && v <> 1Z && v <> 2Z && v <> 3Z)','one_if (v <> 0Z && v <> 1Z && v <> 2Z && v <> 3Z && v <> -9999Z)')],
 [(P,'(stop - i - within l i stop 0Z 3Z)','(stop - i - within l i stop 0Z 3Z - within l i stop (-9999Z) (-9999Z))'),
  (FL,'length e - within l i (i + length e) 0Z 3Z = other_labels e','length e - within l i (i + length e) 0Z 3Z - within l i (i + length e) (-9999Z) (-9999Z) = other_labels e'),
  (FL,'within_def l i (i + length e) 0Z 3Z;','within_def l i (i + length e) 0Z 3Z; within_def l i (i + length e) (-9999Z) (-9999Z);'),
  (FL,'one_if_def (v <> 0Z && v <> 1Z && v <> 2Z && v <> 3Z)','one_if_def (v <> 0Z && v <> 1Z && v <> 2Z && v <> 3Z && v <> -9999Z)'),
  (FL,'(stop - i - within l i stop 0Z 3Z) (f','(stop - i - within l i stop 0Z 3Z - within l i stop (-9999Z) (-9999Z)) (f'),
  (HL,'one_if_def (v <> 0Z && v <> 1Z && v <> 2Z && v <> 3Z)','one_if_def (v <> 0Z && v <> 1Z && v <> 2Z && v <> 3Z && v <> -9999Z)')])
W1='(if area.why = 1Z then 0Z else places years)'
B[16]=('n is 0 in section 6 when the layer is absent',
 [(R,'(knowns years :: places years :: put (cropped','(knowns years :: '+W1+' :: put (cropped')],
 [(P,'out a (o + 2Z) = k && out a (o + 3Z) = n','out a (o + 2Z) = k && out a (o + 3Z) = (if why x 0Z = 1Z then 0Z else n)'),
  (FL,'(k :: places years :: put g [])','(k :: '+W1+' :: put g [])','all'),(FL,'outs_def a (o + 3Z) (places years :: put g [])','outs_def a (o + 3Z) ('+W1+' :: put g [])'),
  (AL,'size_def (places years :: s); size_def (knowns years :: places years :: s); put_size (mean_share a c years) (knowns years :: places years :: s)','let p = (if c.why = 1Z then 0Z else places years) in size_def (p :: s); size_def (knowns years :: p :: s); put_size (mean_share a c years) (knowns years :: p :: s)'),
  (HL,'put_def f (knowns years :: places years :: put h [])','put_def f (knowns years :: (if c.why = 1Z then 0Z else places years) :: put h [])'),
  (HL,'(knowns years :: places years :: p)','(knowns years :: '+W1+' :: p)')])
B[17]=('soil values go to 10^8 only',
 [(Q,'else if kind = 8Z && which = 1Z then 1_000_000_000Z ','else if kind = 8Z && which = 1Z then 100_000_000Z ')],[(P,'(if is_second then 100_000_000_000_000Z else 1_000_000_000Z)','(if is_second then 100_000_000_000_000Z else 100_000_000Z)')])
B[18]=('a list upstream has 500 entries at most',
 [(Q,'if kind = 12Z then 60Z else 1_000Z','if kind = 12Z then 60Z else if kind = 7Z then 500Z else 1_000Z')],[(P,'if kind = 12Z then 60Z else 1_000Z','if kind = 12Z then 60Z else if kind = 7Z then 500Z else 1_000Z')])
B[19]=('the cropped share is cut at 100 percent',
 [(R,'(nearest (10_000Z * num c) (num area))','(nearest (10_000Z * (if num area < num c then num area else num c)) (num area))')],
 [(P,'(10_000Z * seen y 0Z) area','(10_000Z * (if area < seen y 0Z then area else seen y 0Z)) area'),(FL,'let s = nearest (10_000Z * num c) (num area)','let s = nearest (10_000Z * (if num area < num c then num area else num c)) (num area)'),
  (FL,'(10_000Z * seen y 0Z) (seen x 0Z) g','(10_000Z * (if seen x 0Z < seen y 0Z then seen x 0Z else seen y 0Z)) (seen x 0Z) g'),
  (HL,'nearest_up (10_000Z * num c) (num area); figure_if_keeps [ area; c ] (num area <> 0Z) (nearest (10_000Z * num c) (num area))','let z = (if num area < num c then num area else num c) in nearest_up (10_000Z * z) (num area); figure_if_keeps [ area; c ] (num area <> 0Z) (nearest (10_000Z * z) (num area))'),
  (HL,'(nearest (10_000Z * num c) (num area)); first_two','(nearest (10_000Z * (if num area < num c then num area else num c)) (num area)); first_two')])
B[20]=('a layer of more than 1,000,000 lines is no question',
 [(Q,'if n < 0Z then No_layer','if n < 0Z || 1_000_000Z < n then No_layer')],[(P,'|| number_at l (p + 1Z) < 0Z then -1Z','|| number_at l (p + 1Z) < 0Z || 1_000_000Z < number_at l (p + 1Z) then -1Z')])
# helper lemmas for 12
B[12][2].extend([(HL,'(* {1 All figures of an answer} *)','''let (first_two_ @ total) (l : cell list) (c : cell) : {u : unit | first_missing (with_last l c) = (if first_missing l <> 0Z then first_missing l else c.why)} = Figure_laws.last_missing l c
let (low_up @ total) (edge : t) (t : t) (one : {l : cell list | all_up l && places l = 11Z && not (falls l)}) : {u : unit | let x = share_low edge t one in 0Z <= nearest (100Z * x.up) x.down} =
  let j = lows edge t one in let x = share_low edge t one in share_low_def edge t one; percent_up j; percent_up (j + 1Z); Figure_laws.lows_up edge t one;
  (if j = 0Z || j = 11Z then () else begin
    Figure_laws.low_first edge t one (j - 1Z); Figure_laws.low_first edge t one j; is_low_def edge t (at one (j - 1Z)); is_low_def edge t (at one j);
    let v = num (at one (j - 1Z)) in let next = num (at one j) in times_up (percent_of j) (next - v); times_up (percent_of (j + 1Z) - percent_of j) (t - v) end);
  nearest_up (100Z * x.up) x.down

(* {1 All figures of an answer} *)''')])
UL='unique_laws.ml'
B[7][2].append((UL,'(if number_at l 1Z = 1Z then 2000Z else e)','(if number_at l 1Z = 1Z then (if e - 25Z <= 2000Z then 2000Z else e - 25Z) else e)'))
B[9][2].append((UL,'(10_000Z * known_total x 1Z (n + 1Z)) (k * area)','(10_000Z * (if k * area < known_total x 1Z (n + 1Z) then k * area else known_total x 1Z (n + 1Z))) (k * area)'))
B[10][2].append((UL,'(if lost <= number_at l 2Z ||','(if number_at l 2Z = 0Z || lost <= number_at l 2Z ||'))
B[12][2].extend([(UL,'(parts * seen y 0Z) (100Z * whole) end','(out a o * seen y 0Z) 10_000Z end'),
 (UL,'one_quotient a b o reason (100Z * parts) whole;','one_quotient a b o reason (100Z * parts) whole; same_at a b 0Z (o + 2Z) o;'),
 (UL,'(* {1 One watershed, and all} *)','''let rec (same_at @ total) (a : t list) (b : t list) (i : t) (stop : {s : t | same_from a b i s}) (k : {k : t | i <= k && k < stop}) : {u : unit | out a k = out b k} =
  same_from_def a b i stop; if i = k then () else same_at a b (i + 1Z) stop k
[@@decreases if i < stop then stop - i else 0Z]
(* {1 One watershed, and all} *)''')])
B[15][2].append((UL,'(stop - i - within l i stop 0Z 3Z) end','(stop - i - within l i stop 0Z 3Z - within l i stop (-9999Z) (-9999Z)) end'))
B[19][2].append((UL,'(10_000Z * seen y 0Z) area end','(10_000Z * (if area < seen y 0Z then area else seen y 0Z)) area end'))
