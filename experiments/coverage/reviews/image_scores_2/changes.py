"""36 changes, written before breaks.py was read. CH[number] = what, and the patch: (file, old text, new text)."""
CH={}
def c(n,what,*p): CH[n]=dict(what=what,patch=list(p))
# A: the code (which is the definition) alone
c('A01','2b: a flat cell counts as flat only without a score',('cells_spec','if a.level then y.levels + weight','if a.level && (match a.mark with None -> true | Some _ -> false) then y.levels + weight'))
c('A02','2b: reason 2 is asked before reason 1',('cells_spec','if y.marked = 0Z then None :: Some 1Z :: behind else if q.all_needed && y.lacks then None :: Some 2Z :: behind','if q.all_needed && y.lacks then None :: Some 2Z :: behind else if y.marked = 0Z then None :: Some 1Z :: behind'))
c('A03','2b: a cell without a score resets the flat weight',('cells_spec','marked = y.marked; levels; lacks = true','marked = y.marked; levels = y.levels; lacks = true'))
c('A04','2b: the sum of the weights starts at 1 when the first cell lacks a day',('cells_spec','{ day = d.day; rain = [ None ] } :: front','{ day = d.day; rain = [ Some 0Z ] } :: front'))
c('A05','2: flat zero gives 0 also below the least number',('rain_spec','let level = y = 4Z in','let level = y = 4Z || (y = 3Z && apart l = 0Z) in'))
c('A06','3: always without a value has the reason 1',('green_spec','Always -> [ Some 0Z; Some 0Z; Some 0Z; Some 0Z ]','Always -> [ Some 0Z; Some 1Z; Some 0Z; Some 0Z ]'))
c('A07','2: a half below 0 goes down',('rain_spec','0Z - root_up under','0Z - root_down under - 1Z'))
c('A08','2b: fine is looked at first',('range_spec','let why = rain_refusal q.each in if why <> 0Z then why else if not (in_ 1Z q.fine 1_000_000_000_000Z) then 19Z else 0Z','if not (in_ 1Z q.fine 1_000_000_000_000Z) then 19Z else rain_refusal q.each'))
c('A09','run.ml: ends with 0 when something fails',('run','close_out_noerr stdout; exit 3','close_out_noerr stdout; exit 0'))
c('A10','run.ml: OUT is opened before the lines are there',('run','let b = lines s in\n      let ch = open_out_bin out in','let ch = open_out_bin out in\n      let b = lines s in'))
c('A11','3: always divides by the weight with a condition',('green_spec','(match g.gone with Leave -> y.known_ | Zero | Always -> y.whole)','(match g.gone with Leave | Always -> y.known_ | Zero -> y.whole)'))
c('A12','2b: the score of a cell with n although n-1 is asked for when the cell is dry this season',('cells_spec','{ q.each with rain_scale','{ q.each with least_years = 2Z; rain_scale'))
# B: definition and second statement together
c('B01','2b: a flat cell with a score is not in the flat weight',('cells_spec','if a.level then y.levels + weight','if a.level && (match a.mark with None -> true | Some _ -> false) then y.levels + weight'),
  ('plain_cells','if is_level (cell_asked q days i) then w else 0Z','if is_level (cell_asked q days i) && not q.each.level_zero then w else 0Z'))
c('B02','2b: short = none asks for a score that is not flat',('cells_spec','levels; lacks = y.lacks }','levels; lacks = y.lacks || a.level }'),
  ('plain_cells','with Some _ -> false | None -> true)\nlet','with Some _ -> is_level (cell_asked q days i) | None -> true)\nlet'))
c('B03','2b: the sum is divided by the weight of all cells, also with leave',('cells_spec','(q.fine * y.marked * s.b)','(q.fine * sum q.each.cells * s.b)'),
  ('plain_cells','(known * q.fine * s.b)','((let rec_ = all_cells cells in rec_) * q.fine * s.b)'),('plain_cells','let[@def] says_cells','let[@def] rec all_cells (l : t list) : t = match l with [] -> 0Z | w :: r -> all_cells r + w\nlet[@def] says_cells'))
c('B04','2: flat is asked before the least number',('rain_spec','if many l < r.least_years then 3Z else if apart l = 0Z then 4Z else 0Z','if apart l = 0Z then 4Z else if many l < r.least_years then 3Z else 0Z'),
  ('plain_rain','if amount_of r.past < r.least_years then 3Z else if all_equal r r.past then 4Z else 0Z','if all_equal r r.past then 4Z else if amount_of r.past < r.least_years then 3Z else 0Z'))
c('B05','2b: the mean is rounded down',('cells_spec','Cell_spec.nearest (y.sum_marks * s.a) (q.fine * y.marked * s.b)','(y.sum_marks * s.a) / (q.fine * y.marked * s.b)'),
  ('plain_cells','match m with Some m -> is_nearest (marks_from q days cells 0Z * s.a) (known * q.fine * s.b) m','match m with Some m -> m * (known * q.fine * s.b) <= marks_from q days cells 0Z * s.a && marks_from q days cells 0Z * s.a < (m + 1Z) * (known * q.fine * s.b)'))
c('B06','2b: spread is n for each cell',('cells_spec','{ q.each with rain_scale','{ q.each with one_less = false; rain_scale'),('plain_cells','one_less = q.each.one_less','one_less = false'))
c('B07','2b: without a cell with a score but with a flat one the reason is 4',('cells_spec','if y.marked = 0Z then None :: Some 1Z :: behind','if y.marked = 0Z then None :: Some (if 0Z < y.levels then 4Z else 1Z) :: behind'),
  ('plain_cells','if known = 0Z then why = 1Z &&','if known = 0Z then why = (if 0Z < l then 4Z else 1Z) &&'))
c('B08','3: always divides by the weight with a condition',('green_spec','(match g.gone with Leave -> y.known_ | Zero | Always -> y.whole)','(match g.gone with Leave | Always -> y.known_ | Zero -> y.whole)'),
  ('plain_green','match g.gone with Leave -> weight_known g g.pixels | Zero | Always -> weight_all g.pixels','match g.gone with Leave | Always -> weight_known g g.pixels | Zero -> weight_all g.pixels'))
c('B09','2: flat zero gives 0 only when the season has the same total',('rain_spec','let level = y = 4Z in','let level = y = 4Z && (match x, l with Some x, p :: _ -> x = p | _ -> false) in'),
  ('plain_rain','let[@def] is_level (r : rain_asked) : bool = reason_level r = 4Z','let[@def] is_level (r : rain_asked) : bool = reason_level r = 4Z && all_have r r.past (rain_in_all r r.season)'))
c('B10','2b: the limit a <= 1,000 b is not asked for',('range_spec','let[@def] cells_refusal (q : cells_asked) : t = let why = rain_refusal q.each in if why <> 0Z then why else','let[@def] cells_refusal (q : cells_asked) : t = let why = rain_refusal q.each in if why <> 0Z && not (why = 19Z && scale_in q.each.rain_scale) then why else'),
  ('plain_range','let[@def] cells_checks (q : cells_asked) : check list = and_then (rain_checks q.each) [','let[@def] cells_checks (q : cells_asked) : check list = and_then (rain_checks { q.each with rain_scale = { a = q.each.rain_scale.a; b = (if q.each.rain_scale.b * 1_000Z < q.each.rain_scale.a && not (bad_scale q.each.rain_scale) then q.each.rain_scale.a else q.each.rain_scale.b) } }) ['))
c('B11','3: a flat pixel has the condition 1 with zero',('green_spec','if g.flat_zero then Some { top = 0Z; low = 1Z }','if g.flat_zero then Some { top = 1Z; low = 1Z }'),('plain_green','if g.flat_zero then Some { over_ = 0Z; under_ = 1Z }','if g.flat_zero then Some { over_ = 1Z; under_ = 1Z }'))
c('B12','3: always gives 0 only when a pixel has an image',('green_spec','(match g.gone with Always -> [ Some 0Z; Some 0Z; Some 0Z; Some 0Z ] | Leave | Zero ->','(match g.gone, g.starts with Always, _ :: _ -> [ Some 0Z; Some 0Z; Some 0Z; Some 0Z ] | _ ->'),
  ('plain_green','(match g.gone, v with Always, Some v -> v = 0Z && why = 0Z | Always, None -> false | _, None -> why = 1Z | _, Some _ -> false)','(match g.gone, g.starts, v with Always, _ :: _, Some v -> v = 0Z && why = 0Z | Always, _ :: _, None -> false | _, _, None -> why = 1Z | _, _, Some _ -> false)'))
# C: everywhere alike: the definition, the second statement, model.py and the equations of build.sh (words.ml). The proofs that fall are taken on trust, and the laws too.
c('C01','2: a past without any rain is not flat but has no score (level only above 0), flat = zero',
  ('rain_spec','mark = if y = 0Z','mark = if y = 0Z' ),
  ('rain_spec','let level = y = 4Z in','let level = y = 4Z && 0Z < wet l in'),
  ('plain_rain','let[@def] is_level (r : rain_asked) : bool = reason_level r = 4Z','let[@def] is_level (r : rain_asked) : bool = reason_level r = 4Z && 0Z < wet_years r r.past'),
  ('words','Plain_rain.is_level r === (Plain_rain.reason_level r = 4Z)','Plain_rain.is_level r === (Plain_rain.reason_level r = 4Z && 0Z < Plain_rain.wet_years r r.Asked_spec.past)'),
  ('model.py','if len(set(p)) == 1: return [r.flat, 4 if r.flat is None else 0, *tail, True]','if len(set(p)) == 1: return [r.flat, 4 if r.flat is None else 0, *tail, True] if p[0] else [None, 4, *tail, False]'))
c('C02','3: the window is clear when any image is, also one without a value for this index',
  ('green_spec','(if belongs g.inside w k.at then (match k.value with Some v -> { of_clear = (if k.clear then with_value g.mean p.of_clear v else p.of_clear); of_all = with_value g.mean p.of_all v } | None -> p) else p)',
   '(if belongs g.inside w k.at then (match k.value with Some v -> { of_clear = (if k.clear then with_value g.mean p.of_clear v else p.of_clear); of_all = with_value g.mean p.of_all v } | None -> p) else p)\nlet[@def] rec clear_there (g : green_asked) (w : window) (l : look list) : bool = match l with [] -> false | k :: r -> (belongs g.inside w k.at && k.clear) || clear_there g w r'),
  ('green_spec','if p.of_clear.held <> 0Z then','if clear_there g w l then'),
  ('plain_green','let[@def] window_value','let[@def] rec clear_in (g : green_asked) (w : window) (starts : t list) (l : shot list) : bool = match starts, l with f :: later_, s :: r -> clear_in g w later_ r || (takes g.inside w f && looks_clear s.quality) | _ -> false\nlet[@def] window_value'),
  ('plain_green','Last -> if is_none_in good then figure_of g every','Last -> if not (clear_in g w g.starts l) then figure_of g every'),
  ('plain_green','Last -> is_none_in (taken g x w true g.starts l) && not','Last -> not (clear_in g w g.starts l) && not'),
  ('words','Asked_spec.Last -> if Plain_green.is_none_in good then','Asked_spec.Last -> if not (Plain_green.clear_in g w g.Asked_spec.starts l) then'),
  ('words','Asked_spec.Last -> Plain_green.is_none_in (Plain_green.taken g x w true g.Asked_spec.starts l) &&','Asked_spec.Last -> not (Plain_green.clear_in g w g.Asked_spec.starts l) &&'),
  ('model.py',"take, cloudy = (every, False) if r.clouds == 'all' else (good, False) if good or r.clouds == 'never'","take, cloudy = (every, False) if r.clouds == 'all' else (good, False) if any(c for (_, c), b in zip(images, m) if b) or r.clouds == 'never'"))
c('C03','3: the cloudy weight takes the mark of the first index alone, as the local code',
  ('green_spec','by_clouds = c.by_clouds || d.by_clouds','by_clouds = c.by_clouds'),
  ('plain_green','is_cloudy g First (last_window g.windows) l || is_cloudy g Second (last_window g.windows) l','is_cloudy g First (last_window g.windows) l'),
  ('words','Plain_green.is_cloudy g Plain_green.First (Plain_green.last_window g.Asked_spec.windows) l || Plain_green.is_cloudy g Plain_green.Second (Plain_green.last_window g.Asked_spec.windows) l','Plain_green.is_cloudy g Plain_green.First (Plain_green.last_window g.Asked_spec.windows) l'),
  ('model.py','C += w if c1 or c2 else 0','C += w if c1 else 0'))
c('C04','2b: the mean is rounded to 1 / fine before the scale',
  ('cells_spec','Cell_spec.nearest (y.sum_marks * s.a) (q.fine * y.marked * s.b)','Cell_spec.nearest (Cell_spec.nearest y.sum_marks y.marked * s.a) (q.fine * s.b)'),
  ('plain_cells','is_nearest (marks_from q days cells 0Z * s.a) (known * q.fine * s.b) m','is_nearest (Cell_spec.nearest (marks_from q days cells 0Z) known * s.a) (q.fine * s.b) m'),
  ('words','Plain.is_nearest (Plain_cells.marks_from q days cells 0Z * s.Asked_spec.a) (known * q.Asked_spec.fine * s.Asked_spec.b) m','Plain.is_nearest (Cell_spec.nearest (Plain_cells.marks_from q days cells 0Z) known * s.Asked_spec.a) (q.Asked_spec.fine * s.Asked_spec.b) m'),
  ('model.py','m = F(S * r.a, r.fine * K * r.b) + F(1, 2)','m = F(S, K) + F(1, 2); m = F((m.numerator // m.denominator) * r.a, r.fine * r.b) + F(1, 2)'))
c('C05','2b: spread is n for each cell',
  ('cells_spec','{ q.each with rain_scale','{ q.each with one_less = false; rain_scale'),('plain_cells','one_less = q.each.one_less','one_less = false'),
  ('words', 'Plain_cells.cell_asked q days i === ({ Asked_spec.least_years = q.Asked_spec.each.Asked_spec.least_years; Asked_spec.one_less = q.Asked_spec.each.Asked_spec.one_less', 'Plain_cells.cell_asked q days i === ({ Asked_spec.least_years = q.Asked_spec.each.Asked_spec.least_years; Asked_spec.one_less = false'),
  ('model.py','    S = K = level = 0; lacks = False\n','    S = K = level = 0; lacks = False; r.less = 0\n'))
c('C06','2b: fine is looked at before Weight and Least',
  ('range_spec','let[@def] cells_refusal (q : cells_asked) : t = let why = rain_refusal q.each in if why <> 0Z then why else','let[@def] cells_refusal (q : cells_asked) : t = let why = rain_refusal q.each in if why <> 0Z && why < 18Z then why else if why = 18Z && in_ 1Z q.fine 1_000_000_000_000Z then 18Z else if why = 19Z then 19Z else'),
  ('model.py',"        if off(2, r.least, 200): return LEAST","        if r.kind == 3 and off(1, r.fine, 10 ** 12): return SCALE\n        if off(2, r.least, 200): return LEAST"))
c('C07','2b: the limit a <= 1,000 b is not asked for',
  ('range_spec','let[@def] cells_refusal (q : cells_asked) : t = let why = rain_refusal q.each in if why <> 0Z then why else','let[@def] cells_refusal (q : cells_asked) : t = let why = rain_refusal q.each in if why <> 0Z && not (why = 19Z && scale_in q.each.rain_scale) then why else'),
  ('model.py','or r.a > 1000 * r.b or','or r.kind == 1 and r.a > 1000 * r.b or'))
c('C08','3: always gives 0 only when there is an image',
  ('green_spec','(match g.gone with Always -> [ Some 0Z; Some 0Z; Some 0Z; Some 0Z ] | Leave | Zero ->','(match g.gone, g.starts with Always, _ :: _ -> [ Some 0Z; Some 0Z; Some 0Z; Some 0Z ] | _ ->'),
  ('plain_green','(match g.gone, v with Always, Some v -> v = 0Z && why = 0Z | Always, None -> false | _, None -> why = 1Z | _, Some _ -> false)','(match g.gone, g.starts, v with Always, _ :: _, Some v -> v = 0Z && why = 0Z | Always, _ :: _, None -> false | _, _, None -> why = 1Z | _, _, Some _ -> false)'),
  ('words','(match g.Asked_spec.gone, v with Asked_spec.Always, Some v -> v = 0Z && why = 0Z | Asked_spec.Always, None -> false | _, None -> why = 1Z | _, Some _ -> false)','(match g.Asked_spec.gone, g.Asked_spec.starts, v with Asked_spec.Always, _ :: _, Some v -> v = 0Z && why = 0Z | Asked_spec.Always, _ :: _, None -> false | _, _, None -> why = 1Z | _, _, Some _ -> false)'),
  ('model.py',"if r.gone == 'always' else","if r.gone == 'always' and r.starts else"))
c('C09','3: zero = zero only when both bands are 0, not for -5 and 5',
  ('green_spec','if g.zeroed then Some { top = 0Z; low = 1Z }','if g.zeroed && u = 0Z then Some { top = 0Z; low = 1Z }'),
  ('plain_green','else if g.zeroed then','else if g.zeroed && u = 0Z then'),('words','else if g.Asked_spec.zeroed then Some','else if g.Asked_spec.zeroed && u = 0Z then Some'),
  ('model.py','return (None if r.zero is None else F(0)) if u + v == 0','return (None if r.zero is None or u else F(0)) if u + v == 0'))
c('C10','2b: a flat cell counts as flat only when its own scores are asked with least above 2 (n > least)',
  ('cells_spec','if a.level then y.levels + weight','if a.level && not (a.why = 0Z && a.wet_ = 0Z) then y.levels + weight'),
  ('plain_cells','if is_level (cell_asked q days i) then w else 0Z','if is_level (cell_asked q days i) && not (q.each.level_zero && wet_years (cell_asked q days i) q.each.past = 0Z) then w else 0Z'),
  ('words','(if Plain_rain.is_level (Plain_cells.cell_asked q days i) then w else 0Z)','(if Plain_rain.is_level (Plain_cells.cell_asked q days i) && not (q.Asked_spec.each.Asked_spec.level_zero && Plain_rain.wet_years (Plain_cells.cell_asked q days i) q.Asked_spec.each.Asked_spec.past = 0Z) then w else 0Z)'),
  ('model.py','v, _, _, _, even = score(r, {d: [l[i]] for d, l in r.days}, [1], r.fine, 1); level += c * even','v, _, _, wet, even = score(r, {d: [l[i]] for d, l in r.days}, [1], r.fine, 1); level += c * (even and not (r.flat == 0 and wet == 0))'))
CH['C10']['what']='2b: a flat cell with no rain in any past year is not in the flat weight, for flat = zero'
c('C11','2: a season without rain in it and dry past years is no score but M 4 only in 2, 0 in 2b',
  ('cells_spec','(told_of (alone_with q p.first_cell))','(let r = alone_with q p.first_cell in told_of (match total_of r r.season with Some 0Z -> { r with level_zero = true } | _ -> r))'),
  ('plain_cells','let[@def] cell_asked (q','let[@def] first_asked (q'),
  ('plain_cells','(* The largest whole number from [low]','let[@def] cell_asked (q : cells_asked) (days : day_rain list) (i : t) : rain_asked = let r = first_asked q days i in if not (is_unknown r r.season) && rain_in_all r r.season = 0Z then { r with level_zero = true } else r\n(* The largest whole number from [low]'),
  ('words','let (plain_cells_cell_asked @ total) (q : Asked_spec.cells_asked) (days : Asked_spec.day_rain list) (i : t) : {ok : unit | Plain_cells.cell_asked q days i ===','let (plain_cells_cell_asked @ total) (q : Asked_spec.cells_asked) (days : Asked_spec.day_rain list) (i : t) : {ok : unit | Plain_cells.first_asked q days i ==='),
  ('words','= Plain_cells.cell_asked_def q days i','= Plain_cells.first_asked_def q days i'),
  ('model.py','v, _, _, _, even = score(r, {d: [l[i]] for d, l in r.days}, [1], r.fine, 1); level += c * even','v, _, _, _, even = score(r, {d: [l[i]] for d, l in r.days}, [1], r.fine, 1); level += c * even; v = 0 if even and all(dict(r.days)[d][i] == 0 for d in range(*r.now)) else v'))
CH['C11']['what']='2b: a flat cell without rain in the season has the score 0 also with flat = none'
c('C12','2b: a cell whose season is missing but whose past is flat counts as flat',
  ('range_spec','if not (in_ 1Z q.fine 1_000_000_000_000Z) then 19Z','if not (in_ 1Z q.fine 1_000_000_000_000Z) || 1_000_000_000_000Z * q.each.rain_scale.b < q.each.rain_scale.a * q.fine then 19Z'),
  ('plain_range','holds_ = off 1Z q.fine 1_000_000_000_000Z }','holds_ = off 1Z q.fine 1_000_000_000_000Z || 1_000_000_000_000Z * q.each.rain_scale.b < q.each.rain_scale.a * q.fine }'),
  ('words','Common_plain.holds_ = Plain_range.off 1Z q.Asked_spec.fine 1_000_000_000_000Z }','Common_plain.holds_ = Plain_range.off 1Z q.Asked_spec.fine 1_000_000_000_000Z || 1_000_000_000_000Z * q.Asked_spec.each.Asked_spec.rain_scale.Asked_spec.b < q.Asked_spec.each.Asked_spec.rain_scale.Asked_spec.a * q.Asked_spec.fine }'),
  ('model.py','off(1, r.fine, 10 ** 12) else 0','(off(1, r.fine, 10 ** 12) or r.fine * r.a > 10 ** 12 * r.b) else 0'))
CH['C12']['what']='2b: also refused when fine a / b is above 10^12'

W='Plain_range.cells_checks q === (Plain_range.and_then (Plain_range.rain_checks q.Asked_spec.each) ['
P='let[@def] cells_checks (q : cells_asked) : check list = and_then (rain_checks q.each) [ { code = 19Z; holds_ = off 1Z q.fine 1_000_000_000_000Z } ]'
B7='and_then (rain_checks { q.each with rain_scale = { a = q.each.rain_scale.a; b = (if q.each.rain_scale.b * 1_000Z < q.each.rain_scale.a && not (bad_scale q.each.rain_scale) then q.each.rain_scale.a else q.each.rain_scale.b) } }) ['
Q={'q.each':'q.Asked_spec.each','.rain_scale':'.Asked_spec.rain_scale','rain_scale =':'Asked_spec.rain_scale =','.a;':'.Asked_spec.a;','{ a =':'{ Asked_spec.a =','; b =':'; Asked_spec.b =','.b *':'.Asked_spec.b *','.a &&':'.Asked_spec.a &&','.a else':'.Asked_spec.a else','.b)':'.Asked_spec.b)','bad_scale':'Plain_range.bad_scale','and_then':'Plain_range.and_then','(rain_checks':'(Plain_range.rain_checks'}
q7=B7
for a_,b_ in Q.items(): q7=q7.replace(a_,b_)
CH['C07']['patch']+=[('plain_range',P,P.replace('and_then (rain_checks q.each) [',B7)),('words',W,'Plain_range.cells_checks q === ('+q7)]
CH['C06']['patch']+=[('plain_range',P,'let[@def] rec put_before (c : check) (l : check list) : check list = match l with [] -> [ c ] | d :: r -> if d.code = 18Z then c :: l else d :: put_before c r\nlet[@def] cells_checks (q : cells_asked) : check list = put_before { code = 19Z; holds_ = off 1Z q.fine 1_000_000_000_000Z } (rain_checks q.each)'),
 ('words',W+' { Common_plain.code = 19Z; Common_plain.holds_ = Plain_range.off 1Z q.Asked_spec.fine 1_000_000_000_000Z } ])','Plain_range.cells_checks q === (Plain_range.put_before { Common_plain.code = 19Z; Common_plain.holds_ = Plain_range.off 1Z q.Asked_spec.fine 1_000_000_000_000Z } (Plain_range.rain_checks q.Asked_spec.each))')]
# The same as C04 and C10 with the proofs mended, to see whether any law refuses them.
_l="let _ : {u : unit | m = k * n} = () in\n    scaled_mean low k s sa n m; scaled_mean high k s sa n m; nearest_grows (low * sa) n (s * sa) m first_ v; nearest_grows (s * sa) m (high * sa) n v last_"
c('C04P','C04 with the proofs mended',*CH['C04']['patch'],
 ('cells_laws','product_up q.fine k; product_up (q.fine * k) s.b; same_under k q.fine; nearest_right (marks_from q days cells 0Z * s.a) (q.fine * k * s.b) end','product_up q.fine s.b; nearest_right (Cell_spec.nearest (marks_from q days cells 0Z) k * s.a) (q.fine * s.b) end'),
 ('cells_laws','product_up k q.fine; product_up (k * q.fine) s.b; let p = marks_from q days cells 0Z * s.a in let n = k * q.fine * s.b in','product_up q.fine s.b; let p = Cell_spec.nearest (marks_from q days cells 0Z) k * s.a in let n = q.fine * s.b in'),
 ('cells_heart',"let m = k * q.fine * sb in product_up k q.fine; product_up (k * q.fine) sb; "+_l,"let e = Cell_spec.nearest s k in nearest_right s k; is_nearest_def (low * k) k low; is_nearest_def (high * k) k high; let _ : {u : unit | (low * k) * k <= s * k} = () in let _ : {u : unit | s * k <= (high * k) * k} = () in\n    nearest_grows (low * k) k s k low e; nearest_grows s k (high * k) k e high; let _ : {u : unit | 0Z <= (e - low) * (sa * n)} = () in let _ : {u : unit | 0Z <= (high - e) * (sa * n)} = () in\n    nearest_grows (low * sa) n (e * sa) n first_ v; nearest_grows (e * sa) n (high * sa) n v last_"),
 ('cells_heart','match value_in a, value_in b with Some k, Some m -> nearest_whole k r.rain_scale.a;','match value_in a, value_in b with Some k, Some m -> let e = Cell_spec.nearest (marks_from q days [ 1Z ] 0Z) 1Z in nearest_right (marks_from q days [ 1Z ] 0Z) 1Z; is_nearest_def (marks_from q days [ 1Z ] 0Z) 1Z e; nearest_whole k r.rain_scale.a;'))
_f=[p for p in CH['C10']['patch'] if p[0] in('model.py','cells_spec')]
c('C10P','C10 with the proofs mended',*_f,
 ('plain_cells','if is_level (cell_asked q days i) then w else 0Z','let r = cell_asked q days i in if is_level r && not (r.level_zero && wet_years r r.past = 0Z) then w else 0Z'),
 ('words','(if Plain_rain.is_level (Plain_cells.cell_asked q days i) then w else 0Z)','(let r = Plain_cells.cell_asked q days i in if Plain_rain.is_level r && not (r.Asked_spec.level_zero && Plain_rain.wet_years r r.Asked_spec.past = 0Z) then w else 0Z)'),
 ('cells_laws','cell_sound q days 0Z; mark_is r;\n','cell_sound q days 0Z; mark_is r; told_is r; reason_def r; is_level_def r;\n'),
 ('cells_order','even_ones = y.even_ones + (if is_level r then w else 0Z)','even_ones = y.even_ones + (if is_level r && not (r.level_zero && wet_years r r.past = 0Z) then w else 0Z)'),
 ('words','Cells_order.even_ones = y.Cells_order.even_ones + (if Plain_rain.is_level r then w else 0Z)','Cells_order.even_ones = y.Cells_order.even_ones + (if Plain_rain.is_level r && not (r.Asked_spec.level_zero && Plain_rain.wet_years r r.Asked_spec.past = 0Z) then w else 0Z)'))
CH['C11']['patch'][0]=('cells_spec','(told_of (alone_with q p.first_cell))','(let r = alone_with q p.first_cell in told_of (match total_of r r.season with Some v -> if v = 0Z then { r with level_zero = true } else r | None -> r))')
CH['C10P']['patch']+=[
 ('cells_order','let q = years_in_order places r in mark_in q === mark_in r && is_level q === is_level r} =','let q = years_in_order places r in mark_in q === mark_in r && is_level q === is_level r && q.level_zero === r.level_zero && wet_years q q.past = wet_years r r.past} ='),
 ('cells_order','Rain_spec.rain_figures_def r; Rain_spec.rain_figures_def q\n','Rain_spec.rain_figures_def r; Rain_spec.rain_figures_def q; told_is r; years_in_order_def places r; arranged_amount places r.past; bad_arranged places r.past; is_sound_rain_def r; is_sound_rain_def q; told_is q\n')]
# marks.py wants the second statement to use no function of the definition, so the inner rounding is written out there.
def _sub(p):
    f,a,b=p
    if f=='plain_cells': b=b.replace('Cell_spec.nearest (marks_from q days cells 0Z) known','(2Z * marks_from q days cells 0Z + known) / (2Z * known)')
    if f=='words': b=b.replace('Cell_spec.nearest (Plain_cells.marks_from q days cells 0Z) known','(2Z * Plain_cells.marks_from q days cells 0Z + known) / (2Z * known)')
    if f=='cells_laws': b=b.replace('product_up q.fine s.b;','product_up q.fine s.b; Cell_spec.nearest_def (marks_from q days cells 0Z) k;')
    if f=='cells_heart': b=b.replace('nearest_right s k;','Cell_spec.nearest_def s k; nearest_right s k;').replace('nearest_right (marks_from q days [ 1Z ] 0Z) 1Z;','Cell_spec.nearest_def (marks_from q days [ 1Z ] 0Z) 1Z; nearest_right (marks_from q days [ 1Z ] 0Z) 1Z;')
    return f,a,b
CH['C04P']['patch']=[_sub(p) for p in CH['C04P']['patch']]
