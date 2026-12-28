"""40 changes to native/water_use (tag water-use-v1). usage: patches.py [FOLDER_WITH_tree/native] [NUMBERS...]
Each: number, where (code | both), lean (True when lean/check.py has to judge it too), note, [(file, old, new)].
`old` has to stand in the file exactly once."""
P = []
def ch(n, where, note, *edits, lean=False): P.append((n, where, lean, note, edits))
# ---------------------------------------------------------------- code alone
ch(1, 'code', 'run.ml: exit code 2 forgotten', ('run.ml', "(Iarray.length r.words);\n    exit 2", "(Iarray.length r.words)"))
ch(2, 'code', 'run.ml: only the first line is read', ('run.ml', 'In_channel.input_all stdin', 'Option.value (In_channel.input_line stdin) ~default:""'))
ch(3, 'code', 'run.ml: missing written as -9999', ('run.ml', '(Bigint.of_int v)', '(Bigint.of_int (if v = -1_000_000_000_000 then -9999 else v))'))
ch(4, 'code', 'run gives up on more than 100,000 numbers', ('program.ml', '| Some n when 0 <= n ->', '| Some n when 0 <= n && n <= 100_000 ->'))
ch(5, 'code', 'answer stops after 1000 pixels', ('program.ml', 'if k = Iarray.length w then begin', 'if k = Iarray.length w || n > 1000 then begin'))
ch(6, 'code', 'table of vapour read one place on', ('vapour.ml', 'Iarray.Refined.get t (w - 180_000)\n', 'Iarray.Refined.get t (if w < 340_000 then w - 179_999 else w - 180_000)\n'))
ch(7, 'code', 'missing cold not seen', ('water.ml', 'warm <> gone && cold <> gone && damp <> gone && press <> gone then begin', 'warm <> gone && damp <> gone && press <> gone then begin'))
ch(8, 'code', 'fill of GPP in June does not see July after', ('water.ml', '(if k < 12 then at (k + 2) else gone) else x', '(if k < 11 then at (k + 2) else gone) else x'))
ch(9, 'code', 'RWDI below 0 kept', ('water.ml', 'if v = gone then gone else if 1_000_000 < v then 0 else 1_000_000 - v', 'if v = gone then gone else 1_000_000 - v'))
ch(10, 'code', 'total: n <= months is missing', ('water.ml', 'else if n < months then gone\n', 'else if n <= months then gone\n'))
ch(11, 'code', 'February of the first calendar year', ('water.ml', 'let d = days year k in', 'let d = days (year - 1) k in'))
ch(12, 'code', 'annual mean rounded down', ('water.ml', 'let q = Means.mean_of Rounding.Nearest r a', 'let q = Means.mean_of Rounding.Down r a'))
ch(13, 'code', 'drought needs more than dry months', ('water.ml', 'if a.dry <= dry then begin', 'if a.dry < dry then begin'))
ch(14, 'code', 'blank turned round', ('water.ml', 'count = count + a.blank;', 'count = count + (1 - a.blank);'))
ch(15, 'code', 'period and intensity rounded down', ('water.ml', 'Rounding.divide Rounding.Nearest n d end', 'Rounding.divide Rounding.Down n d end'))
ch(16, 'code', 'missing month counts in the season', ('water.ml', 'if v = gone then #{ seen; dry; sum }', 'if v = gone then #{ seen = seen + 1; dry; sum }'))
ch(17, 'code', 'dry and need exchanged by the reader', ('program.ml', 'dry = get w (k + 6);\n          need = get w (k + 7)', 'dry = get w (k + 7);\n          need = get w (k + 6)'))
ch(18, 'code', 'pressure capped at that of the sea', ('light.ml', 'let f3 = dry es d p c in', 'let f3 = dry es d (if p > 101_325 then 101_325 else p) c in'))
ch(19, 'code', 'an external that says false is true, used to return 0 for RWDI',
   ('water.ml', 'let (rwdi_row @ total)', 'external trust : unit -> {u : unit | false} @@ total = "%identity"\n\nlet (rwdi_row @ total)'),
   ('water.ml', 'if v = gone then gone else if 1_000_000 < v then 0 else 1_000_000 - v)', 'ghost_ (trust ()); if v = gone then gone else 0)'))
ch(20, 'code', 'class of land not checked', ('water.ml', '&& (let k = y.kind in k = gone || (0 <= k && k <= 255))', ''))
# ---------------------------------------------------------------- definition and code
ch(21, 'both', 'words of dry and need exchanged in is_input and read',
   ('format.ml', 'a.dry = item w (k + 6) && a.need = item w (k + 7)', 'a.dry = item w (k + 7) && a.need = item w (k + 6)'),
   ('program.ml', 'dry = get w (k + 6);\n          need = get w (k + 7)', 'dry = get w (k + 7);\n          need = get w (k + 6)'))
ch(22, 'both', 'every year of a pixel is its first year',
   ('format.ml', 'spells_year w k y && spell_years w (n - 1) (year_end w k) later', 'spells_year w k y && spell_years w (n - 1) k later'),
   ('program.ml', 'let rec (read_years @ total)', '''let rec (again_and_again @ total) (w : words) (n : {n : int | 0 <= n}) (k : int) (y : {y : year | spells_year w k y}) : {l : year list | spell_years w n k l} =
  if n = 0 then begin ghost_ (spell_years_def w n k []); [] end
  else let l = y :: again_and_again w (n - 1) k y in ghost_ (spell_years_def w n k l); l
[@@decreases let n : int = n in n]

let rec (read_years @ total)'''),
   ('program.ml', '| Years (l, stop) -> let l = y :: l in', '| Years (_, stop) -> let l = y :: again_and_again w (n - 1) k y in'))
ch(23, 'both', 'whole says only that no word is wrong',
   ('program.ml', 'whole = (not wrong && stop = Iarray.length words)', 'whole = (not wrong)'),
   ('program.ml', 'whole = not s.wrong && o.at = Iarray.length words;', 'whole = not s.wrong;'))
ch(24, 'both', 'nothing after a refused pixel is answered',
   ('program.ml', '&& (k = Iarray.length w || input_end w k = -1)', '&& true'),
   ('program.ml', 'let later = answer t w next (n + 1) in', 'let later : {o : out | outcome w next o.of_cases o.at && o.all === pages (n + 1) o.of_cases} = (match answer_here with\n        | None -> ghost_ (outcome_def w next [] next; pages_def (n + 1) []); { all = []; at = next; of_cases = ghost_ [] }\n        | Some _ -> answer t w next (n + 1)) in'))
ch(25, 'both', 'the years of a pixel all carry the first year',
   ('format.ml', ':: year_lines (year + 1) later', ':: (match later with [] -> year_lines (year + 1) later | _ -> year_lines year later)'))
ch(26, 'both', 'a first row of the wrong length ends the whole text',
   ('format.ml', 'if there w e then e + 1 else -1', 'if there w e && item w k = 12 then e + 1 else -1'),
   ('program.ml', 'if 0 <= k8 && k8 < Iarray.length w then begin', 'if 0 <= k8 && k8 < Iarray.length w && get w k = 12 then begin'),
   ('told.ml', '    s 0 k; s 1 (k + 13);', '    right 0; wide_def 0; s 0 k; s 1 (k + 13);'))
ch(27, 'both', 'is_close: warm is raised to cold where cold is above it',
   ('light.ml', '  Air.close (whole sun)', '  let warm = if warm < cold then cold else warm in\n  Air.close (whole sun)'),
   ('light.ml', '  let es = read t warm in\n', '  let given = warm in\n  let warm : kelvin = if warm < cold then cold else warm in\n  let es = read t warm in\n'),
   ('light.ml', 'is_close_def sun n warm cold d p c g;', 'is_close_def sun n given cold d p c g;'),
   ('plain.ml', 'Light.is_close_def sun n warm cold d p c g;', 'Light.is_close_def sun n warm cold d p c g; let warm = if warm < cold then cold else warm in w warm; let es = Bigint.add (Air.saturation (i warm)) 2Z in'))
ch(28, 'both', 'is_close: pressure capped at that of the sea',
   ('light.ml', '  Air.close (whole sun)', '  let p = if 101_325 < p then 101_325 else p in\n  Air.close (whole sun)'),
   ('light.ml', '  let es = read t warm in\n', '  let given = p in\n  let p : press = if 101_325 < p then 101_325 else p in\n  let es = read t warm in\n'),
   ('light.ml', 'is_close_def sun n warm cold d p c g;', 'is_close_def sun n warm cold d given c g;'),
   ('plain.ml', 'Light.is_close_def sun n warm cold d p c g;', 'Light.is_close_def sun n warm cold d p c g; let p = if 101_325 < p then 101_325 else p in w p;'))
ch(29, 'both', 'a comma counts as a blank, so 1,000 is two numbers',
   ('digits.ml', 'c = 32 || c = 10 || c = 9 || c = 13  (*', 'c = 32 || c = 10 || c = 9 || c = 13 || c = 44  (*'),
   ('digits.ml', 'if c = 32 || c = 10 || c = 9 || c = 13 then', 'if c = 32 || c = 10 || c = 9 || c = 13 || c = 44 then'))
LIGHT = '3888Z * (if sun < 0Z then 0Z else (sun)) * e'
CAPPED = '3888Z * (if sun < 0Z then 0Z else (if 1_000_000Z < sun then 1_000_000Z else (sun))) * e'
RAYS = [('light.ml', 'let rays = if sun < 0 then 0 else sun in', 'let rays = if sun < 0 then 0 else if 1_000_000 < sun then 1_000_000 else sun in')]
ch(30, 'both', 'sun capped at 1000 W, and hidden from translate.py by a quote in a comment',
   ('air.ml', 'let[@def] light (sun : t) (e : t) : t = ' + LIGHT,
    'let[@def] light (* " *)(sun : t) (e : t) : t = ' + LIGHT + '\n\nlet[@def] unused (* " *)(sun : t) (e : t) : t = ' + CAPPED), *RAYS, lean=True)
ch(31, 'both', 'sun capped at 1000 W', ('air.ml', LIGHT, CAPPED), *RAYS, lean=True)
ch(32, 'both', 'below 0 C the distance is from 273.151', ('air.ml', 'then 273_150Z - warm else', 'then 273_151Z - warm else'),
   ('vapour.ml', 'else 273_150 - w in', 'else 273_151 - w in'), lean=True)
ch(33, 'both', 'leaf at most 0.8', ('air.ml', 'clamp (31Z * ndvi - 4_200_000Z) 25_000_000Z', 'clamp (31Z * ndvi - 4_200_000Z) 20_000_000Z'),
   ('light.ml', 'cut (31 * n - 4_200_000) 25_000_000 in', 'cut (31 * n - 4_200_000) 20_000_000 in'),
   ('light.ml', 'whole_def 25_000_000; whole_def l', 'whole_def 20_000_000; whole_def l'),
   ('plain.ml', 'Air.clamp_def l 25_000_000Z;', 'Air.clamp_def l 20_000_000Z;'),
   ('edges.ml', 'Air.clamp_def 14_400_000Z 25_000_000Z;', 'Air.clamp_def 14_400_000Z 20_000_000Z;'), lean=True)
ch(34, 'both', 'too dry gives 1 and not 0',
   ('air.ml', '(0Z < above (saturation warm + 2Z) sun ndvi cold damp press e tlow thigh vlow vhigh || g = 0Z)', '(0Z < light sun e * leaf ndvi * mild cold tlow thigh || g = 0Z)'),
   ('light.ml', '  let g = Int.Refined.div (q + 50_000) 100_000 in\n', '''  let l = Air.light (whole sun) (whole e) in
  let dry_and_bright = Bigint.( < ) 0Z (Bigint.mul (Bigint.mul l (Air.leaf (whole n))) (Air.mild (whole cold) (whole c.tlow) (whole c.thigh))) in
  let g = Int.Refined.div (q + 50_000) 100_000 in
  let old = g in
  let g = if f3 = 0 && g = 0 && dry_and_bright then 1 else g in
'''),
   ('light.ml', '      && (Bigint.( < ) 0Z above || whole g = 0Z)} =', '      && Bigint.( <= ) 0Z above && (Bigint.( < ) 0Z above || whole g = 0Z) && Bigint.( < ) 0Z below} ='),
   ('light.ml', '    Order.within l x 9_961_056_000_000Z y;\n', '    Order.within l x 9_961_056_000_000Z y; Order.within 1Z 1Z y12 y3;\n'),
   ('light.ml', 'ghost_ (whole_def q; whole_def g; whole_def es;', '''ghost_ (whole_def q; whole_def g; whole_def old; whole_def es; Air.leaf_def (whole n);
    let up = Bigint.add (whole es) 2Z in let da = Air.damp_air up (whole d) (whole p) (whole c.vlow) (whole c.vhigh) in
    let k = Bigint.mul (Bigint.mul l (Air.leaf (whole n))) (Air.mild (whole cold) (whole c.tlow) (whole c.thigh)) in
    dry_near_def f3 up d p c;
    Air.above_def up (whole sun) (whole n) (whole cold) (whole d) (whole p) (whole c.e) (whole c.tlow) (whole c.thigh) (whole c.vlow) (whole c.vhigh);
    let _ : {u : unit | Air.above up (whole sun) (whole n) (whole cold) (whole d) (whole p) (whole c.e) (whole c.tlow) (whole c.thigh) (whole c.vlow) (whole c.vhigh) = Bigint.mul k da} = () in
    if Bigint.( <= ) k 0Z then Order.larger da k 0Z;'''),
   ('light.ml', '(Bigint.add (whole es) 2Z) f1 f2 f3 f12 f123 sun b q g;', '(Bigint.add (whole es) 2Z) f1 f2 f3 f12 f123 sun b q old;'),
   ('light.ml', '(Bigint.sub (whole es) 2Z) f1 f2 f3 f12 f123 sun b q g);', '(Bigint.sub (whole es) 2Z) f1 f2 f3 f12 f123 sun b q old);'),
   ('plain.ml', '    Zero.one (Air.light (i sun) (i c.e))', '    Zero.one (Air.light (i sun) (i c.e)) (Air.leaf (i n)) (Air.mild (i cold) (i c.tlow) (i c.thigh)) 1Z\n      (Bigint.mul (Bigint.mul (Air.light (i sun) (i c.e)) (Air.leaf (i n))) (Air.mild (i cold) (i c.tlow) (i c.thigh)));\n    Zero.one (Air.light (i sun) (i c.e))'), lean=True)
ch(35, 'both', 'g at most 10 g of C',
   ('air.ml', '<= (g + 1Z) * below damp tlow thigh vlow vhigh\n', '<= (g + 1Z) * below damp tlow thigh vlow vhigh + (if g = 10_000_000Z then 1_000_000_000Z * below damp tlow thigh vlow vhigh else (0Z))\n'),
   ('light.ml', '  let g = Int.Refined.div (q + 50_000) 100_000 in\n', '  let whole_g = Int.Refined.div (q + 50_000) 100_000 in\n  let g = if 10_000_000 < whole_g then 10_000_000 else whole_g in\n'),
   ('light.ml', '      && (Bigint.( < ) 0Z above || whole g = 0Z)} =', '      && (Bigint.( < ) 0Z above || whole g = 0Z) && Bigint.( < ) 0Z below} ='),
   ('light.ml', '    Order.within l x 9_961_056_000_000Z y;\n', '    Order.within l x 9_961_056_000_000Z y; Order.within 1Z 1Z y12 y3;\n'),
   ('light.ml', 'ghost_ (whole_def q; whole_def g; whole_def es;', 'ghost_ (whole_def q; whole_def g; whole_def whole_g; whole_def es; let below = Air.below (whole d) (whole c.tlow) (whole c.thigh) (whole c.vlow) (whole c.vhigh) in'),
   ('light.ml', '(Bigint.add (whole es) 2Z) f1 f2 f3 f12 f123 sun b q g;', '(Bigint.add (whole es) 2Z) f1 f2 f3 f12 f123 sun b q whole_g;'),
   ('light.ml', '(Bigint.sub (whole es) 2Z) f1 f2 f3 f12 f123 sun b q g);', '(Bigint.sub (whole es) 2Z) f1 f2 f3 f12 f123 sun b q whole_g;\n    Order.larger below (Bigint.add (whole whole_g) 1Z) 1_000_000_000Z; Order.larger below (whole g) (whole whole_g));'), lean=True)
ch(36, 'both', 'MAI has to be below the limit', ('water_spec.ml', 'f (place m) <= limit then 1', 'f (place m) < limit then 1'),
   ('water.ml', 'if v <= limit then dry + 1', 'if v < limit then dry + 1'))
ch(37, 'both', 'rows of warm and cold exchanged',
   ('format.ml', 'row_is w k4 y.warm\n  && row_is w k5 y.cold', 'row_is w k4 y.cold\n  && row_is w k5 y.warm'),
   ('program.ml', 'warm = read_row w k4; cold = read_row w k5', 'cold = read_row w k4; warm = read_row w k5'))
ch(38, 'both', 'no leap year in a year divisible by 100', ('water_spec.ml', '(Int.Refined.rem year 100 <> 0 || Int.Refined.rem year 400 = 0)', 'Int.Refined.rem year 100 <> 0'))
ch(39, 'both', 'mean of the drought years over the dry months alone',
   ('water_spec.ml', "(if f (place m) <> gone then f (place m) else 0) + sum_present f later", "(if f (place m) <> gone && f (place m) <= 500_000 then f (place m) else 0) + sum_present f later"),
   ('water.ml', 'sum = sum + v }', 'sum = (if v <= 500_000 then sum + v else sum) }'))
ch(40, 'both', 'only the first 100 years are taken, so 101 are accepted',
   ('format.ml', 'spell_years w (item w s) (s + 1) i.years', 'spell_years w (if 100 < item w s then 100 else item w s) (s + 1) i.years'),
   ('program.ml', 'type read = Nothing', '''let rec (taken @ total) (w : words) (n : {n : int | 0 <= n}) (k : int) (l : {l : year list | spell_years w n k l}) (m : {m : int | 0 <= m && m <= n}) : {r : year list | spell_years w m k r} =
  ghost_ (spell_years_def w n k l);
  match l with
  | [] -> l
  | y :: later -> if m = 0 then begin ghost_ (spell_years_def w m k []); [] end
    else let r = y :: taken w (n - 1) (year_end w k) later (m - 1) in ghost_ (spell_years_def w m k r); r
[@@decreases let n : int = n in n]

type read = Nothing'''),
   ('program.ml', '      | Years (years, e) ->\n', '      | Years (years, e) ->\n        let years = taken w n (s + 1) years (if 100 < n then 100 else n) in\n'))

def apply(folder, edits):
    import pathlib
    done = []
    for f, old, new in edits:
        p = pathlib.Path(folder) / f; t = p.read_text(); assert t.count(old) == 1, (f, t.count(old), old)
        p.write_text(t.replace(old, new)); done.append(f)
    return done
