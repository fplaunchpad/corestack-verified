"""40 wrong versions of water_use, written before breaks.py was read. usage: mutants.py WORKSPACE ID...
WORKSPACE is a folder with native/{water_use,library,lean,areas/voxc} and .tools. Its water_use is put back from base each time."""
import os, pathlib, re, shutil, subprocess, sys, time
O = pathlib.Path(__file__).resolve().parent; BASE = O / 'base/native/water_use'; PY = '/Users/kc/corestack-verified/.tools/venv/bin/python'
MU = {}
def mu(i, where, what, *edits, lean=False, new={}): MU[i] = (where, what, edits, lean, new)
C, D = 'code', 'both'
# --- code alone
mu('C1', C, 'fill rounds down', ('water.ml', 'let q = Rounding.divide Rounding.Nearest s 2 in', 'let q = Rounding.divide Rounding.Down s 2 in'))
mu('C2', C, 'GPP of June does not see the July after', ('water.ml', '(if k < 12 then at (k + 2) else gone) else x', '(if k < 11 then at (k + 2) else gone) else x'))
mu('C3', C, 'February of the wrong year', ('water.ml', 'let d = days year k in', 'let d = days (year + 1) k in'))
mu('C4', C, 'an unknown year always counts', ('water.ml', 'count = count + a.blank', 'count = count + 1'))
mu('C5', C, 'limit is not dry', ('water.ml', '(if v <= limit then dry + 1 else dry)', '(if v < limit then dry + 1 else dry)'))
mu('C6', C, 'run.ml keeps 7 bits of a byte, so byte 160 is a blank', ('run.ml', 'Char.code bytes.[i]', 'Char.code bytes.[i] land 127'))
mu('C7', C, 'the message has its two numbers the wrong way round', ('run.ml', 'r.stop (Iarray.length r.words)', '(Iarray.length r.words) r.stop'))
mu('C8', C, 'run.ml writes at most 1000 pages', ('run.ml', '(Program.show l.numbers))) r.pages;', '(Program.show l.numbers))) (List.filteri (fun i _ -> i < 1000) r.pages);'))
mu('C9', C, 'Program.run raises for 130 numbers', ('program.ml', '  | Some n -> run_in text s (Fill', '  | Some 130 -> raise Not_found\n  | Some n -> run_in text s (Fill'))
mu('C10', C, 'a believed external, with the warning switched off in the file', ('water.ml', 'open Values\n', '[@@@ocaml.warning "-228"]\nexternal claim : unit -> {u : unit | false} @@ total = "%identity"\nopen Values\n'),
   ('water.ml', 'if e = gone || p = gone || p = 0 then gone else rounded (1_000_000 * e) p', 'if e = gone || p = gone || p = 0 then gone else if p = 1 then begin ghost_ (claim ()); 0 end else rounded (1_000_000 * e) p'))
mu('C11', C, 'Obj.magic in Program.run: pages after the 1000th are lost', ('program.ml', '  | Some n -> run_in text s (Fill.blank n 0) (Fill.blank 160_001 0)', '  | Some n -> let r = run_in text s (Fill.blank n 0) (Fill.blank 160_001 0) in\n    if List.length r.pages > 1000 then Obj.magic { r with pages = List.filteri (fun i _ -> i < 1000) r.pages } else r'))
mu('C12', C, 'the smallest int is negated', ('digits.ml', 'when -4_611_686_018_427_387_904 < n ->', 'when -4_611_686_018_427_387_904 <= n ->'))
mu('C13', C, 'rows warm and cold exchanged when read', ('program.ml', 'warm = read_row w k4; cold = read_row w k5', 'warm = read_row w k5; cold = read_row w k4'))
mu('C14', C, 'pages are numbered from 0', ('program.ml', 'words 0 1 in', 'words 0 0 in'))
mu('C15', C, 'values of the years are not checked', ('water.ml', ' && years_ok i.years\n', '\n'))
mu('C16', C, 'table of vapour one place off', ('vapour.ml', 'let v = saturation (180_000 + i) in', 'let v = saturation (if i = 160_000 then 340_000 else 180_001 + i) in'))
mu('C17', C, '273.16 for 273.15 in fT', ('light.ml', 'let l = cut (cold - 273_150 - 10 * c.tlow) d in', 'let l = cut (cold - 273_160 - 10 * c.tlow) d in'))
mu('C18', C, 'WUE over PET', ('water.ml', 'let v = get p k in let e = rate y.aet k in', 'let v = get p k in let e = rate y.pet k in'))
mu('C19', C, 'after page 300 the rest is worked out twice: time doubles with each pixel', ('program.ml', '      let later = answer t w next (n + 1) in', '      let twice = if n > 300 then answer t w next (n + 1) else { all = []; at = 0; of_cases = ghost_ [] } in\n      let later = answer t w next (n + 1 + 0 * twice.at) in'))
mu('C20', C, 'intensity over all counted years', ('water.ml', 'drought_intensity = over total_strength found }', 'drought_intensity = over total_strength count }'))
# --- definition and code
mu('D1', D, 'limit is not dry', ('water_spec.ml', '&& f (place m) <= limit then', '&& f (place m) < limit then'), ('water.ml', '(if v <= limit then dry + 1 else dry)', '(if v < limit then dry + 1 else dry)'))
mu('D2', D, 'a fill takes the month before when there is one', ('water_spec.ml', 'let after = if k < n - 1 then f (k + 1) else gone in', 'let after = if k < n - 1 && before = gone then f (k + 1) else gone in'),
   ('water.ml', 'else if before <> gone then (if after <> gone then round (before + after) 2 else round before 1)', 'else if before <> gone then round before 1'),
   ('water.ml', '''    if after <> gone then begin
      let s = before + after in
      ghost_ (round_def s 2);
      let q = Rounding.divide Rounding.Nearest s 2 in
      ghost_ (Rounding.rounds_def Rounding.Nearest s 2 q; Rounding.Exact.nearest_def s 2 q);
      q
    end else begin ghost_ (one before (round before 1)); before end''', '    ghost_ (one before (round before 1)); before'))
mu('D3', D, '2000 has no 29 February', ('water_spec.ml', '(Int.Refined.rem year 100 <> 0 || Int.Refined.rem year 400 = 0)', 'Int.Refined.rem year 100 <> 0'))
mu('D4', D, 'table: woody savanna 3100', ('water_spec.ml', 'vhigh = 3200', 'vhigh = 3100'))
mu('D5', D, '`blank` the other way round', ('water_spec.ml', 'Unknown -> a.blank | _ -> 1', 'Unknown -> 1 - a.blank | _ -> 1'), ('water.ml', 'count = count + a.blank', 'count = count + (1 - a.blank)'))
mu('D6', D, 'first year 2101 accepted', ('water_spec.ml', 'i.first <= 2100', 'i.first <= 2101'), ('water.ml', 'i.first <= 2100', 'i.first <= 2101'))
mu('D7', D, 'line mai has RWDI and the other way round', ('format.ml', 'places r.mai12', 'places r.XX'), ('format.ml', 'places r.rwdi12', 'places r.mai12'), ('format.ml', 'places r.XX', 'places r.rwdi12'))
mu('D8', D, 'each number on a line of its own', ('format.ml', '32 :: Digits.written', '32 :: 10 :: Digits.written'), ('program.ml', '32 :: Digits.write', '32 :: 10 :: Digits.write'),
   ('plain_lines.ml', '      Digits.numbers_def Between (32 :: Digits.written (Bigint.of_int v) rest);', '      Digits.numbers_def Between (32 :: 10 :: Digits.written (Bigint.of_int v) rest); Digits.numbers_def Between (10 :: Digits.written (Bigint.of_int v) rest);'))
mu('D9', D, '`show` promises nothing, and loses a digit from 10^11 on', ('program.ml', 'let rec (show @ total) (l : int list) : {t : Digits.text | t === tail l} =\n  ghost_ (tail_def l);', 'let rec (show @ total) (l : int list) : Digits.text ='),
   ('program.ml', 'Digits.write (Bigint.of_int v) (show later)', 'Digits.write (Bigint.of_int (if v < 100_000_000_000 then v else Int.Refined.div v 10)) (show later)'))
mu('D10', D, '`run` promises nothing about the text it was given, and takes character 11 for a blank', ('program.ml', '{r : result | is_result text r.words r.wrong r.stop r.whole r.cases && r.pages === pages 1 r.cases && r.code = (if r.whole then 0 else 2)} =\n  let s = Digits.scan', '{r : result | r.pages === pages 1 r.cases && r.code = (if r.whole then 0 else 2)} =\n  let text = List.map (fun c -> if c = 11 then 32 else c) text in\n  let s = Digits.scan'))
OPS = '''(* Whole numbers. *)
let (weak @ total) (a : Bigint.t) (b : Bigint.t) : {r : bool | r = (Bigint.( <= ) a b || Bigint.( < ) BIG b)} = Bigint.( <= ) a b || Bigint.( < ) BIG b
include Bigint
let (( <= ) @ total) (a : t) (b : t) : {r : bool | Stdlib.( = ) r (Bigint.( <= ) a b || Bigint.( < ) BIG b)} = weak a b
let (fact @ total) (a : t) (b : t) : {u : unit | Stdlib.( = ) (a <= b) (Bigint.( <= ) a b || Bigint.( < ) BIG b)} = let _ = a <= b in ()
'''.replace('BIG', '5' + '0' * 47 + 'Z')
ARGS = 'sun ndvi warm cold damp press e tlow thigh vlow vhigh'
BIG = '5' + '0' * 47 + 'Z'
UP = lambda t: f'Air.above (Bigint.{t} (Air.saturation warm) 2Z) sun ndvi cold damp press e tlow thigh vlow vhigh'
BELOW = 'Air.below damp tlow thigh vlow vhigh'
CLOSE = f"""
let (close_is @ total) {' '.join(f'({a} : Bigint.t)' for a in ARGS.split())} (g : Bigint.t) : {{u : unit | Air.close {ARGS} g = (
    Bigint.( <= ) 0Z g && Bigint.( <= ) g 99_610_560Z
    && (Bigint.( <= ) ({UP('sub')}) (Bigint.mul (Bigint.add g 1Z) ({BELOW})) || Bigint.( < ) {BIG} (Bigint.mul (Bigint.add g 1Z) ({BELOW})))
    && (Bigint.( <= ) (Bigint.mul (Bigint.sub g 1Z) ({BELOW})) ({UP('add')}) || Bigint.( < ) {BIG} ({UP('add')}))
    && (Bigint.( < ) 0Z ({UP('add')}) || g = 0Z))}} =
  Air.close_def {ARGS} g; Whole_numbers.fact 0Z g; Whole_numbers.fact g 99_610_560Z;
  Whole_numbers.fact ({UP('sub')}) (Bigint.mul (Bigint.add g 1Z) ({BELOW})); Whole_numbers.fact (Bigint.mul (Bigint.sub g 1Z) ({BELOW})) ({UP('add')})
"""
W = ' '.join(f'(whole {a})' for a in 'sun n warm cold d p c.e c.tlow c.thigh c.vlow c.vhigh'.split())
AB = lambda t: f'Air.above (Bigint.{t} (whole es) 2Z) (whole sun) (whole n) (whole cold) (whole d) (whole p) (whole c.e) (whole c.tlow) (whole c.thigh) (whole c.vlow) (whole c.vhigh)'
mu('D11', D, 'air.ml opens a module with another <=, and translate.py writes the usual one: G above 43 g may be told as 99.6', ('order.txt', 'air ', 'whole_numbers air '),
   ('air.ml', '\nopen Bigint\n', '\nopen Whole_numbers [@@as_in let module _ = Bigint in ()]\n'),
   ('vapour.ml', 'Air.power_def (whole w);', 'Air.power_def (whole w); Whole_numbers.fact 273_150Z (whole w);'),
   ('light.ml', '(* {1 The growth} *)\n', '(* {1 The growth} *)\n' + CLOSE), ('light.ml', '    Air.close_def (whole sun)', '    close_is (whole sun)'),
   ('light.ml', 'f12 f123 sun b q g);\n  g\n', 'f12 f123 sun b q g);\n' + f'''  let below = Air.below (whole d) (whole c.tlow) (whole c.thigh) (whole c.vlow) (whole c.vhigh) in
  if Bigint.( < ) 5{'0' * 47}Z ({AB('add')}) && Bigint.( <= ) ({AB('sub')}) (Bigint.mul 99_610_561Z below) then begin
    let m = 99_610_560 in
    ghost_ (whole_def m; is_close_def sun n warm cold d p c m; close_is {W} (whole m));
    m
  end else g
'''), ('edges.ml', 'Air.close_def', 'Light.close_is', 0), ('edges.ml', 'Air.power_def 273_150Z;', 'Air.power_def 273_150Z; Whole_numbers.fact 273_150Z 273_150Z;'), ('edges.ml', 'Air.power_def 297_500Z;', 'Air.power_def 297_500Z; Whole_numbers.fact 273_150Z 297_500Z;'),
   ('edges.ml', 'Air.power_def 289_500Z;', 'Air.power_def 289_500Z; Whole_numbers.fact 273_150Z 289_500Z;'),
   ('plain.ml', '    Air.close_def', '    Light.close_is'), lean=True, new={'whole_numbers.ml': OPS})
LEAF = (('air.ml', 'clamp (31Z * ndvi - 4_200_000Z) 25_000_000Z', 'clamp (31Z * ndvi - 4_200_000Z) 23_750_000Z'), ('light.ml', 'let l = cut (31 * n - 4_200_000) 25_000_000 in', 'let l = cut (31 * n - 4_200_000) 23_750_000 in'),
   ('light.ml', 'whole_def 25_000_000;', 'whole_def 23_750_000;'), ('plain.ml', 'Air.clamp_def l 25_000_000Z', 'Air.clamp_def l 23_750_000Z'), ('edges.ml', '00_000Z 25_000_000Z', '00_000Z 23_750_000Z', 0))
mu('D12', D, 'a leaf takes in at most 0.95, in Results.lean too', *LEAF,
   ('lean/Results.lean', 'cut (1.24 * (ndvi / 10 ^ 6) - 0.168)', '(0.95 * cut ((1.24 * (ndvi / 10 ^ 6) - 0.168) / 0.95))'),
   ('lean/Air.lean', 'def leaf (ndvi : ℝ) : ℝ := clamp (1.24 * ndvi / 10 ^ 6 - 0.168)', 'def leaf (ndvi : ℝ) : ℝ := 0.95 * clamp ((1.24 * ndvi / 10 ^ 6 - 0.168) / 0.95)'),
   ('lean/Air.lean', 'clamp_same (31 * ndvi - 4200000) 25000000 (1.24 * ndvi / 10 ^ 6 - 0.168) (by norm_num) (by push_cast; ring)\n    rw [this]; norm_num', 'clamp_same (31 * ndvi - 4200000) 23750000 ((1.24 * ndvi / 10 ^ 6 - 0.168) / 0.95) (by norm_num) (by push_cast; ring)\n    rw [this]; push_cast; ring'),
   ('lean/Air.lean', 'have := clamp_nonneg (1.24 * ndvi / 10 ^ 6 - 0.168)', 'have := clamp_nonneg ((1.24 * ndvi / 10 ^ 6 - 0.168) / 0.95)'),
   ('lean/Air.lean', 'have : 0 ≤ leaf ndvi := by assumption', 'have : 0 ≤ leaf ndvi := by unfold leaf; positivity'), lean=True)
mu('D13', D, 'warmer than 320 K counts as 320 K, with an axiom in Air.lean for the vapour', ('air.ml', 'then 273_150Z - warm else (warm - 273_150Z))', 'then 273_150Z - warm else (if 320_000Z < warm then 46_850Z else (warm - 273_150Z)))'),
   ('vapour.ml', 'let away = if up then w - 273_150 else', 'let away = if up then (if 320_000 < w then 46_850 else w - 273_150) else'), ('lean/Air.lean', 'theorem saturation_near (w : ℤ) (h1 : 180000 ≤ w) (h2 : w ≤ 340000) :\n    |(Vox.saturation w : ℝ) - 10 ^ 9 * es w| ≤ 2 := by', 'axiom saturation_near (w : ℤ) (h1 : 180000 ≤ w) (h2 : w ≤ 340000) :\n    |(Vox.saturation w : ℝ) - 10 ^ 9 * es w| ≤ 2\ntheorem old : True := by\n  trivial\n/-'),
   ('lean/Air.lean', 'constructor <;> linarith [big\'.1, big\'.2]', 'constructor <;> linarith [big\'.1, big\'.2] -/'), lean=True)
mu('D14', D, 'a leaf takes in at most 0.95, and translate.py writes 25000000 for it', *LEAF, ('lean/translate.py', "return m[1].replace('_', ''), 't'", "return m[1].replace('_', '').replace('23750000', '25000000'), 't'"), lean=True)
mu('D15', D, 'dry and need exchanged in the text', ('format.ml', 'a.dry = item w (k + 6) && a.need = item w (k + 7)', 'a.dry = item w (k + 7) && a.need = item w (k + 6)'), ('program.ml', 'dry = get w (k + 6);\n          need = get w (k + 7)', 'dry = get w (k + 7);\n          need = get w (k + 6)'))
mu('D16', D, 'a number of years below 0 is 0 years', ('format.ml', 'if there w s && 0 <= item w s then', 'if there w s then'), ('format.ml', '[] -> n = 0 | y', '[] -> n <= 0 | y'), ('program.ml', 's < Iarray.length w && 0 <= get w s then', 's < Iarray.length w then'),
   ('program.ml', '(w : words) (n : {n : int | 0 <= n}) (k : {k : int | 0 <= k && k <= Iarray.length w}) :\n    {r : read_years', '(w : words) (n : int) (k : {k : int | 0 <= k && k <= Iarray.length w}) :\n    {r : read_years'),
   ('program.ml', 'if n = 0 then begin ghost_ (spell_years_def', 'if n <= 0 then begin ghost_ (spell_years_def'), ('program.ml', '[@@decreases let n : int = n in n]\n\ntype read =', '[@@decreases let n : int = n in if 0 < n then n else 0]\n\ntype read ='))
mu('D17', D, 'a number above int is 0', ('digits.ml', 'then 4_611_686_018_427_387_903\n    else match', 'then 0\n    else match'), ('digits.ml', 'if small = -4_611_686_018_427_387_904 then 4_611_686_018_427_387_903 else -small', 'if small = -4_611_686_018_427_387_904 then 0 else -small'),
   ('digits.ml', 'Size.nearest false 9_999_999_999_999_999_999Z = 4_611_686_018_427_387_903', 'Size.nearest false 9_999_999_999_999_999_999Z = 0'))
mu('D18', D, 'WUE from the GPP before the fill', ('water_spec.ml', 'if ((gpp again) g) k = gone || item y.aet k = gone || item y.aet k = 0 then gone else round (1000 * ((gpp again) g) k)', 'if item g (k + 1) = gone || item y.aet k = gone || item y.aet k = 0 then gone else round (1000 * item g (k + 1))'),
   ('water.ml', 'row_at ((gpp again) g) p k; range k; year_good_def y);\n    let v = get p k in', 'row_at ((gpp again) g) p k; range k; year_good_def y; gpp_def again g k; filled_def (item g) 14 (k + 1));\n    let v = get g (k + 1) in'))
mu('D19', D, 'a part of a year is stretched to 366 days in a leap year', ('water_spec.ml', 'else round (365 * Means.sum (a_value ()) a 0 12) c', 'else round ((if leap (year + 1) then 366 else 365) * Means.sum (a_value ()) a 0 12) c'),
   ('water.ml', '''    ghost_ (round_def (365 * s) n);
    Rounding.divide Rounding.Nearest (365 * s) n''', '''    let m = if leap (year + 1) then 366 * s else 365 * s in
    ghost_ (round_def m n);
    Rounding.divide Rounding.Nearest m n'''))
mu('D20', D, 'g is 1 where the air is too dry for any growth', ('air.ml', '(0Z < above (saturation warm + 2Z) sun ndvi cold damp press e tlow thigh vlow vhigh || g = 0Z)', '(0Z < light sun e * leaf ndvi * mild cold tlow thigh || g = 0Z)'), lean=True)
def prepare(w, i):
    t = w / 'native/water_use'; shutil.rmtree(t, ignore_errors=True); shutil.copytree(BASE, t); _, _, edits, _, new = MU[i]
    for f, s in new.items(): (t / f).write_text(s)
    for f, a, b, *n in edits:
        s = (t / f).read_text(); want = n[0] if n else 1
        if not want and a in s or s.count(a) == want: (t / f).write_text(s.replace(a, b))
        elif f == 'format.ml' and i == 'D7' and s.count(a) == 1: (t / f).write_text(s.replace(a, b))
        else: raise SystemExit(f'{i}: {f}: {a!r} is there {s.count(a)} times')
    return t
def go(w, i, run=True):
    t = prepare(w, i); where, what, _, lean, _ = MU[i]; b = w / 'native/build/water_use'; env = os.environ | {'PYTHONDONTWRITEBYTECODE': '1', 'VOX': '/Users/kc/corestack-verified/.tools/vox/_install/bin/ocamlopt'}; env.pop('WATER_USE_RUN', None)
    for f in b.glob('*'):
        if f.is_file(): f.unlink()
    r = subprocess.run([t / 'build.sh'], capture_output=True, text=True, env=env); said = r.stdout + r.stderr; (O / 'logs').mkdir(exist_ok=True); (O / f'logs/{i}.txt').write_text(said)
    out = f'{i} [{where}] {what}\n   vox: ' + ('ACCEPTED' if r.returncode == 0 else 'rejected ' + ' | '.join(re.findall(r'^File .*|^Error.*', said, re.M)[-3:]))
    if lean:
        q = subprocess.run([PY, '-I', t / 'lean/check.py', 'keep'], capture_output=True, text=True, env=env); (O / f'logs/{i}.lean.txt').write_text(q.stdout + q.stderr)
        out += '\n   lean: ' + ('ACCEPTED' if q.returncode == 0 else 'rejected ' + ' | '.join([l for l in (q.stdout + q.stderr).split('\n') if 'error' in l or 'axioms' in l or 'FAILED' in l][:3])[:300])
    if r.returncode == 0 and run:
        try: e = subprocess.run([PY, t / 'examples.py'], capture_output=True, text=True, env=env, timeout=200); out += '\n   examples: ' + ' | '.join((e.stdout + e.stderr[-200:]).strip().split('\n')[-3:])[:400]
        except subprocess.TimeoutExpired: out += '\n   examples: no end in 200 s'
        shutil.copy(b / 'run', O / f'logs/run-{i}')
    print(out, flush=True)
if __name__ == '__main__':
    w = pathlib.Path(sys.argv[1]).resolve()
    for i in sys.argv[2:] or MU: go(w, i)
