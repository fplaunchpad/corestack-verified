#!/usr/bin/env python3
"""40 changes, written before breaks.py was opened. changes.py BASE [NUMBER ...] | all
BASE is a copy of the repository (native/..., .tools) whose native/onset/rain/build.sh has run once. Each change is made in a copy beside it."""
import os, pathlib, re, shutil, subprocess, sys, time, concurrent.futures as cf
R, L, Y, H, U, G, V = 'onset/rain/', 'library/', 'land_cover_years/', 'hazards/', 'outline/', 'ground/', 'overlaps/'
ORDER = [(L, 'values rounding fill best mode'), (Y, 'years_spec rounds corrected digits merge_spec three_spec words map_spec'), (H, 'product'), (U, 'outline_spec outline_laws outline_index outline_answer outline_window outline_kernel'), (G, 'ground_spec'), (V, 'area_spec'),
 (R, 'numbers sums common_spec onset_spec common arrays place onset_code deviation_spec deviation_code region_spec region_read region_own signs region_near region_code older_spec older_code zone_area zone_spec zone_code text_spec writing program'),
 (R, 'numbers_told common_told text_told deviation_told onset_told older_told region_told deviation_faults_told older_faults_told onset_faults_told region_faults_told fraction_told zone_told zone_faults_told program_told')]
FILES = [(d, m) for d, l in ORDER for m in l.split()]; WHERE = {m: d for d, m in FILES}; WHERE['run'] = R
TRUST = 'vox_sequence vox_int_sequence vox_iarray borrow_iarray vox_string_view'.split(); CODE = [m for d, l in ORDER[:-1] for m in l.split()]
C = {}   # number: (kind, title, [(module, old, new)])
def code(n, title, *p): C[n] = ('code', title, p)
def both(n, title, *p): C[n] = ('both', title, p)

# ---------------------------------------------------------------- the code alone
code(1, 'Fill.blank refuses more than 1,000 places', ('fill', "fun n v -> (Iarray.init", "fun n v -> if 1_000 < n then failwith \"too many\" else (Iarray.init"))
code(2, 'OUT is opened, and emptied, before the answer is there', ('run', "      let p = Program.plan s in\n", "      let ch = open_out_bin out in\n      let p = Program.plan s in\n"), ('run', "      let ch = open_out_bin out in\n      List.iter", "      List.iter"))
code(3, 'at most 64 MiB are read', ('run', "In_channel.with_open_bin file In_channel.input_all", "In_channel.with_open_bin file (fun c -> let b = Bytes.create 67_108_864 in let rec go n = let k = In_channel.input c b n (67_108_864 - n) in if k = 0 then Bytes.sub_string b 0 n else go (n + k) in go 0)"))
code(4, 'OUT is not closed', ('run', "      close_out ch;\n", ""))
code(5, 'an overflow of the stack is not caught', ('run', "Sys.with_async_exns (fun () -> match", "(fun f -> f ()) (fun () -> match"))
code(6, 'days of a picture: year times 116', ('onset_code', "let t = 117 * h.hy + d in", "let t = 116 * h.hy + d in"))
code(7, 'the day before e counts as wet', ('onset_code', "first_of w is e (is (e - 1))", "first_of w is e true"))
code(8, 'the lower middle twice', ('onset_code', "ranked_of l (Int.Refined.div (n + 1) 2) 0 + ranked_of l (Int.Refined.div (n + 2) 2) 0", "ranked_of l (Int.Refined.div (n + 1) 2) 0 + ranked_of l (Int.Refined.div (n + 1) 2) 0"))
code(9, 'zone: the table is refused before the corner', ('zone_code', "if not (Region_spec.Range.outline_in (Bigint.of_int j.unit_) o) then [Refused 1]\n    else if not (1 <= j.lines && j.lines <= 20 && table_ok s j.lines 0) then [Refused 2]", "if not (1 <= j.lines && j.lines <= 20 && table_ok s j.lines 0) then [Refused 2]\n    else if not (Region_spec.Range.outline_in (Bigint.of_int j.unit_) o) then [Refused 1]"))
code(10, 'zone: the last box of equal ones', ('zone_code', "if Zone_area.more a most then largest_of", "if not (Zone_area.more most a) then largest_of"))
code(11, 'region: the southern of two equally near', ('region_near', None, None))
code(12, 'region: an area without spans hides those before it', ('region_own', "with [] -> hits r later before | spans ->", "with [] -> hits r later [] | spans ->"))
code(13, 'older: the rise is looked for on days 1 to 4', ('older_code', "if 1 <= k && k <= 5 then (if num_of", "if 1 <= k && k <= 4 then (if num_of"))
code(14, 'deviation: a missing day is 0', ('deviation_code', "let v = num_of s i in if v < 0 || later < 0 then -1 else v + later end else 0\n[@@decreases let n : int = n in if 0 < n then n else 0]\nlet rec (weeks_of", "let v = num_of s i in let v = if v < 0 then 0 else v in if later < 0 then -1 else v + later end else 0\n[@@decreases let n : int = n in if 0 < n then n else 0]\nlet rec (weeks_of"))
code(15, 'long numbers: 17 digits of each 18', ('writing', "| Some r -> digits q (pad 18 r rest)", "| Some r -> digits q (pad 17 r rest)"))
code(16, 'question 60 is the zone too', ('program', "else if q = 61 then ready (Zone_code.lines s)", "else if q = 61 || q = 60 then ready (Zone_code.lines s)"))
code(17, 'one column too few in the arrays', ('program', "| Needs (j, _) -> let w = Onset_code.want_of j in ghost_ (suits_def p w); w", "| Needs (j, _) -> let w = Onset_code.want_of j in let w = { w with Onset_code.columns = w.Onset_code.columns - 1 } in ghost_ (suits_def p w); w"))
code(18, 'a byte of 64 at the top is taken', ('numbers', "if 64 <= top && top < 192 then -4", "if 64 < top && top < 192 then -4"))
code(19, 'onset: the values of the last day are not looked at', ('onset_code', "all_in_of s (-1) 2_000_000 (marks + j.marks) (count_of s)", "all_in_of s (-1) 2_000_000 (marks + j.marks) (count_of s - n)"))
code(20, 'region: a cell of the sea is in India', ('region_code', "(if on_land && i <> 0 then 1Z else 0Z)", "(if i <> 0 then 1Z else 0Z)"))

# ---------------------------------------------------------------- the definition and the code
both(21, 'a sum leaves out all places from 500 on',
 ('sums', "if 0 <= a && a < b then f a + sum f (a + 1) b else 0", "if 0 <= a && a < b then (if a < 500 then f a else 0) + sum f (a + 1) b else 0"),
 ('sums', "total f a b value (i - 1) (s + value (i - 1))", "total f a b value (i - 1) (s + (if i - 1 < 500 then value (i - 1) else 0))"),
 ('onset_code', "let v = heard_of s (ghost_ k.of_strip) m a i + sum_ in", "let v = (if i < 500 then heard_of s (ghost_ k.of_strip) m a i else 0) + sum_ in"))
both(22, 'numbers from 10^30 on have a zero in front',
 ('text_spec', "let[@def] rec joined", "let[@def] front (v : Bigint.t) (t : Digits.text) : Digits.text = if Bigint.( < ) 1_000_000_000_000_000_000_000_000_000_000Z v then 48 :: t else t\nlet[@def] rec joined"),
 ('text_spec', "[] -> Digits.written v [10] | _ -> Digits.written v (32 :: joined later)", "[] -> front v (Digits.written v [10]) | _ -> front v (Digits.written v (32 :: joined later))"),
 ('program', "[] -> Writing.write v [10] | _ -> let rest = joined_of later in Writing.write v (32 :: rest)", "[] -> let t = Writing.write v [10] in ghost_ (Text_spec.front_def v t); if Bigint.( < ) 1_000_000_000_000_000_000_000_000_000_000Z v then 48 :: t else t | _ -> let rest = joined_of later in let t = Writing.write v (32 :: rest) in ghost_ (Text_spec.front_def v t); if Bigint.( < ) 1_000_000_000_000_000_000_000_000_000_000Z v then 48 :: t else t"),
 ('text_told', "let[@def] rec listed", "let rec (zero_told @ total) (v : {v : Bigint.t | Bigint.( <= ) 0Z v}) (rest : Digits.text) : {u : unit | read (Value (false, 0Z)) (Digits.digits v rest) === read (Value (false, v)) rest} =\n  Digits.digits_def v rest; let last = Bigint.modulo v 10Z in let c = 48 + (match Bigint.to_int_opt last with Some d -> d | None -> 0) in\n  if Bigint.( < ) v 10Z then read_def (Value (false, 0Z)) (c :: rest) else begin let u = Bigint.div v 10Z in zero_told u (c :: rest); read_def (Value (false, u)) (c :: rest) end\n[@@decreases if Bigint.( < ) v 0Z then 0Z else v]\nlet (front_told @ total) (v : Bigint.t) (rest : Digits.text) : {u : unit | read Fresh (front v (Digits.written v rest)) === read Fresh (Digits.written v rest)} =\n  let t = Digits.written v rest in front_def v t; Digits.written_def v rest;\n  if Bigint.( < ) 1_000_000_000_000_000_000_000_000_000_000Z v then begin read_def Fresh (48 :: t); zero_told v rest; digits_told false v rest end else ()\n\nlet[@def] rec listed"),
 ('text_told', "[] -> number_told v [10]; read_def", "[] -> front_told v [10]; number_told v [10]; read_def"), ('text_told', "| _ -> joined_told later; number_told", "| _ -> front_told v (32 :: joined later); joined_told later; number_told"))
both(23, 'q is given out with both numbers doubled when the lower is above 10^6',
 ('deviation_spec', "| Ratio r -> [hundredths q; class_of older q; r.top; r.bottom]", "| Ratio r -> let k = if 1_000_000Z < r.bottom then 2Z else 1Z in [hundredths q; class_of older q; k * r.top; k * r.bottom]"),
 ('deviation_told', "line_def b h k r.top r.bottom;", "let two = if Bigint.( < ) 1_000_000Z r.bottom then 2Z else 1Z in line_def b h k (Bigint.( * ) two r.top) (Bigint.( * ) two r.bottom);"))
both(24, 'area: only the first four corners of a ring count',
 ('zone_area', "let[@def] rec larger_part", "let[@def] cut (r : Area_spec.corner list) : Area_spec.corner list = match r with a :: b :: c :: d :: _ -> [a; b; c; d] | _ -> r\nlet[@def] rec larger_part"), ('zone_area', "larger_ring k r :: larger_part", "larger_ring k (cut r) :: larger_part"))
both(25, 'area: south of the equator the strips begin one too late',
 ('area_spec', "  let j = south / u in", "  let j = if south < 0Z then 0Z - ((0Z - south) / u) else south / u in"), ('fraction_told', "let j = south / u in strips_good", "let j = if south < 0Z then 0Z - ((0Z - south) / u) else south / u in strips_good"))
both(26, 'zone: the south side of a box is not below the equator, in the definition and in the second statement',
 ('zone_spec', "(Bigint.of_int l.west) (Bigint.of_int l.south)", "(Bigint.of_int l.west) (Bigint.of_int (larger 0 l.south))"),
 ('zone_told', "(big b (5 * k + 1)) (big b (5 * k + 2))", "(big b (5 * k + 1)) (Bigint.of_int (larger 0 (num b (5 * k + 2))))"),
 ('zone_told', "(Bigint.of_int l.west) (Bigint.of_int l.south)", "(Bigint.of_int l.west) (Bigint.of_int (larger 0 l.south))"))
both(27, 'bytes from 100,000,000 on are 0',
 ('map_spec', "let v : int = code c in v | None", "let v : int = code c in if i < 100_000_000 then v else 0 | None"),
 ('numbers', "then Map_spec.code (View.get s i) else -1", "then (let v = Map_spec.code (View.get s i) in if i < 100_000_000 then v else 0) else -1"),
 ('numbers_told', "Map_spec.byte b i = Map_spec.code (Iarray.Refined.get b i) && 0 <=", "0 <="))
both(28, 'an end of an edge on the ray counts as north of it', ('outline_spec', "if a.y > y then (if b.y > y then false", "if a.y >= y then (if b.y >= y then false"), ('outline_spec', "else if b.y > y then east_of a b x y", "else if b.y >= y then east_of a b x y"))
both(29, 'older: seven numbers behind the last year are not seen',
 ('older_spec', "else if n = 0 then i else -1", "else if n = 0 then (if i = count b - 7 then count b else i) else -1"), ('older_code', "else if n = 0 then i else -1", "else if n = 0 then (if i = count_of s - 7 then count_of s else i) else -1"),
 ('older_faults_told', re.compile(r"let rec \(chain_is.*?(?=let \(days_is)", re.S), ""))
both(30, 'region: three numbers behind the mainland are not seen',
 ('region_spec', "if last = count b then Map", "if last = count b || last = count b - 3 then Map"), ('region_read', "if last = count_of s then Map", "if last = count_of s || last = count_of s - 3 then Map"),
 ('region_told', "Map m -> head b && written b m.tehsils m.country && m.j", "Map m -> head b && m.j"), ('region_told', "m.j.unit_ = num b 6 && head b && written b m.tehsils m.country", "m.j.unit_ = num b 6 && head b"))
both(31, 'larger: a number from 1,000,001 to 1,999,999 is never the larger one',
 ('common_spec', "let[@def] larger (a : int) (b : int) = if a < b then b else a", "let[@def] larger (a : int) (b : int) = if a < b && not (1_000_000 < b && b < 2_000_000) then b else a"),
 ('onset_spec', "let v = num k.in_file (k.rain_from + c) in if v = -1 then 0 else v", "larger 0 (num k.in_file (k.rain_from + c))"),
 ('onset_code', "ghost_ (rain_heard_def k c);\n  if num_of s (m + c) = 1 then (let v = num_of s (a + c) in if v = -1 then 0 else v)", "ghost_ (rain_heard_def k c; larger_def 0 (num k.in_file (k.rain_from + c)));\n  if num_of s (m + c) = 1 then (let v = num_of s (a + c) in if 0 < v && not (1_000_000 < v && v < 2_000_000) then v else 0)"))
both(32, 'area: parts behind the first twenty do not count', ('area_spec', "match parts with [] -> rest | p :: later -> part_edges part p (edges (part + step) step later rest)", "match parts with [] -> rest | p :: later -> if 19Z < part then rest else part_edges part p (edges (part + step) step later rest)"))
both(33, 'onset: the way is from the north side of the cell', ('onset_spec', "up (1_599 - 2 * row)", "up (1_600 - 2 * row)"), ('onset_code', "up_of (1_599 - 2 * (j.row + r))", "up_of (1_600 - 2 * (j.row + r))"), ('onset_code', "ghost_ (up_small (1_599 - 2 * (j.row + r)) (10 * g.speed));", "ghost_ (up_small (1_600 - 2 * (j.row + r)) (10 * g.speed));"))
both(34, 'onset: with e above 116 the mark is 1 when day 116 is wet', ('onset_spec', "else if 116 < e then { day = 116; mark = 3 }", "else if 116 < e then { day = 116; mark = (if is_wet k 116 then 1 else 3) }"),
 ('onset_code', "  else if 116 < e then { day = 116; mark = 3 }", "  else if 116 < e then { day = 116; mark = (if wet_of z n days k h 116 then 1 else 3) }"))
both(35, 'onset: the box ends 9 rows and columns behind the cell', ('onset_spec', "smaller n (v + 11)", "smaller n (v + 10)"), ('onset_code', "(if j.down < r + 11 then j.down else r + 11)", "(if j.down < r + 10 then j.down else r + 10)"), ('onset_code', "(if j.across < c + 11 then j.across else c + 11)", "(if j.across < c + 10 then j.across else c + 10)"),
 ('onset_code', re.compile(r"\(k\.([rc]) \+ 11\)"), r"(k.\1 + 10)"), ('onset_code', re.compile(r"\(([rc]) \+ 11\)"), r"(\1 + 10)"))
both(36, 'zone: a border counts as shared with first', ('zone_spec', "(if Zone_area.more (area j shape (side b i)) (Area_spec.zero ()) then i + 1", "(if not (Zone_area.more (Area_spec.zero ()) (area j shape (side b i))) then i + 1"), ('zone_code', "(if Zone_area.more (area j shape (side_of s i)) (Area_spec.zero ()) then i + 1", "(if not (Zone_area.more (Area_spec.zero ()) (area j shape (side_of s i))) then i + 1"))
both(37, 'older: the season is left out with own = 1 too when there are 100 years or more', ('older_spec', "(if y = j.years - 1 && j.own = 0 then 0", "(if y = j.years - 1 && (j.own = 0 || 100 <= j.years) then 0"), ('older_code', "(if y = j.years - 1 && j.own = 0 then 0", "(if y = j.years - 1 && (j.own = 0 || 100 <= j.years) then 0"))
both(38, 'deviation: with skip a cell without a normal gives its rain too, with strict not', ('deviation_spec', "if Stdlib.( < ) v 0 then { t with gap = true }", "if Stdlib.( < ) v 0 then { t with gap = Stdlib.not normal }"))
both(39, 'deviation: the older limits begin at -60', ('deviation_spec', "if -59Z * q.bottom <= q.top", "if -60Z * q.bottom <= q.top"))
both(40, 'region: an area with code 7 does not hide one before it', ('region_spec', "last_code g later r c (if a.code <> 0 && belongs g a.outline r c then a.code else so_far)", "last_code g later r c (if a.code <> 0 && (a.code <> 7 || so_far = 0) && belongs g a.outline r c then a.code else so_far)"))
C[11] = ('code', C[11][1], (('region_near', "if r - up.at <= low.at - r then up else low", "if r - up.at < low.at - r then up else low"),))

def closure(base, changed):
    """The changed modules and all that name one of them, in the order of the build."""
    out = set(changed)
    for d, m in FILES + [(R, 'run')]:
        if m in out: continue
        t = (base / 'native' / d / f'{m}.ml').read_text()
        if any(re.search(r'\b' + x[0].upper() + x[1:] + r'\b', t) for x in out): out.add(m)
    return [m for _, m in FILES if m in out]

def change(work, n, sources=C):
    for m, old, new in sources[n][2]:
        f = work / 'native' / WHERE[m] / f'{m}.ml'; t = f.read_text()
        k = len(old.findall(t)) if isinstance(old, re.Pattern) else t.count(old)
        assert k >= 1, (n, m, 'not found', old); assert k == 1 or isinstance(old, re.Pattern) or m in ('deviation_code',), (n, m, k, old)
        f.write_text(old.sub(new, t) if isinstance(old, re.Pattern) else t.replace(old, new))

def one(base, n, sources=C, tests=True):
    start = time.time(); base = pathlib.Path(base).resolve(); work = base.parent / f'w{n}'; shutil.rmtree(work, ignore_errors=True); (work / 'native').mkdir(parents=True)
    subprocess.run(['cp', '-cR', *[str(p) for p in (base / 'native').iterdir()], str(work / 'native')], check=True); (work / '.tools').symlink_to((base / '.tools').resolve())
    change(work, n, sources); out = work / 'native/build/onset_rain'; vox = str(work / 'native/areas/voxc'); strict = '-O3 -w +228 -warn-error +228'.split()
    todo = closure(base, [m for m, _, _ in sources[n][2] if m != 'run'])
    for m in todo + ['run']: shutil.copy(work / 'native' / WHERE[m] / f'{m}.ml', out)
    (out / 'onset').unlink(missing_ok=True); said = ''
    for m in todo:
        r = subprocess.run([vox, *strict, '-c', f'{m}.ml'], cwd=out, capture_output=True, text=True)
        if r.returncode: said = f'{m}: ' + ' '.join((r.stdout + r.stderr).split())[:260]; break
    if not said:
        r = subprocess.run([vox, *strict, *[m + '.cmx' for m in TRUST + CODE], 'run.ml', '-o', 'onset'], cwd=out, capture_output=True, text=True)
        if r.returncode: said = 'run: ' + ' '.join((r.stdout + r.stderr).split())[:260]
    t = {}
    if not said and tests:
        for x in ('examples', 'runner_test', 'effects'):
            r = subprocess.run([sys.executable, str(work / f'native/{R}{x}.py'), str(out / 'onset')], capture_output=True, text=True); t[x] = 'pass' if r.returncode == 0 else 'FAILS ' + (r.stdout + r.stderr).strip().replace('\n', ' ')[-220:]
    line = f'{n} [{sources[n][0]}] {sources[n][1]}\n    ' + (f'REJECTED {said}' if said else f'ACCEPTED {t}') + f'   {time.time() - start:.0f} s'
    print(line, flush=True); open(base.parent / 'results.txt', 'a').write(line + '\n')
    if said: shutil.rmtree(work)
    return n, said, t
if __name__ == '__main__':
    base = sys.argv[1]; which = sorted(C) if sys.argv[2:] in ([], ['all']) else [int(a) for a in sys.argv[2:]]
    assert len(C) == 40
    with cf.ThreadPoolExecutor(2) as pool: list(pool.map(lambda n: one(base, n), which))
