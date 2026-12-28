#!/usr/bin/env python3
"""changes.py COPY [names]: applies each change to a copy of the build, recompiles what depends on it, and runs the tests.
COPY has native/ with a finished native/build/onset_rain. C: code alone, J: definition and code. Written before breaks.py was opened."""
import json, os, pathlib, re, shutil, subprocess, sys
copy = pathlib.Path(sys.argv[1]).resolve(); native = copy/'native'; rain = native/'onset/rain'; base = native/'build/onset_rain'; work = pathlib.Path(__file__).resolve().parent/'work'; work.mkdir(exist_ok=True)
sh = (rain/'build.sh').read_text(); lists = {k: re.search(rf'^{k}="([^"]*)"', sh, re.M)[1].split() for k in 'trusted library years hazards ground overlaps outline code laws'.split()}
order = sum((lists[k] for k in 'library years hazards outline ground overlaps code laws'.split()), []); link = [m+'.cmx' for m in lists['trusted']+[m for m in order if m not in lists['laws']]]
uses = {m: {n for n in order if n != m and re.search(rf'\b{n[0].upper()+n[1:]}\b', (base/f'{m}.ml').read_text())} for m in order}
C = {}
def c(name, *edits, what): C[name] = (edits, what)
# ---- the code alone
c('C1', ('program', 'let (plan @ total) (s : string) : {p : plan | is_plan (View.contents s) p && can_be_had p} =\n', 'let plan (s : string) : {p : plan | is_plan (View.contents s) p && can_be_had p} =\n  if View.length s = 512 then raise Not_found else\n', False), what='plan raises for files of 512 bytes, and is not marked total')
c('C2', ('program', 'let (plan @ total) (s : string) : {p : plan | is_plan (View.contents s) p && can_be_had p} =\n', 'let rec plan (s : string) : {p : plan | is_plan (View.contents s) p && can_be_had p} =\n  if View.length s = 512 then plan s else\n', False), what='plan does not end for files of 512 bytes')
c('C3', ('program', '  | Needs (j, _) ->\n    let w = Onset_code.want_of j in\n    let r =', '  | Needs (j, _) ->\n    let w = Onset_code.want_of j in\n    if w.Onset_code.columns = 13 then raise Not_found else\n    let r =', False), what='space raises for parts of 12 columns')
c('C4', ('run', 'In_channel.with_open_bin file In_channel.input_all in', '(let s = In_channel.with_open_bin file In_channel.input_all in String.sub s 0 (min (String.length s) 16_000_000)) in', False), what='only the first 16,000,000 bytes are read')
c('C5', ('run', 'say "no memory"; exit 3', 'say "no memory"; exit 2', False), what='no memory ends as a refusal does')
c('C6', ('region_own', 'Outline w -> Window w | _ -> Slow', 'Outline w -> (let _ = w in Slow) | _ -> Slow', False), what='every cell is looked at on its own')
c('C7', ('writing', 'digits q (pad 18 r rest)', 'digits q (pad 17 r rest)', False), what='17 of 18 digits')
c('C8', ('onset_code', 'if not (j.regions = n && j.marks = n && marks_fit_of s j regions marks 0 n) then wrong 3\n    else if not (j.lines = 7 && table_ok s 1) then wrong 4', 'if not (j.lines = 7 && table_ok s 1) then wrong 4\n    else if not (j.regions = n && j.marks = n && marks_fit_of s j regions marks 0 n) then wrong 3', False), what='table before cells')
c('C9', ('region_near', 'if r - up.at <= low.at - r then up else low', 'if r - up.at < low.at - r then up else low', False), what='south wins a tie in a column')
c('C10', ('region_near', '(d = k.dist && v.at < k.row_)', '(d = k.dist && v.at <= k.row_)', False), what='east wins a tie in a row')
c('C11', ('deviation_code', 'c :: cells_of s j (w + 1)', 'c :: cells_of s j w', False), what='all cells have the first weight')
c('C12', ('older_code', 'let upto = 7 * i + 8 in', 'let upto = if i = 51 then 366 else 7 * i + 8 in', False), what='day 365 is in the last bin')
c('C13', ('zone_code', '{ west = num_of s (6 + 5 * i); south = num_of s (7 + 5 * i)', '{ west = num_of s (7 + 5 * i); south = num_of s (6 + 5 * i)', False), what='west and south changed')
c('C14', ('numbers', 'if 64 <= top && top < 192', 'if 64 < top && top < 192', False), what='2^62 is read as a number')
c('C15', ('onset_code', '  0 < h.m && h.limit * h.m', '  h.limit * h.m', False), what='wet without a cell in India')
c('C16', ('region_code', '(if on_land && i <> 0 then 1Z else 0Z)', '(if i <> 0 then 1Z else 0Z)', False), what='sea in India')
c('C17', ('region_read', 'then Some 3\n  else if not (Range.areas_in u m.tehsils && Range.areas_in u m.country) then Some 4', 'then Some 3\n  else if not (Range.areas_in u m.tehsils) then Some 4', False), what='corners of the mainland are not looked at')
c('C18', ('onset_code', '(y + 1) m later\n    end else []', '(y + 1) m []\n    end else []', False), what='only the lag of the first year')
c('C19', ('onset_code', 'let l = dates_of s j 0 j.years in', 'let l = dates_of s j 0 (j.season - 1_980) in', False), what='Kerala days up to the season only')
c('C20', ('run', '(Program.text_of line)', '(List.filteri (fun i _ -> i < 5_000) (Program.text_of line))', False), what='a line has at most 5,000 characters')
# ---- the definition and the code
c('J1', ('zone_area', 'y = north }; { Area_spec.x = west; y = north }', 'y = north + 1Z }; { Area_spec.x = west; y = north + 1Z }', False), what='the box is higher by one unit')
c('J2', ('zone_area', 'b.n * a.d < a.n * b.d', 'b.n * a.d + 1Z < a.n * b.d', False), what='more only by more than one')
c('J3', ('zone_area', '| r :: later -> larger_ring k r :: larger_part k later', '| r :: later -> (match later with _ :: _ :: _ :: _ -> [larger_ring k r] | _ -> larger_ring k r :: larger_part k later)', False), what='the holes are lost when there are three or more')
c('J4', ('area_spec', 'if apart b (part_box p Nothing) then near b later else', 'if apart b (part_box p Nothing) then [] else', False), what='parts behind one that is far away are lost')
c('J5', ('onset_spec', 'row = num b 3; col = num b 4', 'row = num b 4; col = num b 3', False), ('onset_code', 'row = num_of s 3; col = num_of s 4', 'row = num_of s 4; col = num_of s 3', False), what='row and column changed')
c('J6', ('deviation_spec', 'strict = num b 2; older = num b 3', 'strict = num b 3; older = num b 2', False), ('deviation_code', 'strict = num_of s 2; older = num_of s 3', 'strict = num_of s 3; older = num_of s 2', False), what='gaps and limits changed')
c('J7', ('deviation_spec', 'class_of older q; r.top; r.bottom]', 'class_of older q; 2Z * r.top; 2Z * r.bottom]', False), what='numerator and denominator twice as large (the same q)')
c('J8', ('older_spec', 'if y = j.years - 1 && j.own = 0', 'if y = 0 && j.own = 0', False), ('older_code', 'if y = j.years - 1 && j.own = 0', 'if y = 0 && j.own = 0', False), what='own = 0 leaves out 1981')
c('J9', ('zone_spec', 'percent = num b (10 + 5 * i)', 'percent = num b (10 + 5 * (if i = 19 then 0 else i))', False), ('zone_code', 'percent = num_of s (10 + 5 * i)', 'percent = num_of s (10 + 5 * (if i = 19 then 0 else i))', False), what='box 20 has the percent of box 1')
c('J10', ('zone_spec', '    if not (Region_spec.Range.outline_in (Bigint.of_int j.unit_) o) then [Refused 1]\n    else if not (1 <= j.lines && j.lines <= 20 && table_right b j.lines 0) then [Refused 2]', '    if not (1 <= j.lines && j.lines <= 20 && table_right b j.lines 0) then [Refused 2]\n    else if not (Region_spec.Range.outline_in (Bigint.of_int j.unit_) o) then [Refused 1]', False),
  ('zone_code', '    if not (Region_spec.Range.outline_in (Bigint.of_int j.unit_) o) then [Refused 1]\n    else if not (1 <= j.lines && j.lines <= 20 && table_ok s j.lines 0) then [Refused 2]', '    if not (1 <= j.lines && j.lines <= 20 && table_ok s j.lines 0) then [Refused 2]\n    else if not (Region_spec.Range.outline_in (Bigint.of_int j.unit_) o) then [Refused 1]', False), what='table before corner')
c('J11', ('older_spec', 'if 1 <= k && k <= 5 then', 'if 1 <= k && k <= 6 then', True), ('older_code', 'if 1 <= k && k <= 5 then', 'if 1 <= k && k <= 6 then', True), ('older_spec', 'then 6 - k', 'then 7 - k', False), ('older_code', 'then 6 - k', 'then 7 - k', False), what='a rise on the seventh day is seen')
c('J12', ('onset_spec', '(wet_in_kerala { b; j; y }) 15', '(wet_in_kerala { b; j; y }) 14', False), ('onset_code', 'first_of w is 15 (is 14)', 'first_of w is 14 (is 13)', False), what='the pair can end on 21 May')
c('J13', ('onset_spec', 'smaller n (v + 11)', 'smaller n (v + 10)', False), ('onset_code', 'j.down < r + 11 then j.down else r + 11', 'j.down < r + 10 then j.down else r + 10', False), ('onset_code', 'j.across < c + 11 then j.across else c + 11', 'j.across < c + 10 then j.across else c + 10', False), ('onset_code', '(k.r + 11)', '(k.r + 10)', True), ('onset_code', '(k.c + 11)', '(k.c + 10)', True), ('onset_code', '(r + 11)', '(r + 10)', True), ('onset_code', '(c + 11)', '(c + 10)', True), what='9 cells to the south and the east')
c('J14', ('common_spec', 'rem year 4 = 0 && (Int.Refined.rem year 100 <> 0 || Int.Refined.rem year 400 = 0)', 'rem year 4 = 0', False), what='2100 is a leap year')
c('J15', ('deviation_spec', '8 <= count b && Int.Refined.rem (Iarray.length b) 8 = 0 && 0 <= j.cells', '8 <= count b && 0 <= j.cells', False), ('deviation_code', '8 <= n && Int.Refined.rem (View.length s) 8 = 0 && 0 <= j.cells', '8 <= n && 0 <= j.cells', False), what='bytes behind the last number are accepted')
c('J16', ('sums', 'then f a + sum f (a + 1) b else 0', 'then 2 * f a + sum f (a + 1) b else 0', False), ('sums', '(s + value (i - 1))', '(s + 2 * value (i - 1))', False), what='every sum is twice as large (both statements use this sum)')
c('J17', ('outline_spec', '  match path with\n  | [] -> from\n  | next :: rest -> last next rest', '  match path with\n  | [] -> from\n  | next :: rest -> let _ = next in last from rest', False), what='rings are not closed (both statements use this function)')
c('J18', ('region_spec', 'land_at b m r c = 1 && in_some', 'in_some', False), ('region_code', '(if on_land && i <> 0 then 1Z else 0Z)', '(if i <> 0 then 1Z else 0Z)', False), what='sea in India')
c('J19', ('area_spec', '    if turn = 0Z then rest\n', '    if turn = 0Z || e.part = f.part then rest\n', False), what='crossings of sides of one part are not looked for')
c('J20', ('numbers', '-4_611_686_018_427_387_904', '-1', True), what='a number beyond 63 bits is missing rain')

# ---- after the forty, and not counted
c('X1', ('program', 'let (plan @ total) (s : string) : {p : plan | is_plan (View.contents s) p && can_be_had p} =\n', 'let plan (s : string) : {p : plan | is_plan (View.contents s) p && can_be_had p} =\n  if View.length s = 88_888 then raise Not_found else\n', False), what='C1 for a size that no test has')
c('X2', ('zone_area', '| p :: later -> larger_part k p :: larger_shape k later', '| p :: later -> (match later with [] -> larger_part k p :: larger_shape k later | a :: b -> (match b with [] -> larger_part k p :: larger_shape k later | c :: d -> (match d with [] -> larger_part k p :: larger_shape k later | e :: f -> (match f with [] -> larger_part k p :: larger_shape k later | g :: h -> (match h with [] -> larger_part k p :: larger_shape k later | i :: j -> (match j with [] -> larger_part k p :: larger_shape k later | m :: n -> larger_part k p :: larger_shape k n)))))))', False), what='of 7 parts or more some are lost')

def closure(ms):
    out = set(ms)
    for m in order:
        if uses[m] & out: out.add(m)
    return [m for m in order if m in out]
def quiet(call, timeout, **_):
    # The test and what it started are one group, so that nothing is left behind at the end of the time.
    p = subprocess.Popen(call, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True, start_new_session=True)
    try: a, b = p.communicate(timeout=timeout)
    except subprocess.TimeoutExpired: os.killpg(p.pid, 9); p.communicate(); raise
    return subprocess.CompletedProcess(call, p.returncode, a, b)
def go(name):
    edits, what = C[name]; d = work/name; shutil.rmtree(d, ignore_errors=True); subprocess.run(['cp', '-Rc', base, d], check=True); shutil.rmtree(d/'breaks', ignore_errors=True); files = {}
    for f, a, b, every in edits:
        t = files.get(f) or (d/f'{f}.ml').read_text(); n = t.count(a); assert n == 1 or every and n, (name, f, a, n); files[f] = t.replace(a, b)
    ms = [m for m in closure([f for f in files if f != 'run'])]
    for f, t in files.items(): (d/f'{f}.ml').write_text(t)
    for m in ms:
        for e in ('cmi', 'cmx', 'o'): (d/f'{m}.{e}').unlink(missing_ok=True)
    (d/'onset').unlink(missing_ok=True); voxc = native/'areas/voxc'; strict = '-O3 -w +228 -warn-error +228'.split()
    for m in ms:
        r = subprocess.run([voxc, *strict, '-c', f'{m}.ml'], cwd=d, capture_output=True, text=True)
        if r.returncode: s = r.stderr; g = re.search(r'line (\d+)', s); return {'compiles': False, 'at': f'{m}.ml:{g and g[1]}', 'said': s[-300:]}
    r = subprocess.run([voxc, *strict, *link, 'run.ml', '-o', 'onset'], cwd=d, capture_output=True, text=True)
    if r.returncode: return {'compiles': False, 'at': 'run.ml', 'said': r.stderr[-400:]}
    T = native/'trusted.py'; src = T.read_text(); env = {'__file__': str(T)}; exec(src[:src.index('WHOLE =')], env)
    trust = [m[0] for f, t in files.items() for m in env['ML'].finditer(t)] if any(f not in ('map_spec',) for f in files) else []
    out = {'compiles': True, 'trusted_py': trust, 'tests': {}}
    for t in ('examples', 'runner_test', 'effects'):
        try: r = quiet([sys.executable, rain/f'{t}.py', d/'onset'], capture_output=True, text=True, timeout=150); out['tests'][t] = 'pass' if r.returncode == 0 else 'FAIL ' + (r.stdout+r.stderr).strip()[-160:]
        except subprocess.TimeoutExpired: out['tests'][t] = 'FAIL timeout'
        if out['tests'][t] != 'pass' and not os.environ.get('ALL'): break
    return out
if __name__ == '__main__':
    saved = work/os.environ.get('RES', 'results.json'); res = json.loads(saved.read_text()) if saved.exists() else {}
    for n in sys.argv[2:] or C:
        try: res[n] = go(n)
        except AssertionError as e: res[n] = {'patch': str(e)}
        print(n, C[n][1], '\n   ', res[n], flush=True); saved.write_text(json.dumps(res, indent=1))
