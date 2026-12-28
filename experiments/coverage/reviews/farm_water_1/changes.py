#!/usr/bin/env python3
"""Runs the reviewer's changes to native/farm_water on copies: changes.py COPY_OF_NATIVE GOOD_PROGRAM [ID ...]
Dn is a change to the definition and the code, DnS the same mistake in the second statement (and the laws adapted) too, Cn one in the code alone.
COPY_OF_NATIVE needs a .tools beside it. Work folders are made in ./w next to this script. Results go to results/ID.txt."""
import os, pathlib, re, shutil, struct, subprocess, sys
here = pathlib.Path(__file__).resolve().parent; M = -10 ** 18
R, Q, P, S, X, Y, RUN = 'rule_spec', 'question_spec', 'plain', 'mosaic_spec', 'mosaic', 'mosaic_plain', 'run'
ML, IL, DL, UL, OL, RL = 'month_laws', 'index_laws', 'drought_laws', 'unique_laws', 'mosaic_laws', 'refusal_laws'
line = lambda *l: ('lines', ' '.join(map(str, l)) + '\n')
maps = lambda *l: ('maps', struct.pack(f'<{len(l)}q', *l))
def aet(i, v): return [v if j == i else M for j in range(1, 13)]
def m4(**k): return [v for i in range(1, 13) for v in k.get(f'm{i}', (M, M, M))]
C = {}
def add(n, what, base, second=None, probe=None): C[n] = (what, base, probe); second is not None and C.__setitem__(n + 'S', (what + ', in all statements', base + second, probe))

add('D1', 'P has to be below 10^8, not at most', [(S, '1 (word b 4) 100_000_000', '1 (word b 4) 99_999_999', 1), (X, '1 v 100_000_000', '1 v 99_999_999', 1), (X, '1 p 100_000_000', '1 p 99_999_999', 0)],
    [(Y, '(pixels b) 100_000_000Z', '(pixels b) 99_999_999Z', 1), (OL, '1 (word b 4) 100_000_000', '1 (word b 4) 99_999_999', 0), (OL, '1 p 100_000_000', '1 p 99_999_999', 0)], maps(0, 0, 1, 1, 10 ** 8, 1, 10 ** 8, 5))
DOWN = 'let[@def] nearest_down (a : t) (b : t) : t = (2Z * a + b - 1Z) / (2Z * b)\nlet[@def] year_in_units (w : fraction) : t = if is_missing w.over then missing () else nearest_down w.over (w.under * fine ())\n(* The months and the year in units,'
add('D2', 'a half of the year of section 3 goes down', [(R, '(* The months and the year in units,', DOWN, 1), (R, 'in_units year :: months_there', 'year_in_units year :: months_there', 1)],
    [(P, '(* {1 Section 3}', 'let[@def] rounds_down (a : t) (b : t) (m : t) : bool = 2Z * a - b <= 2Z * (m * b) && 2Z * (m * b) < 2Z * a + b\n\n(* {1 Section 3}', 1), (P, '&& rounds over (under * 10_000_000_000Z) year', '&& rounds_down over (under * 10_000_000_000Z) year', 1),
     (ML, '(* The table of the rule is the formula.', 'let (rounds_down_is @ total) (a : t) (b : {b : t | 0Z < b}) : {u : unit | rounds_down a b (nearest_down a b)} =\n  nearest_down_def a b; rounds_down_def a b (nearest_down a b);\n  let _ : {u : unit | let m = nearest_down a b in m * (2Z * b) <= 2Z * a + b - 1Z && 2Z * a + b - 1Z < m * (2Z * b) + 2Z * b && m * (2Z * b) = 2Z * (m * b)} = () in ()\n\n(* The table of the rule is the formula.', 1),
     (ML, 'let tail = in_units year ::', 'let tail = year_in_units year ::', 1), (ML, '  in_units_def year;', '  year_in_units_def year;', 1), (ML, 'else rounds_is year.over', 'else rounds_down_is year.over', 1),
     (UL, '(* {1 Section 3} *)', 'let (one_round_down @ total) (a : t) (b : {b : t | 0Z < b}) (m : {m : t | rounds_down a b m}) (k : {k : t | rounds_down a b k}) : {u : unit | m = k} =\n  rounds_down_def a b m; rounds_down_def a b k;\n  let apart (m : t) (k : {k : t | m < k}) : {u : unit | m * b + b <= k * b} = let _ : {u : unit | k * b = m * b + (k - m) * b && b <= (k - m) * b} = () in () in\n  if m < k then apart m k else if k < m then apart k m else ()\n\n(* {1 Section 3} *)', 1),
     (UL, 'begin one_round (number_at a 27Z)', 'begin one_round_down (number_at a 27Z)', 1)], line(3, 0, 2019, 25, *aet(6, 0)))
add('D3', 'the shape of the fifth map and those behind it is not looked at', [(S, 'maps b <= k || (Bigint.equal (word b (5 + 2 * k)) (word b 3) && Bigint.equal (word b (6 + 2 * k)) (word b 4) && maps_fit', 'maps b <= k || ((4 <= k || (Bigint.equal (word b (5 + 2 * k)) (word b 3) && Bigint.equal (word b (6 + 2 * k)) (word b 4))) && maps_fit', 1),
     (X, 'else Bigint.equal (word_of s (5 + 2 * k)) (word_of s 3) && Bigint.equal (word_of s (6 + 2 * k)) (word_of s 4) && fit_of', 'else (4 <= k || (Bigint.equal (word_of s (5 + 2 * k)) (word_of s 3) && Bigint.equal (word_of s (6 + 2 * k)) (word_of s 4))) && fit_of', 1)],
    [(Y, '(number b (3Z + 2Z * k) <> bands b || number b (4Z + 2Z * k) <> pixels b || some_unlike b (k - 1Z))', '((k <= 4Z && (number b (3Z + 2Z * k) <> bands b || number b (4Z + 2Z * k) <> pixels b)) || some_unlike b (k - 1Z))', 1)], maps(0, 0, 5, 1, 1, *[1, 1] * 4, 9, 9, *[5] * 5))
add('D4', 'the year 2000 has no 29 February', [(R, '(year mod 4Z = 0Z && year mod 100Z <> 0Z) || year mod 400Z = 0Z', 'year mod 4Z = 0Z && year mod 100Z <> 0Z', 1)], [(P, 'if (y + 1Z) mod 4Z = 0Z then 1Z', 'if (y + 1Z) mod 4Z = 0Z && y <> 1_999Z then 1Z', 1)], line(3, 0, 1999, 0, *aet(8, 1)))
add('D5', 'the crop year 2099 is taken', [(Q, '1_900Z 2_098Z', '1_900Z 2_099Z', 1)], [(P, '2_099Z <= v 2Z', '2_100Z <= v 2Z', 1), (RL, '2_098Z', '2_099Z', 0), (ML, '2_098Z', '2_099Z', 0)], line(3, 0, 2099, 0, *aet(1, 1)))
add('D6', 'a ratio of just 1/4 is not severe', [(R, 'if 4Z * water <= demand', 'if 4Z * water < demand', 1)], [(P, '(2Z <= c) (4Z * water <= demand)', '(2Z <= c) (4Z * water < demand)', 1)], line(4, 0, 0, 0, M, M, M, 1, *m4(m1=(10000, 40000, M))))
add('D7', 'a year needs more than [need] months', [(R, 'if y.there < need then s', 'if y.there <= need then s', 1)], [(P, 'not (here l j < number_at l 1Z)', 'not (here l j <= number_at l 1Z)', 1), (DL, 'not (here l j < number_at l 1Z)', 'not (here l j <= number_at l 1Z)', 1), (DL, 'if y.there < need then totals_of', 'if y.there <= need then totals_of', 1)], line(5, 4, 1, 1, *[5, 1] * 4))
add('D8', 'a ratio of just 1 counts as above 1', [(R, 'has_ratio water demand && demand < water', 'has_ratio water demand && demand <= water', 1)], [(P, 'need_of l i < supply l i then', 'need_of l i <= supply l i then', 1), (IL, '&& d < v)', '&& d <= v)', 1)], line(4, 0, 0, 0, M, M, M, 1, *m4(m1=(5, 5, M))))
add('D9', 'the mean of a year with three months is taken over four', [(R, 'then 4Z * y.sum', 'then 3Z * y.sum', 1)], [(P, '4Z * added_from l k 3Z 0Z', '3Z * added_from l k 3Z 0Z', 1), (DL, '4Z * added_from l k 3Z j', '3Z * added_from l k 3Z j', 1), (UL, '4Z * added_from l k 3Z 0Z', '3Z * added_from l k 3Z 0Z', 0)], line(5, 1, 1, 1, *[400, 1] * 3, M, M))
add('D10', 'the factor 10^10 of the year is left out', [(R, '(w.under * pet_year * fine ())', '(w.under * pet_year)', 1)], [(P, 'v 7Z * v 5Z * 10_000_000_000Z', 'v 7Z * v 5Z', 1), (IL, 'w.under * pet * 10_000_000_000Z', 'w.under * pet', 1), (UL, 'number_at l 7Z * number_at l 5Z * 10_000_000_000Z', 'number_at l 7Z * number_at l 5Z', 1)], line(4, 0, 0, 1, M, 8 * 10 ** 6, 6 * 10 ** 16, 1, *m4()))
add('D11', 'with worst, two moderate months are needed for a moderate year', [(R, 'else if 1Z <= y.moderate then 1Z else 0Z', 'else if 2Z <= y.moderate then 1Z else 0Z', 1)], [(P, 'else k = 2Z || votes l j 2Z = 0Z)', 'else k = 2Z || (votes l j 2Z = 0Z && 2Z <= votes l j 1Z))', 1)], line(6, 1, 1, 1, 5, 1, *[9, 0] * 3))
add('D12', 'mixed takes W only when AET is there too', [(R, 'Mixed -> if is_missing w then raw else w', 'Mixed -> if is_missing w || is_missing aet then raw else w', 1)], [(P, '(choice = 2Z && not (gone w))', '(choice = 2Z && not (gone w) && not (gone aet))', 1)], line(4, 2, 0, 0, M, M, M, 1, *m4(m1=(M, 40000, 2 * 10 ** 14))))
add('D13', 'February has the days of year y', [(R, 'days_in (if place <= 6Z then y else y + 1Z)', 'days_in y', 1)], [(P, '28Z + leap_day y', '28Z + leap_day (y - 1Z)', 1)], line(3, 0, 2019, 0, *aet(8, 1)))
add('D14', 'the crop year has always 365 days', [(R, 'if is_leap (y + 1Z) then 366Z else 365Z', '365Z', 1)], [(P, '(365Z + leap_day y) *', '365Z *', 1)], line(3, 2, 2019, 0, *aet(8, 1)))
add('D15', 'W is not checked with raw', [(Q, '| Adequacy (_, _, _, aet_year, pet_year, w, months) ->\n    if length', '| Adequacy (water, _, _, aet_year, pet_year, w, months) ->\n    if length', 1), (Q, 'else if not (corrected_right months)', 'else if (match water with Raw -> false | _ -> true) && not (corrected_right months)', 1)], [(P, 'why = 43Z then some_odd', 'why = 43Z then v 1Z <> 0Z && some_odd', 1)], line(4, 0, 0, 0, M, M, M, 1, *m4(m1=(5, 5, -1))))
add('D16', 'zero leaves out a value of 0', [(S, "Bigint.( <= ) 0Z v)", "Bigint.( < ) 0Z v)", 1), (X, 'if j.zero then 0 <= v', 'if j.zero then 0 < v', 1)], [(Y, 'else -1Z < v)', 'else 0Z < v)', 1)], maps(1, 0, 1, 1, 1, 1, 1, 0))
add('D17', 'a corrected year of 0 is missing in section 4', [(R, 'is_missing pet_year || is_missing_fraction w then', 'is_missing pet_year || w.over = 0Z || is_missing_fraction w then', 1)], [(P, 'else if gone (v 5Z) || v 6Z +', 'else if gone (v 5Z) || v 6Z = 0Z || v 6Z +', 1), (UL, 'else if gone (number_at l 5Z) || number_at l 6Z +', 'else if gone (number_at l 5Z) || number_at l 6Z = 0Z || number_at l 6Z +', 1)], line(4, 0, 0, 1, M, 5, 0, 1, *m4()))
add('D18', 'among equals mode takes moderate before severe', [(R, 'if y.good <= y.severe && y.moderate <= y.severe', 'if y.good <= y.severe && y.moderate < y.severe', 1)], [(P, '(votes l j o = votes l j k && o < k)', '(votes l j o = votes l j k && ((o = 0Z && k <> 0Z) || (o = 2Z && k = 1Z)))', 1)], line(6, 1, 0, 1, 5, 2, 5, 2, 9, 1, 9, 1))
add('D19', 'the corrected year of section 3 is missing when its water is 0', [(R, 'if months_there l = 0Z then nothing', 'if months_there l = 0Z || water_sum y 1Z l = 0Z then nothing', 1)], [(P, '(if n = 0Z || (gaps', '(if n = 0Z || known_water y a 1Z = 0Z || (gaps', 1), (UL, '(if known a 1Z = 0Z ||', '(if known a 1Z = 0Z || known_water y a 1Z = 0Z ||', 1)], line(3, 0, 2019, 0, *aet(1, 0)))
add('D20', 'section 6 takes at most 999 years', [(Q, '| Types (need, _, n, years) ->\n    if not (in_range 1Z 4Z need) then 61Z\n    else if 1_000Z < n', '| Types (need, _, n, years) ->\n    if not (in_range 1Z 4Z need) then 61Z\n    else if 999Z < n', 1)], [(P, 'why = 53Z || why = 62Z then 1_001Z <= v 3Z', 'why = 53Z then 1_001Z <= v 3Z else if why = 62Z then 1_000Z <= v 3Z', 1)], line(6, 1, 0, 1000, *[5, 1] * 4000))
# In what both statements share.
add('X1', 'the number of a character: 160 counts as 32', [('../zones/maps_spec', 'external code_of : char -> int @@ total = "%identity"', 'external code_of : char -> int @@ total = "%identity"\nlet (code_of @ total) (c : char) : int = let v = code_of c in if v = 160 then 32 else v', 1)], None, ('lines', b'5 1 1\xa00\n'))
add('X2', '0.48 for 0.47 in the table and in the formula', [(R, 'if month = 1Z then 2_019_969_684Z', 'if month = 1Z then 1_933_367_144Z', 1)], None, line(3, 0, 2019, 10000, *aet(7, 0)))

# In the code alone.
add('C1', 'the least number of the machine is written by its negative', [('program', '| Some n when -4_611_686_018_427_387_904 < n ->', '| Some n ->', 1)])
add('C2', 'a return is no blank for the reader', [('scan', 'if c = 32 || c = 9 || c = 13 then begin', 'if c = 32 || c = 9 then begin', 1)])
add('C3', 'one digit more in numbers of the machine', [('scan', 'Few (v, n) when n <= 100_000_000_000_000_000', 'Few (v, n) when n <= 1_000_000_000_000_000_000', 1)])
add('C4', 'the last line without a line feed is asked once more', [('program', 'if e < View.length s then Line (t, { from = e + 1 }) else Line (t, { from = e })', 'if e < View.length s then Line (t, { from = e + 1 }) else Line (t, { from = i })', 1)])
add('C5', 'a value of a map with high bytes beyond a limit is taken', [(X, 'v = -1_000_000_000_000_000_000 then v else', 'v <= -1_000_000_000_000_000_000 then v else', 1)])
add('C6', 'the pixel begins again one place late', [(X, 'if p + 1 < j.z.pixels_ then p + 1 else 0', 'if p < j.z.pixels_ then p + 1 else 0', 1)])
add('C7', 'pixel shows the map also for a missing band', [(X, 'Bigint.equal', 'Bigint.equal', 0), (X, 'r end else nothing end', 'r end else { v = -1_000_000_000_000_000_000; place = f.which } end', 1)])
add('C8', 'a longer file is taken', [(X, 'if View.length s <> 8 * stop || not (fit_of s z 0) then Bad 22', 'if View.length s < 8 * stop || not (fit_of s z 0) then Bad 22', 1)])
add('C9', 'only three kinds of failure are caught', [(RUN, 'with why -> say (match', 'with (Sys_error _ | Stack_overflow | Failure _) as why -> say (match', 1)])
add('C10', 'a failure while OUT is closed is not told', [(RUN, 'how ch b; close_out ch;', 'how ch b; close_out_noerr ch;', 1)])
add('C11', 'a failure to say done is not told', [(RUN, 'print_endline "done"; close_out stdout', 'print_endline "done"', 1)])
add('C12', 'OUT is opened before the answer is made', [(RUN, 'let s = read file in write out Buffer.output_buffer (lines s)', 'let s = read file in close_out (open_out_bin out); write out Buffer.output_buffer (lines s)', 1)])
add('C13', 'OUT is removed when something fails', [(RUN, 'with why -> say', 'with why -> (if Array.length Sys.argv = 3 && Sys.file_exists Sys.argv.(2) && not (Sys.is_directory Sys.argv.(2)) && (Unix_like.size Sys.argv.(2) = 0) then Sys.remove Sys.argv.(2)); say', 1), (RUN, 'let read file =', 'module Unix_like = struct let size f = In_channel.with_open_bin f (fun c -> Int64.to_int (In_channel.length c)) end\nlet read file =', 1)])
add('C14', 'OUT is not cut to its new length', [(RUN, 'open_out_bin out', 'open_out_gen [Open_wronly; Open_creat; Open_binary] 0o666 out', 1)])
add('C15', 'OUT is written when maps are refused', [(RUN, '| Mosaic.Bad why -> print', '| Mosaic.Bad why -> close_out (open_out_bin out); print', 1)])
add('C16', 'the answer is cut at 1 GB', [(RUN, 'go (Program.first s); b', 'go (Program.first s); Buffer.truncate b (min (Buffer.length b) 1_000_000_000); b', 1)])
add('C17', 'a new OUT can be read by its owner only', [(RUN, 'open_out_bin out', 'open_out_gen [Open_wronly; Open_creat; Open_trunc; Open_binary] 0o600 out', 1)])
add('C18', 'refused maps end with 0', [(RUN, 'close_out stdout; exit 2', 'close_out stdout; exit 0', 1)])
add('C19', 'a full stack is not caught', [(RUN, 'Sys.with_async_exns (fun () -> match', '(fun f -> f ()) (fun () -> match', 1)])
add('C20', 'a file called maps is taken as questions', [(RUN, 'when file <> "maps" ->', '->', 1)])

def one(n, native, good):
    what, edits, probe = C[n]; w = here / 'w' / n; shutil.rmtree(w, ignore_errors=True); w.mkdir(parents=True); (w / '.tools').symlink_to((native.parent / '.tools').resolve())
    shutil.copytree(native, w / 'native', ignore=shutil.ignore_patterns('build')); d = w / 'native/farm_water'
    for f, old, new, count in edits:
        p = d / f'{f}.ml'; t = p.read_text(); k = t.count(old)
        if k == 0 or count and k != count: sys.exit(f'{n}: {k} times in {f}: {old[:80]}')
        p.write_text(t.replace(old, new))
    say = [f'{n}: {what}']; env = os.environ | {'ONLY': 'proof'}
    r = subprocess.run([d / 'build.sh'], env=env, capture_output=True, text=True); log = r.stdout + r.stderr; proved = r.returncode == 0
    say.append('proofs: ' + ('pass' if proved else 'FAIL ' + ' | '.join(l for l in log.split('\n') if l and not re.match(r'^/|\s*\d+ \||\s*\^', l))[:300]))
    if proved:
        out = w / 'native/build/farm_water'; order = [pathlib.Path(l).name + '.cmx' for l in (d / 'order.txt').read_text().split()]
        r = subprocess.run([w / 'native/areas/voxc', '-O3', '-w', '+228-222', '-warn-error', '+228', *order, 'run.ml', '-o', 'farm_water'], cwd=out, capture_output=True, text=True)
        if r.returncode: say.append('link: ' + r.stderr[:300])
        else:
            run = out / 'farm_water'
            for t in ('examples', 'effects', 'runner_test'):
                r = subprocess.run([sys.executable, '-I', d / f'{t}.py', run], capture_output=True, text=True); say.append(f'{t}: ' + ('pass' if r.returncode == 0 else 'FAIL ' + (r.stdout + r.stderr[-300:])[:260].replace('\n', ' | ')))
            if probe:
                mode, text = probe; i, o = w / 'in', w / 'out'; i.write_bytes(text if isinstance(text, bytes) else text.encode())
                def ask(p): o.unlink(missing_ok=True); r = subprocess.run([p, *(['maps'] if mode == 'maps' else []), i, o], capture_output=True, text=True); return f'exit {r.returncode} {r.stdout.strip()} ' + (repr(o.read_bytes()[:400]) if o.exists() else 'no OUT')
                say += [f'input: {mode} {text[:200]!r}', 'changed: ' + ask(run), 'right:   ' + ask(good)]
    (here / 'results').mkdir(exist_ok=True); (here / 'results' / f'{n}.txt').write_text('\n'.join(say) + '\n'); print('\n'.join(l[:420] for l in say), flush=True); shutil.rmtree(w)
if __name__ == '__main__':
    native, good = (pathlib.Path(a).resolve() for a in sys.argv[1:3])
    for n in sys.argv[3:] or C: one(n, native, good)
