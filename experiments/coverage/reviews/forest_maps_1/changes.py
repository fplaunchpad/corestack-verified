#!/usr/bin/env python3
"""Changes to forest_maps: python3 -I changes.py BASE WORK [ID ...]. BASE has .tools and native. Each change is made in a copy WORK/ID, built and tested."""
import os, pathlib, re, shutil, subprocess, sys
from concurrent.futures import ThreadPoolExecutor
A,M,MS,MR,MP,T,W,CS,C,CP,SS,SL,SP,B,R,AS='axis maps maps_spec maps_read maps_program threshold whole_root classes_spec classes classes_program slope_spec slope slope_program bounds_spec run axis_spec'.split()
CH = {
# --- code alone
'C1':('a centre on a line goes to the pixel before it',[(A,"if far || Bigint.( < ) p next.hi then begin","if far || Bigint.( <= ) p next.hi then begin")]),
'C2':('a row without a source is always sure',[(A,"if far then Bigint.( <= ) last.hi p else","if far then true else")]),
'C3':('year 3 without regrown ignores year 2',[(M,"t3 = both t2 s3 }","t3 = both s1 s3 }")]),
'C4':('distance at the row and column exchanged',[(M,"near c r in\n        if m","near r c in\n        if m")]),
'C5':('root one too small when it is exact',[(W,"if t <= left then Int.Refined.div twice 2 + 1","if t < left then Int.Refined.div twice 2 + 1")]),
'C6':('exactly the share is not enough',[(T,">= j.share_ * all then first_bin","> j.share_ * all then first_bin")]),
'C7':('no edge is said as no loss',[(T,"else if q.low = -1 then No_edge","else if q.low = -1 then No_loss")]),
'C8':('regrown is looked at before the sides',[(MR,"    else if j.form = 1 && not (Sides.right (ghost_ (View.contents s)) j) then Bad Sides\n    else if not (yes_no j.regrown_) then Bad Regrown\n","    else if not (yes_no j.regrown_) then Bad Regrown\n    else if j.form = 1 && not (Sides.right (ghost_ (View.contents s)) j) then Bad Sides\n")]),
'C9':('a risk on a class limit goes to the class below',[(C,"    if l <= x then find (ghost_ s) t x m hi","    if l < x then find (ghost_ s) t x m hi")]),
'C10':('a slope is always sure',[(SL,"sure = Bigint.( < ) (Bigint.( * ) q.above l.high2) (Bigint.( * ) q.below l.low1) }","sure = true }")]),
'C11':('the size to the east is used for the south',[(SL,"(number_of s (6 + j.h_ + r)) in","(number_of s (6 + r)) in")]),
'C12':('space of A: above 5,000,000 new pixels it writes a refusal and ends with 2',[(MP,"  let none : int iarray = [: :] in\n","  let none : int iarray = [: :] in\n  (match p with Go (_, _, w) when w.n_ > 5_000_000 -> print_string \"refused pixels\\n\"; exit 2 | _ -> ());\n")]),
'C13':('space of C: above 1,100,000 pixels it does not end',[(SP,"  match p with\n  | Go j when 4_000 < j.n ->","  (match p with Go j when j.n > 1_100_000 -> while true do () done | _ -> ());\n  match p with\n  | Go j when 4_000 < j.n ->")]),
'C14':('no memory ends with 2',[(R,'prerr_endline "no memory"; exit 3','prerr_endline "no memory"; exit 2')]),
'C15':('only the first 100,000,000 bytes of IN are read',[(R,"In_channel.with_open_bin file In_channel.input_all","In_channel.with_open_bin file (fun c -> let b = Buffer.create 65536 in (try while Buffer.length b < 100_000_000 do Buffer.add_channel b c 1 done with End_of_file -> ()); Buffer.contents b)")]),
'C16':('an error at the end of the page is not seen',[(R,"put stdout page; close_out stdout;","put stdout page; close_out_noerr stdout;")]),
'C17':('the page comes before OUT is written',[(R,"      (match write with Some w -> let ch","      put stdout page; flush stdout;\n      (match write with Some w -> let ch"),(R,"put stdout page; close_out stdout;","close_out stdout;")]),
'C18':('a stack that overflows is not caught',[(R,"try Sys.with_async_exns (fun () -> match","try (fun f -> f ()) (fun () -> match")]),
'C19':('space of C: above 1,100,000 pixels a line more on the page',[(SP,"  match p with\n  | Go j when 4_000 < j.n ->","  (match p with Go j when j.n > 1_100_000 -> print_string \"refused size\\n\" | _ -> ());\n  match p with\n  | Go j when 4_000 < j.n ->")]),
'C20':('the check of a map needs stack for each pixel',[(MR,"if 0 < n then (if allowed m (cell_of s w m (n - 1)) then map_ok s w m (ghost_ all) (n - 1) else false) else true","if 0 < n then (let here = allowed m (cell_of s w m (n - 1)) in if here then (let r = map_ok s w m (ghost_ all) (n - 1) in if r then true else false) else false) else true")]),
# --- definition and code
'B1':('the centre is 1 mm too far north or west',[(AS,"(25_000Z * of_int k + 12_500Z)","(25_000Z * of_int k + 12_499Z)"),(A,"12_500Z","12_499Z",'all')]),
'B2':('the larger number of rows when it is not sure',[(AS,"at_least_one (ceiling (low a n)","at_least_one (ceiling (high a n)")]),
'B3':('sure leaves out the columns',[(MS,"  && Axis_spec.sources_sure (down_axis b) (rows b) g.from_rows g.h && Axis_spec.sources_sure (across_axis b) (cols b) g.from_cols g.d","  && Axis_spec.sources_sure (down_axis b) (rows b) g.from_rows g.h"),(MP,"o.sides_sure && down.all_sure && across.all_sure","o.sides_sure && down.all_sure")]),
'B4':('no source is no forest',[(MS,"(if m = 0 || m = 1 then 0 else -1) else cell f.b","0 else cell f.b"),(M,"if o = -1 then (if m = 0 || m = 1 then 0 else -1) else cell_of","if o = -1 then 0 else cell_of")]),
'B5':('year 3 without regrown ignores year 1',[(MS,"if regrown = 1 then s3 else both (both s1 s2) s3","if regrown = 1 then s3 else both s2 s3"),(M,"t3 = both t2 s3 }","t3 = both s2 s3 }"),(M,"if j.regrown_ = 1 then s3 else both (both s1 s2) s3","if j.regrown_ = 1 then s3 else both s2 s3")]),
'B6':('a pixel that is not known is an edge only inside',[(MS,"|| (blank = 1 && state = -1)","|| (blank = 1 && state = -1 && inside = 1)")]),
'B7':('forest without an edge has the distance 0',[(MS,"if m = Near_spec.nowhere then v = -1 else Root.right m v end","if m = Near_spec.nowhere then v = 0 else Root.right m v end"),(M,"if m = Near_spec.nowhere then -1 else","if m = Near_spec.nowhere then 0 else")]),
'B8':('losses outside the district count',[(MS,"in taken f 0 r c = 1 && state f 1 r c = 1 &&","in state f 1 r c = 1 &&"),(T,"taken_of s j.n f r c o 0 = 1 && state_of s j f r c o 1 = 1","state_of s j f r c o 1 = 1")]),
'B9':('the bin ends after its upper end',[(MS,"nearer f t (low + 25 * (k + 1)) n >=","nearer f t (low + 25 * (k + 1) + 1) n >="),(T,"(low + 25 * (k + 1)) 0 0 >=","(low + 25 * (k + 1) + 1) 0 0 >="),(T,"nearer_def f t (low + 25 * (k + 1)) 0)","nearer_def f t (low + 25 * (k + 1) + 1) 0)"),(T,"(q.low + 25 * (top + 1)) n","(q.low + 25 * (top + 1) + 1) n",'all')]),
'B10':('the middle of a bin is rounded up',[(MS,"v = low + 25 * k + 12","v = low + 25 * k + 13"),(T,"q.low + 25 * k + 12)","q.low + 25 * k + 13)")]),
'B11':('blank is looked at before border',[(MS,"  else if not (yes_no (border b)) then Some Border\n  else if not (yes_no (blank b)) then Some Blank\n","  else if not (yes_no (blank b)) then Some Blank\n  else if not (yes_no (border b)) then Some Border\n"),(MR,"    else if not (yes_no j.border_) then Bad Border\n    else if not (yes_no j.blank_) then Bad Blank\n","    else if not (yes_no j.blank_) then Bad Blank\n    else if not (yes_no j.border_) then Bad Border\n")]),
'B12':('a map that ends at exactly 180 degrees is refused',[(MS,"of_int (cols b) * of_int (wide b) <= 180_","of_int (cols b) * of_int (wide b) < 180_"),(MR,"of_int j.cols_ * of_int j.wide_ <= 180_","of_int j.cols_ * of_int j.wide_ < 180_")]),
'B13':('the highest risk is in class 2, as in CoRE Stack',[(CS,"if x = s.v then s.n else s.n + 1","if x = s.v then (if s.n = 1 then 1 else 2) else s.n + 1")]),
'B14':('the top of the file is given when no risk is in use',[(CS,"if m = -1 then 0 else if top b = 0 then m else top b","if m = -1 then top b else if top b = 0 then m else top b"),(CP,"if l = -1 then 0 else if j.top_ = 0","if l = -1 then j.top_ else if j.top_ = 0")]),
'B15':('the sizes to the east and to the south are exchanged',[(SS,"let[@def] east (b : bytes) (r : int) = number b (6 + r)","let[@def] east (b : bytes) (r : int) = number b (6 + rows b + r)"),(SS,"let[@def] south (b : bytes) (r : int) = number b (6 + rows b + r)","let[@def] south (b : bytes) (r : int) = number b (6 + r)"),(SL,"(number_of s (6 + r)) in","(number_of s (6 + j.h_ + r)) in@"),(SL,"(there_of s j (r + 1) c (p + w)) (number_of s (6 + j.h_ + r)) in","(there_of s j (r + 1) c (p + w)) (number_of s (6 + r)) in"),(SL," in@"," in")]),
'B16':('one neighbour counts as two steps',[(SS,"{ up = 10 * (after - own); over = size }","{ up = 10 * (after - own); over = 2 * size }")]),
'B17':('a slope within about 1/10^8 of a degree below half a step is not sure',[(B,"n * run_high s < d * rise_low s","n * run_high s * 1_000_000_001Z < d * rise_low s * 1_000_000_000Z"),(SL,"Bigint.( < ) (Bigint.( * ) q.above l.high2) (Bigint.( * ) q.below l.low1)","Bigint.( < ) (Bigint.( * ) (Bigint.( * ) q.above l.high2) 1_000_000_001Z) (Bigint.( * ) (Bigint.( * ) q.below l.low1) 1_000_000_000Z)")]),
'B18':('no slope is ever sure',[(B,"n * run_high s < d * rise_low s","n * run_high s + d * rise_low s < 0Z"),(SL,"Bigint.( < ) (Bigint.( * ) q.above l.high2) (Bigint.( * ) q.below l.low1)","Bigint.( < ) (Bigint.( + ) (Bigint.( * ) q.above l.high2) (Bigint.( * ) q.below l.low1)) 0Z")]),
'B19':('the counted changes come before the given ones',[(MS,"(periods s1 s2 s3 (periods t1 t2 t3 (four d1","(periods t1 t2 t3 (periods s1 s2 s3 (four d1"),(MP,"(periods q.#s1 q.#s2 q.#s3 (periods q.#t1 q.#t2 q.#t3 (four d1","(periods q.#t1 q.#t2 q.#t3 (periods q.#s1 q.#s2 q.#s3 (four d1")]),
'B20':('a missing slope is not sure',[(SS,"then v.s = missing && v.sure else","then v.s = missing && not v.sure else"),(SL,"{ s = missing; sure = true }","{ s = missing; sure = false }")]),
}
def one(k, base, work, env):
    name, edits = CH[k]; d = work/k; shutil.rmtree(d, ignore_errors=True); d.mkdir(parents=True); (d/'.tools').symlink_to((base/'.tools').resolve())
    shutil.copytree(base/'native', d/'native', ignore=shutil.ignore_patterns('build', '__pycache__')); fm = d/'native/forest_maps'
    for e in edits:
        f = fm/(e[0] + ('' if '.' in e[0] else '.ml')); t = f.read_text(); n = t.count(e[1])
        if n == 0 or (n != 1 and len(e) < 4): return k, f'PATCH {n} {e[0]}: {e[1][:50]}'
        f.write_text(t.replace(e[1], e[2]))
    r = subprocess.run(['bash', fm/'build.sh'], env=env | {'ONLY': 'program'}, capture_output=True, text=True); (d/'log').write_text(r.stdout + '\n----\n' + r.stderr)
    if r.returncode: last = (r.stdout.split() or ['?'])[-1]; return k, f'rejected in {last}: ' + ' '.join(r.stderr.split())[:230]
    exe = d/'native/build/forest_maps_proof/forest_maps'; out = []
    for t in ('examples', 'compare', 'effects', 'runner_test'):
        try: q = subprocess.run([sys.executable, '-I', fm/f'{t}.py', exe], env=env, capture_output=True, text=True, timeout=900); s = 'passes' if q.returncode == 0 else 'SEES ' + (q.stdout+q.stderr).strip()[-160:].replace('\n', ' | ')
        except subprocess.TimeoutExpired: s = 'SEES time'
        out.append(f'{t} {s}')
    return k, 'ACCEPTED; ' + '; '.join(out)
if __name__ == '__main__':
    base, work = map(pathlib.Path, sys.argv[1:3]); ids = sys.argv[3:] or list(CH); env = dict(os.environ, PYTHONDONTWRITEBYTECODE='1')
    with ThreadPoolExecutor(2) as p:
        for k, r in p.map(lambda k: one(k, base, work, env), ids): print(k, '|', CH[k][0], '|', r, flush=True)
