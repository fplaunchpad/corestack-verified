#!/usr/bin/env python3
"""40 changes. usage: changes.py COPY [IDS...]   COPY holds native/hazards, built once. Works in OUT/work, 2 at a time. Writes changes.csv.
A change: id, kind, file edits (file, old, new), command, input, note, cause."""
import csv, pathlib, re, shutil, subprocess, sys, os, concurrent.futures as cf
HERE = pathlib.Path(__file__).resolve().parent; COPY = pathlib.Path(sys.argv[1]).resolve(); W = HERE / 'work'; W.mkdir(exist_ok=True)
M = -10**12; m60 = '2 60 726 ' + f'{M} ' * 726 + '726 ' + '0 ' * 726 + '\n'
one = '3 1 1 5 1 1'
OUTDEF = 'Answers -> answers (lines_from b 0) |'
FIRST = "| Answers -> ghost_ (is_work_def (View.contents s) (Lines 0); to_come_def (View.contents s) (Lines 0)); { work = Lines 0 }"
READ = 'let s = In_channel.with_open_bin file In_channel.input_all in'
SAT = '4_611_686_018_427_387_903'
def big(v): return [('digits.ml', f'then {SAT}\n', f'then {v}\n'), ('digits.ml', f'then {SAT} else -small', f'then {v} else -small'), ('digits.ml', f'Size.nearest false 9_999_999_999_999_999_999Z = {SAT}', f'Size.nearest false 9_999_999_999_999_999_999Z = {v}')]
def table(new): return [('text_spec.ml', "'\\n' -> 10 | _ -> 0", f"'\\n' -> 10 | {new} | _ -> 0")]
pix = '1 0 1000 0 1 4 4 2 0 0 0 1 4 0 0 0 10 4 1 1 1 1 5 5 5 5 5 5\n'
C = [
 (1,'code',[('digits.ml',f'then {SAT} else -small','then 0 else -small')],'answers','3 1 1 99999999999999999999 1 1\n','reader: a number above 63 bits becomes 0'),
 (2,'code',[('digits.ml','if small < -461_168_601_842_738_790 ||','if small < -61_168_601_842_738_790 ||')],'answers','3 1 1 5 1 1\n','reader: overflow found too early'),
 (3,'code',[('program.ml','if s.wrong then begin ghost_ (none s.back Digits.Wrong); None end else gather','if s.wrong && s.back === [] then begin ghost_ (none s.back Digits.Wrong); None end else gather'.replace("s.back === []","(match s.back with [] -> true | _ -> false)"))],'answers','3 1 1 5 1 1 x\n','a bad last word is dropped'),
 (4,'code',[('program.ml','if 1_000_000_000_000_000_000 < all then','if 1_000_000_000_000_000_000 <= all then')],'areas','','limit of 10^18 itself refused'),
 (5,'code',[('program.ml','spell (k :: t :: figures)','spell (t :: k :: figures)')],'areas','2 1\n','year before watershed'),
 (6,'code',[('program.ml','last < 1 || 60 < last then refused 1 20','last < 1 || 61 < last then refused 1 20')],'areas','1 61\n','last year 61'),
 (7,'code',[('areas.ml','v :: later -> near v 10_000 ::','v :: later -> near (v - 1) 10_000 ::')],'areas',f'1 1\n1 5000 0 1 3 {M} {M}\n','half a square metre goes down'),
 (8,'code',[('zscore.ml','then ~- (c / 2Z) else (r + 1Z) / 2Z','then ~- ((c + 1Z) / 2Z) else (r + 1Z) / 2Z')],'answers',pix,'negative z: half away from 0'),
 (9,'code',[('tree.ml','if k <= 1 then Node (even, Some v, odd)','if k <= 1 || k = 65_536 then Node (even, Some v, odd)')],'areas','','watershed 65,536 overwrites another'),
 (10,'code',[('program.ml','    if i < View.length s then begin\n      let e = end_of s i in\n      ghost_ (chars_def b e e);\n      let t = answer_line','    if i < View.length s && i < 1_000_000_000 then begin\n      let e = end_of s i in\n      ghost_ (chars_def b e e);\n      let t = answer_line')],'answers','','stops after 10^9 characters'),
 (11,'code',[('run.ml',READ,READ+' let s = if String.starts_with ~prefix:"\\xef\\xbb\\xbf" s then String.sub s 3 (String.length s - 3) else s in')],'answers',b'\xef\xbb\xbf3 1 1 5 1 1\n','a byte order mark is accepted'),
 (12,'code',[('run.ml',READ,READ+' let s = if String.length s > 600_000_000 then String.sub s 0 600_000_000 else s in')],'answers','BIG','an input above 600 MB is cut'),
 (13,'code',[('run.ml','let write command s ch =','let write command s ch =\n  let n = ref 0 in'),('run.ml','List.iter (fun v ->','incr n; if command = Text_spec.Areas && !n > 100_000 then () else List.iter (fun v ->')],'areas','100001 1\n','a map ends after 100,000 lines'),
 (14,'code',[('run.ml','("answers" | "areas") as word','("answers" | "areas" | "area") as word')],'area','1 1\n','the unknown word "area" gives answers to lines'),
 (15,'code',[('run.ml',READ,READ+" let s = String.map (fun c -> if c = '\\012' then ' ' else c) s in")],'answers',b'3 1 1\x0c5 1 1\n','a form feed is a blank'),
 (16,'code',[('run.ml','open_out_bin out','open_out_gen [Open_wronly; Open_creat; Open_binary] 0o644 out')],'answers',one+'\n','longer old output stays'),
 (17,'code',[('run.ml','s ch; close_out ch;','s ch; close_out_noerr ch;')],'answers','','no room at the end of the output is not seen'),
 (18,'code',[('run.ml','print_endline "done"; close_out stdout','print_string "done\\n"')],'answers','','a standard output that fails is not seen'),
 (19,'code',[('run.ml',READ+'\n      let ch = open_out_bin out in','let ch = open_out_bin out in\n      '+READ)],'answers','','the output is emptied before the input is read'),
 (20,'code',[('run.ml','go later in','go later in'),('run.ml','List.iter (fun v -> output_char ch (Char.chr v)) t','List.iteri (fun i v -> if i < 8_000 then output_char ch (Char.chr v)) t')],'answers',m60,'a line of an answer is cut at 8,000 characters'),
 (21,'both',big('(-1_000_000_000_000)'),'answers','3 0 1 99999999999999999999 1 1\n','a number above 63 bits is missing data'),
 (22,'both',big('0'),'answers','1 1 10 0 1 1 1 2 0 0 0 1 1 0 1 1 2 500000 99999999999999999999\n','a number above 63 bits is 0'),
 (23,'both',[('text_spec.ml',OUTDEF,'Answers -> answers (lines_from b (if 0 < Iarray.length b && at b 0 = 0 then 1 else 0)) |'),('program.ml',FIRST,"| Answers -> let i = if 0 < View.length s && character s 0 = 0 then 1 else 0 in ghost_ (is_work_def (View.contents s) (Lines i); to_come_def (View.contents s) (Lines i)); { work = Lines i }")],'answers','x3 1 1 5 1 1\n','a first character of another kind is skipped'),
 (24,'both',[('text_spec.ml',OUTDEF,'Answers -> if 0 < Iarray.length b && at b (Iarray.length b - 1) = 45 then [] else answers (lines_from b 0) |'),('program.ml',FIRST,"| Answers -> if 0 < View.length s && character s (View.length s - 1) = 45 then begin ghost_ (is_work_def (View.contents s) Nothing; to_come_def (View.contents s) Nothing); { work = Nothing } end else begin ghost_ (is_work_def (View.contents s) (Lines 0); to_come_def (View.contents s) (Lines 0)); { work = Lines 0 } end")],'answers',one+'\n-','all answers are lost when the input ends with a minus'),
 (25,'both',table("'\\012' -> 32"),'answers',b'3 1 1\x0c5 1 1\n','a form feed is a blank'),
 (26,'both',table("'\\160' -> 32"),'answers',b'3 1 1\xa05 1 1\n','byte 160 is a blank'),
 (27,'both',table("'_' -> 48"),'answers','3 1 1 1_0 1 1\n','an underscore is the digit 0'),
 (28,'both',table("'O' -> 48"),'answers','3 1 1 5O 1 1\n','a capital O is the digit 0'),
 (29,'both',[('areas_spec.ml','Some a -> near a 10_000','Some a -> near (a - 1) 10_000'),('areas.ml','v :: later -> near v 10_000 ::','v :: later -> near (v - 1) 10_000 ::')],'areas',f'1 1\n1 5000 0 1 3 {M} {M}\n','areas: a half goes down'),
 (30,'both',[('areas_spec.ml','Bigint.( < ) 1_000_000_000_000_000_000Z all','Bigint.( <= ) 1_000_000_000_000_000_000Z all'),('program.ml','if 1_000_000_000_000_000_000 < all then','if 1_000_000_000_000_000_000 <= all then')],'areas','','exactly 10^18 refused'),
 (31,'both',[('spec.ml','p.n_green <> p.years + 1 then 5','p.n_green <> p.years + 1 && p.n_green <> p.years then 5')],'answers','1 1 10 0 1 1 1 2 0 0 0 1 1 0 1 1 1 500000\n','green with Y values accepted'),
 (32,'both',[('spec.ml','(if a <= t && t <= b && v <> gone then 1 else 0) + count_in','(if a <= t && t <= b then 1 else 0) + count_in')],'answers',f'1 0 1000 0 1 4 4 2 0 0 0 1 4 {M} 0 0 10 4 1 1 1 1 5 5 5 5 5 5\n','missing values count in n'),
 (33,'both',[('spec.ml','let late = if t + p.reach < p.last then t + p.reach else p.last in','let late = t + p.reach in')],'answers','1 1 10 0 1 3 2 2 0 0 0 1 3 0 0 0 3 0 0 1 4 5 5 5 5\n','trees after end fill a year'),
 (34,'both',[('spec.ml','p.start <= t && t <= p.stop && year k t = 2','p.start <= t && t <= p.stop && t <= p.last && year k t = 2')],'answers','1 1 10 0 1 3 1 2 0 0 1 1 3 20 0 0 3 1 1 1 4 1 1 400000 1\n','normal years after end do not count'),
 (35,'both',[('spec.ml','else if losses l = 0 then 0 else near','else if losses l = 0 then gone else near')],'answers','1 1 10 0 1 2 2 2 0 0 0 1 2 0 20 2 1 1 3 500000 500000 1\n','mean resilience class missing and not 0'),
 (36,'both',[('questions.ml','| _ -> 32 :: joined later)','| _ -> 32 :: 32 :: joined later)'),('program.ml','(32 :: rest))','(32 :: 32 :: rest))')],'answers',one+'\n','two blanks between numbers'),
 (37,'both',[('small_spec.ml','let[@def] rec largest (l : int list) = match l with [] -> gone','let[@def] rec largest (l : int list) = match l with [] -> 0')],'answers',f'3 1 1 {M} 1 {M}\n','largest of only missing years is 0'),
 (38,'both',[('text_spec.ml','chars b i e :: (if','(if e < Iarray.length b then fun (l : Digits.text list) -> chars b i e :: l else fun (l : Digits.text list) -> l) (if')],'answers',one,'a last line without a line feed is dropped'),
 (39,'both',[('areas_spec.ml','refusal [at; why]','refusal [why; at]'),('program.ml','Ready (refuse [at; why])','Ready (refuse [why; at])')],'areas','1 61\n','reason before the line'),
 (40,'both',[('areas_spec.ml','let all = Bigint.add before (Bigint.of_int c.area) in','let all = Bigint.add before (Bigint.of_int (if c.shed = 0 then 0 else c.area)) in'),('program.ml','let all = area + c.area in','let all = area + (if c.shed = 0 then 0 else c.area) in')],'areas','','area outside all watersheds is not counted for the limit'),
]
CAUSE = {21:'',22:21,23:'',24:23,25:'',26:25,27:25,28:25,11:'',12:11,13:11,14:11,15:11,20:11}
if os.path.exists(HERE/'more.py'): exec((HERE/'more.py').read_text())
def sh(cmd, cwd, t=400, env=None):
    p = subprocess.run(cmd, cwd=cwd, capture_output=True, text=True, errors='replace', timeout=t, env={**os.environ, **(env or {})}); return p.returncode, p.stdout + p.stderr
def witness(run, word, text, d):
    if text == '': return ''
    i, o = d/'w.in', d/'w.out'; o.write_text('9'*40 + '\n')
    if text == 'BIG':
        with open(i,'w') as f:
            for _ in range(61): f.write((one+'\n')*833_334)
    else: i.write_bytes(text if isinstance(text, bytes) else text.encode())
    p = subprocess.run([run, word, i, o], capture_output=True, text=True)
    with open(o) as f: s = f.read(120); f.seek(0,2); n = f.tell()
    i.unlink(); o.unlink(); return f'exit {p.returncode}, {n} bytes: {s!r}'
def go(c):
    n, kind, edits, word, text, note = c; d = W/str(n)
    if d.exists(): shutil.rmtree(d)
    (d/'native').mkdir(parents=True); shutil.copytree(COPY/'native/hazards', d/'native/hazards'); (d/'.tools').symlink_to(COPY/'.tools'); (d/'reference').symlink_to(COPY/'reference')
    for x in ('library','areas','trusted.py'): shutil.copytree(COPY/'native'/x, d/'native'/x) if (COPY/'native'/x).is_dir() else shutil.copy(COPY/'native'/x, d/'native'/x)
    for f, a, b in edits:
        p = d/'native/hazards'/f; s = p.read_text(); assert s.count(a) == 1, (n, f, a, s.count(a)); p.write_text(s.replace(a, b))
    b = d/'native/hazards/build.sh'; s = b.read_text(); b.write_text(s.replace('python3 ../../hazards/runner_test.py\n','')); r, out = sh(['bash', b], d)
    row = dict(number=n, where=kind+': '+','.join(sorted({e[0] for e in edits})), what=note, compiles='yes' if r == 0 else 'no', test='', right='', wrong_result='', error='')
    if r: row['error'] = ' '.join(re.sub(r'\s+',' ',out).split('Error')[-1].split())[:160] + ' @ ' + ''.join(re.findall(r'File "([^"]*)", line (\d+)', out)[-1] if re.findall(r'File "([^"]*)", line (\d+)', out) else '')
    else:
        R = d/'native/build/hazards/run'; row['wrong_result'] = witness(R, word, text, d); row['right'] = witness(COPY/'native/build/hazards/run', word, text, d)
        a = sh(['python3', d/'native/hazards/runner_test.py'], d); e = sh(['python3', d/'native/hazards/against_reference.py','7','4000'], d)
        row['test'] = f"runner_test {'CATCHES: ' + a[1].strip()[-160:] if a[0] else 'passes'}; against_reference {'CATCHES' if e[0] else 'passes'}"
    row['same_cause_as'] = CAUSE.get(n, ''); print(row, flush=True)
    (d/'row').write_text(repr(row)); shutil.rmtree(d/'native/build', ignore_errors=True); return row
ids = set(map(int, sys.argv[2:])); 
with cf.ThreadPoolExecutor(2) as ex: rows = list(ex.map(go, [c for c in C if not ids or c[0] in ids]))
if not ids or len(sys.argv) > 2:
    allr = [eval((W/str(c[0])/'row').read_text()) for c in C if (W/str(c[0])/'row').exists()]
    with open(HERE/'changes.csv','w',newline='') as f:
        w = csv.DictWriter(f, fieldnames=['number','where','what','compiles','test','wrong_result','right','same_cause_as','error']); w.writeheader(); w.writerows(allr)
