#!/usr/bin/env python3
"""The 40 changes. usage: changes.py NATIVE_COPY_ROOT NUMBER...   (or 'all'); each is applied to the copy, built, tested and undone.
NATIVE_COPY_ROOT has native/, reference/hazards and .tools. Appends to results.jsonl beside this file."""
import sys, pathlib, subprocess, json, os, time, shutil
H='native/hazards/'
C={}  # number: (what, [(file, old, new)], what follows)
def ch(k,what,*p): C[k]=(what,p)
# --- code alone
ch('C1','z of a negative value: a tie at a half is not treated apart, goes down',(H+'zscore.ml','if a < 0Z && not (r * r = n && n * z.bottom = q) then r + 1Z else r','if a < 0Z then r + 1Z else r'))
ch('C2','root: strict test, one too small at a square',(H+'zscore.ml','if square m <= n then between n m high','if square m < n then between n m high'))
ch('C3','a sum of a map stops growing above 9*10^17 cm2',(H+'areas.ml','let v = if counts j s then v + c.area else v in','let v = if counts j s && v < 900_000_000_000_000_000 then v + c.area else v in'))
ch('C4','area in m2: a half goes down',(H+'areas.ml','v :: later -> near v 10_000 :: row_figures','v :: later -> near (if v < 1 then v else v - 1) 10_000 :: row_figures'))
ch('C5','watershed without pixels gets 0',(H+'areas.ml','if j = 15 then [] else gone :: no_figures','if j = 15 then [] else 0 :: no_figures'))
ch('C6','exactly 10^18 is refused',(H+'program.ml','if 1_000_000_000_000_000_000 < all then','if 1_000_000_000_000_000_000 <= all then'))
ch('C7','a return ends a line',(H+'program.ml','if i < View.length s && character s i <> 10 then end_of','if i < View.length s && character s i <> 10 && character s i <> 13 then end_of'))
ch('C8','the last year of each watershed is not written',(H+'program.ml','  if r.t < r.of_last then Rows','  if r.t + 1 < r.of_last then Rows'))
ch('C9','a ready text is handed out for ever',(H+'program.ml','append_none t); Piece (t, { work = Nothing })','append_none t); Piece (t, { work = Ready t })'))
ch('C10','the last digit before the end of int: 5 is taken too',(H+'digits.ml','&& 4 < d) then','&& 5 < d) then'))
ch('C11','a word that is no number after good ones ends the line without a refusal',(H+'program.ml','if s.wrong then begin ghost_ (none s.back Digits.Wrong); None end','if s.wrong && (match s.back with [] -> true | _ -> false) then begin ghost_ (none s.back Digits.Wrong); None end'))
ch('C12','lines of a refused map are counted from the first pixel',(H+'program.ml','let r = sum s sheds last next 2 0 (ghost_ []) Tree.Leaf in','let r = sum s sheds last next 1 0 (ghost_ []) Tree.Leaf in'))
ch('C13','pixels of watershed 1,000,000 are left out',(H+'areas.ml','  if k = 0 then begin ghost_ (all_stay','  if k = 0 || k = 1_000_000 then begin ghost_ (all_stay'))
ch('C14','the shared division: a half goes down, held by a trusted step in native/library',
 ('native/library/rounding.ml','let (divide @ total)','external sure : (u : unit) -> {v : unit | false} @@ total = "%identity"\n\nlet (divide @ total)'),
 ('native/library/rounding.ml','let q = if r + r >= d then q + 1 else if r + r < -d then q - 1 else q in\n    ghost_ (rounds_def','let q = if r + r > d then q + 1 else if r + r < -d then q - 1 else q in\n    ghost_ (sure (); rounds_def'))
R=H+'run.ml'
ch('C15','run.ml writes CR LF at the end of a line',(R,'List.iter (fun v -> output_char ch (Char.chr v)) t','List.iter (fun v -> if v = 10 then output_string ch "\\r\\n" else output_char ch (Char.chr v)) t'))
ch('C16','run.ml opens and empties OUT before it has read IN',(R,'''let s = In_channel.with_open_bin file In_channel.input_all in
      let ch = open_out_bin out in''','''let input = open_in_bin file in
      let ch = open_out_bin out in
      let s = In_channel.input_all input in'''))
ch('C17','run.ml asks for the length of IN first: a pipe cannot be read',(R,'In_channel.with_open_bin file In_channel.input_all','(let input = open_in_bin file in really_input_string input (in_channel_length input))'))
ch('C18','run.ml stops after 3,000,000 pieces',(R,'let rec go (p :','let left = ref 3_000_000 in\n  let rec go (p :'),(R,'| Program.Done -> ()\n    | Program.Piece (t, later) -> List.iter','| Program.Done -> ()\n    | Program.Piece (t, later) -> decr left; if !left >= 0 then List.iter'),(R,'(Char.chr v)) t; go later in','(Char.chr v)) t; if !left > 0 then go later in'))
ch('C19','run.ml says done before the file is closed',(R,'s ch; close_out ch;\n      print_endline "done"; close_out stdout','s ch;\n      print_endline "done"; close_out ch; close_out stdout'))
ch('C20','run.ml: the loop needs stack for each piece',(R,'| Program.Done -> ()\n','| Program.Done -> 0\n'),(R,'(Char.chr v)) t; go later in\n  go (Program.first command s)','(Char.chr v)) t; 1 + go later in\n  ignore (go (Program.first command s))'))
# --- definition and code
S=H+'spec.ml'
ch('D1','z below 0: a half goes away from 0',
 (H+'zscore.ml','  signed (2Z * of_int k - 1Z) * z.bottom <= v && v < signed (2Z * of_int k + 1Z) * z.bottom','  if v < 0Z then signed (2Z * of_int k - 1Z) * z.bottom < v && v <= signed (2Z * of_int k + 1Z) * z.bottom else signed (2Z * of_int k - 1Z) * z.bottom <= v && v < signed (2Z * of_int k + 1Z) * z.bottom'),
 (H+'zscore.ml','let c = if a < 0Z && not (r * r = n && n * z.bottom = q) then r + 1Z else r in\n    let k = if a < 0Z then ~- (c / 2Z)','let c = r + 1Z in\n    let k = if a < 0Z then ~- (c / 2Z)'),
 (H+'zscore.ml','''          squares c far;
          (if c = r then larger z.bottom n (far * far) else larger z.bottom (n + 1Z) (far * far));
          if close < 0Z then begin not_negative close; larger z.bottom 0Z (close * close) end
          else if c = r then begin squares_grow close r; strictly z.bottom (close * close) n end
          else begin
            squares close r; larger z.bottom (close * close) (r * r);
            if r * r < n then strictly z.bottom (r * r) n else ()
          end''','''          squares c far; larger z.bottom (n + 1Z) (far * far);
          if close < 0Z then begin not_negative close; larger z.bottom 0Z (close * close) end
          else begin squares close r; larger z.bottom (close * close) n end'''))
ch('D2','way 1: an index equal to edge is an event',(S,'if p.way = 1 then (if p.edge < x then 1 else 2)','if p.way = 1 then (if p.edge <= x then 1 else 2)'))
ch('D3','way 3: edge 0 is accepted',(S,'else if way = 3 then 1 <= edge','else if way = 3 then 0 <= edge'))
ch('D4','a gap is filled from trees after end',(S,'let late = if t + p.reach < p.last then t + p.reach else p.last in','let late = if t + p.reach < p.years then t + p.reach else p.years in'))
ch('D5','latest 0: when end is no forest, the period may end a year before',(S,'let e = if p.latest = 0 then p.last else last_forest f p.last in\n  if','let e = if p.latest = 0 then (if year f p.last = 1 then p.last else p.last - 1) else last_forest f p.last in\n  if'))
ch('D6','the baseline ends with end',(S,'{ c = base_count p k r p.years; s = base_sum p k r p.years }','{ c = base_count p k r p.last; s = base_sum p k r p.last }'))
ch('D7','a baseline needs more than least years',(S,'not (b.c < p.least || b.s = 0)','not (b.c <= p.least || b.s = 0)'))
ch('D8','a missing next year does not matter for the state',(S,' || year p.green t = gone || year p.green (t + 1) = gone then 3',' || year p.green t = gone then 3'))
ch('D9','resistance: a change counts from 1 / c millionths on',(S,'near (1000 * b.s) (larger (size d) b.c) in','near (1000 * b.s) (larger (size d) 1) in'))
ch('D10','resistance class: exactly 105% is class 3',(S,'else if v < b.s then 2 else if 100 * v < 105 * b.s then 3 else 4\n','else if v < b.s then 2 else if 100 * v <= 105 * b.s then 3 else 4\n'))
ch('D11','resilience has the sign of the first year',(S,'if sign u = 1 then r else - r','if sign d = 1 then r else - r'))
ch('D12','resilience class: h = g is class 2',(S,'(if h <= g then 1 else 2)','(if h < g then 1 else 2)'))
ch('D13','mean resilience class over all events',(S,'near (returns l) (losses l)','near (returns l) (events l)'))
ch('D14','balance: missing PET counts as 0',(H+'small_spec.ml','(if r = gone || e = gone then gone else r - e)','(if r = gone then gone else if e = gone then r else r - e)'))
ch('D15','fire figures: with blank 0 the days are divided by the years with FRP',
 (H+'small_spec.ml','largest f.power; mean f.blank f.n_power 1000 f.days]','largest f.power; (if f.blank = 0 && present f.power <> 0 && present f.days <> 0 then near (1000 * total f.days) (present f.power) else mean f.blank f.n_power 1000 f.days)]'))
ch('D16','areas in m2: a half goes down, in definition and code',(H+'areas_spec.ml','Some a -> near a 10_000 |','Some a -> near (if a < 1 then a else a - 1) 10_000 |'),(H+'areas.ml','v :: later -> near v 10_000 :: row_figures','v :: later -> near (if v < 1 then v else v - 1) 10_000 :: row_figures'))
ch('D17','latest and always are read in the other order, also in pixel_words',(H+'questions.ml','reach :: fill :: latest :: always :: least :: rest','reach :: fill :: always :: latest :: least :: rest'),(H+'told_numbers.ml','p.fill :: p.latest :: p.always :: p.least\n','p.fill :: p.always :: p.latest :: p.least\n'))
ch('D18','the first list of a balance is PET, also in words_of',(H+'questions.ml','Some (n_rain, rain, n_pet, pet) -> Some (Water','Some (n_pet, pet, n_rain, rain) -> Some (Water'),
 (H+'told_numbers.ml','listed w.n_rain w.rain (listed w.n_pet w.pet [])','listed w.n_pet w.pet (listed w.n_rain w.rain [])'),(H+'told_numbers.ml','two_back w.rain w.n_rain w.pet w.n_pet','two_back w.pet w.n_pet w.rain w.n_rain'))
ch('D19','a map names another last year (23) before a wrong watershed or area',(H+'areas_spec.ml','''       if shed < 0 || sheds < shed then Wrong 21
       else if area < 1 || 100_000_000_000 < area then Wrong 22
       else if n <> last then Wrong 23''','''       if n <> last then Wrong 23
       else if shed < 0 || sheds < shed then Wrong 21
       else if area < 1 || 100_000_000_000 < area then Wrong 22'''))
ch('D20','a tab stands between two numbers of an answer',(H+'questions.ml','| _ -> 32 :: joined later)','| _ -> 9 :: joined later)'),(H+'program.ml','Digits.write (Bigint.of_int v) (32 :: rest))','Digits.write (Bigint.of_int v) (9 :: rest))'))
def apply(root,k):
    kept={}
    for f,old,new in C[k][1]:
        p=root/f
        kept.setdefault(p,p.read_text()); t=p.read_text(); assert t.count(old)==1,(k,f,t.count(old),old); p.write_text(t.replace(old,new))
    return kept
if __name__=='__main__':
    root=pathlib.Path(sys.argv[1]).resolve(); here=pathlib.Path(__file__).resolve().parent
    ks=list(C) if sys.argv[2]=='all' else sys.argv[2:]
    if ks==['check']:
        for k in C:
            for p,t in apply(root,k).items(): p.write_text(t)
        print(len(C),'patches apply'); sys.exit()
    run=root/'native/build/hazards/run'
    for k in ks:
        kept=apply(root,k)
        try:
            run.unlink(missing_ok=True); t0=time.time()
            try:
                r=subprocess.run(['perl','-e','alarm 300; exec @ARGV',root/'native/hazards/build.sh'],capture_output=True,text=True,start_new_session=True); out=r.stdout+r.stderr; rc=r.returncode
            except Exception as e: out,rc=str(e),-1
            built=run.exists(); ref=None
            if built:
                shutil.copy(run,here/f'run-{k}'); a=subprocess.run([sys.executable,root/'native/hazards/against_reference.py','1','6000'],capture_output=True,text=True); ref=(a.returncode,(a.stdout+a.stderr)[-700:])
            row=dict(k=k,what=C[k][0],proofs_pass=built,test_rc=rc if built else None,seconds=round(time.time()-t0),out=out[-1500:] if built else out[:1500],reference=ref)
            with open(here/'results.jsonl','a') as f: f.write(json.dumps(row)+'\n')
            print(k,'ACCEPTED' if built else 'rejected',row['test_rc'],ref and ref[0],flush=True)
        finally:
            for p,t in kept.items(): p.write_text(t)
