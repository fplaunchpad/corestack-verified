#!/usr/bin/env python3
"""Reviewer's changes. changes.py BASE WORK [number ...] : BASE is a folder with native/ (tracked files of the tag) and .tools; each change is made on a fresh copy in WORK."""
import os,re,shutil,subprocess,sys,pathlib,time
P='common_plain window_plain figure_plain class_plain month_plain value_plain gap_plain'.split()
W,F,K,Mo,V,G='window_spec figure_spec class_spec month_spec value_spec gap_spec'.split()
def code(*e): return ('code',e)
def both(*e): return ('both',e)
C={
1:code((F,'if p = 100Z then { over_ = number_in s k; under = 1Z } else','if p = 100Z then { over_ = number_in s (k + 1Z); under = 1Z } else')),
2:code((F,'double < 2Z * v','double <= 2Z * v')),
3:code((F,'if n <= 1Z then v else number_in rest (n - 1Z)','if n < 1Z then v else number_in rest (n - 1Z)')),
4:code((F,"else if not (all_within (-1_000_000_000Z)","else if (match q.above with Gone _ -> false | _ -> true) && not (all_within (-1_000_000_000Z)")),
5:code((F,'if k * p mod 100Z = 0Z then','if k * p mod 100Z = 0Z && k < 65Z then')),
6:code(('index','if q.what = 4Z then Sorting.quick_order l else []','if q.what = 4Z then l else []')),
7:code(('sorting','if v <= w then begin ghost_','if w <= v then begin ghost_')),
8:code((K,'(x.at = y.at && y.class_ < x.class_)','(x.at = y.at && x.class_ < y.class_)')),
9:code((K,'tally (l : vote list) (c : t) : tally list = if 255Z < c','tally (l : vote list) (c : t) : tally list = if 254Z < c')),
10:code((K,'if is_among x.class_ lead then (match','if true then (match')),
11:code((V,'(-1Z) 1_000_000_000Z)','(-1Z) 700_000_000Z)')),
12:code((V,'if s <= middle * middle then','if s < middle * middle then')),
13:code((V,'if p < 0Z || q < 0Z then None','if p < 0Z || p + q < 0Z then None')),
14:code((W,'- ((y - 1Z) / 100Z - 19Z) + ((y - 1Z) / 400Z - 4Z)','- 0Z')),
15:code((W,'if s.how = 2Z && s.last < stop then later','if s.how = 2Z && s.last <= stop then later')),
16:code((W,'84_005Z < s.first + (begun s - 1Z) * s.step + s.length','84_005Z < s.last + s.length')),
17:code((Mo,'larger 0Z (smaller (x.first_ + x.span) w.behind - larger x.first_ w.from)','larger 0Z (smaller (x.first_ + x.span) w.behind - larger x.first_ w.from + (if w.behind <= w.from then 1Z else 0Z))')),
18:code((Mo,'v * c * (840Z / x.span)','v * (840Z * c / x.span / 7Z * 7Z)')),
19:code((G,'if low <= p.on && p.on < day then (match more with None -> Some p | Some r -> if p.on < r.on then more else Some p) else more','if low < p.on && p.on < day then (match more with None -> Some p | Some r -> if p.on < r.on then more else Some p) else more')),
20:code((G,'q.marked = 1Z && d.mark < q.least_','q.marked = 1Z && d.mark <= q.least_')),
# definition, second statement, laws and equations alike
21:both((F,'if not (images <= 10_000Z) then 13Z','if not (images <= 10_000Z) && (match q.above with Gone _ -> false | Free | Above _ -> true) then 13Z'),('figure_plain figure_laws','10_001Z <= number_at l 11Z }','10_001Z <= number_at l 11Z && not (is_mark l 4Z) }'),('figure_laws','let q = r.asked in reads_def l r; let w = words_from l 12Z in figure_refusal_def','let q = r.asked in reads_def l r; same_bar_def { free = number_at l 3Z = 0Z; twice = number_at l 4Z } q.above; let w = words_from l 12Z in figure_refusal_def')),
22:both((F,'if q.what = 4Z && not (from_to 0Z q.p 100Z)','if q.what = 4Z && images <> 0Z && not (from_to 0Z q.p 100Z)'),('figure_plain figure_laws','number_at l 1Z = 4Z && outside 0Z (number_at l 2Z) 100Z','number_at l 1Z = 4Z && number_at l 11Z <> 0Z && outside 0Z (number_at l 2Z) 100Z')),
23:both((F,'not (all_within (-1_000_000_000Z) 1_000_000_000Z known && is_limit q.above)','not ((all_within (-1_000_000_000Z) 1_000_000_000Z known || (match q.above with Gone _ -> true | Free | Above _ -> false)) && is_limit q.above)'),('figure_plain','some_outside (words_from l 12Z) (-1_000_000_000Z) 1_000_000_000Z','(some_outside (words_from l 12Z) (-1_000_000_000Z) 1_000_000_000Z && not (is_mark l 4Z))'),('figure_laws','holds_ = some_outside w (-1_000_000_000Z) 1_000_000_000Z','holds_ = (some_outside w (-1_000_000_000Z) 1_000_000_000Z && not (is_mark l 4Z))'),('figure_laws','let q = r.asked in reads_def l r; let w = words_from l 12Z in figure_refusal_def','let q = r.asked in reads_def l r; same_bar_def { free = number_at l 3Z = 0Z; twice = number_at l 4Z } q.above; let w = words_from l 12Z in figure_refusal_def')),
24:both((W,'else if not (n <= 100_000Z) then refuse 13Z','else if not (n <= 100_000Z) && from < behind then refuse 13Z'),('window_plain rule_laws window_laws','100_001Z <= number_at l 4Z }','100_001Z <= number_at l 4Z && number_at l 1Z < number_at l 2Z }')),
25:both((K,'else if not (n <= 100_000Z) then refuse 13Z','else if not (n <= 100_000Z) && tie = 0Z then refuse 13Z'),('class_plain','100_001Z <= number_at l 5Z','100_001Z <= number_at l 5Z && number_at l 4Z = 0Z'),('class_laws','100_001Z <= number_at l 5Z','100_001Z <= number_at l 5Z && number_at l 4Z = 0Z')),
26:both((Mo,'not (sums_many l <= 1_000Z)','not (sums_many l <= 1_000Z) && q.by = 1Z'),('month_plain month_laws','1_001Z <= number_at l 9Z','1_001Z <= number_at l 9Z && number_at l 4Z = 1Z')),
27:both((G,'if not (from_to 1Z (dates_many l) 1_000Z) then 13Z','if not (from_to 1Z (dates_many l) 1_000Z) && (dates_many l = 0Z || q.method_ = 1Z) then 13Z'),('gap_plain','outside 1Z (v 8Z) 1_000Z','outside 1Z (v 8Z) 1_000Z && (v 8Z = 0Z || v 1Z = 1Z)'),('gap_laws','outside 1Z (number_at l 8Z) 1_000Z','outside 1Z (number_at l 8Z) 1_000Z && (number_at l 8Z = 0Z || number_at l 1Z = 1Z)')),
28:both(('figure_laws','is_factor_def q.a; is_factor_def q.b; from_to_def 1Z q.a 100_000Z; from_to_def 1Z q.b 100_000Z; odd_scale_def l 9Z; figure_checks_def l;','is_factor_def q.a; is_factor_def q.b; from_to_def 1Z q.a 100_000Z; from_to_def 1Z q.b 100_000Z; odd_scale_def l 9Z; figure_checks_def l; (match q.above with Free -> () | Above _ -> () | Gone _ -> ());'),(F,'all_within (-1_000_000_000Z) 1_000_000_000Z known','all_within (match q.above with Above _ -> (-3_000_000_000Z) | Free | Gone _ -> (-1_000_000_000Z)) 1_000_000_000Z known'),('figure_plain','(words_from l 12Z) (-1_000_000_000Z) 1','(words_from l 12Z) (if not (is_mark l 4Z) && number_at l 3Z <> 0Z then (-3_000_000_000Z) else (-1_000_000_000Z)) 1'),('figure_laws','some_outside w (-1_000_000_000Z) 1','some_outside w (if not (is_mark l 4Z) && number_at l 3Z <> 0Z then (-3_000_000_000Z) else (-1_000_000_000Z)) 1'),('figure_laws','within_is w (-1_000_000_000Z) 1_000_000_000Z;','within_is w (-1_000_000_000Z) 1_000_000_000Z; within_is w (-3_000_000_000Z) 1_000_000_000Z;'),('heart_laws','swap_same q.above (-1_000_000_000Z) 1_000_000_000Z l i;','swap_same q.above (-1_000_000_000Z) 1_000_000_000Z l i; swap_same q.above (-3_000_000_000Z) 1_000_000_000Z l i;'),('figure_laws','let q = r.asked in reads_def l r; let w = words_from l 12Z in figure_refusal_def','let q = r.asked in reads_def l r; same_bar_def { free = number_at l 3Z = 0Z; twice = number_at l 4Z } q.above; let w = words_from l 12Z in figure_refusal_def')),
29:both((W,'(t : t) : bool = from_to 0Z t 10_000_000_000_000Z','(t : t) : bool = from_to 0Z t 9_999_999_999_999Z'),('window_plain','outside 0Z time 10_000_000_000_000Z','outside 0Z time 9_999_999_999_999Z')),
30:both((F,'double < 2Z * v','double <= 2Z * v'),('figure_plain','x.twice < v + v','x.twice <= v + v')),
31:both((K,'(x.at = y.at && y.class_ < x.class_)','(x.at = y.at && x.class_ < y.class_)'),('class_plain','(at = time && d < c)','(at = time && c < d)')),
32:both((Mo,'840Z * (8Z * f.number_)','840Z * f.days'),('month_plain','if x.by_days then c else 8Z * n','if x.by_days then c else c')),
33:both((G,'if low <= p.on && p.on < high then p.v_','if low <= p.on && p.on <= high then p.v_'),(G,'if low <= p.on && p.on < high then 1Z','if low <= p.on && p.on <= high then 1Z'),('gap_plain','u - day < high','u - day <= high')),
34:both((W,'let[@def] is_in (zone : t) (w : window) (t : t) : bool = w.from * 86_400_000Z - zone * 60_000Z <= t && t < w.behind * 86_400_000Z - zone * 60_000Z','let[@def] is_in (zone : t) (w : window) (t : t) : bool = w.from * 86_400_000Z + zone * 60_000Z <= t && t < w.behind * 86_400_000Z + zone * 60_000Z'),('common_plain','(time + zone * 60_000Z)','(time - zone * 60_000Z)')),
35:both((V,'low <= v && v <= high then Some v','low <= v && v < high then Some v'),('value_plain','outside (number_at l 1Z) x (number_at l 2Z) in','outside (number_at l 1Z) x (number_at l 2Z - 1Z) in')),
36:both((V,'if p < 0Z || q < 0Z then None','if p < 0Z && q < 0Z then None'),('value_plain','p < 0Z || q < 0Z || (p','(p < 0Z && q < 0Z) || (p')),
37:both((G,'then nothing 5Z else { result = Some { over_ = r.v_','then nothing 4Z else { result = Some { over_ = r.v_'),('gap_plain','is_said v way number false 5Z 0Z else is_said v way number true 3Z','is_said v way number false 4Z 0Z else is_said v way number true 3Z')),
38:both((Mo,'by = 1Z && f.days < least','f.days < least'),('month_plain','x.by_days && c < number_at l 6Z','c < number_at l 6Z')),
39:both((W,'from_to (-720Z) z 840Z','from_to (-720Z) z 720Z'),('common_plain','841Z <= zone','721Z <= zone')),
40:both((F,'is_limit (x : limit) : bool = match x with Above v -> from_to (-2_000_000_000Z) v 2_000_000_000Z','is_limit (x : limit) : bool = match x with Above v -> from_to (-2_000_000_000Z) v 1_999_999_999Z'),('figure_plain figure_laws','(number_at l 4Z) 2_000_000_000Z','(number_at l 4Z) 1_999_999_999Z')),
}
def names(n):
    d={}
    for m in P+['../watershed_texts/plain']:
        for x in re.findall(r'^let\[@def[^\]]*\](?: rec)? (\w+)',(n/'images'/(m+'.ml')).read_text(),re.M): d.setdefault(x,m.split('/')[-1].capitalize())
    d.update(code='Common_plain',holds_='Common_plain'); return d
FIELD=dict(by_days='Month_plain',twice='Figure_plain',free='Figure_plain')
def worded(t,d):
    t=re.sub(r"(?<![\w.])([a-z_]\w*)\b",lambda m:(d[m[1]]+'.'+m[1]) if m[1] in d else m[1],t)
    return re.sub(r'\bx\.(\w+)',lambda m:f'x.{FIELD[m[1]]}.{m[1]}' if m[1] in FIELD else m[0],t)
def apply(n,k):
    kind,ed=C[k]; d=names(n)
    for files,a,b in ed:
        for f in files.split():
            p=n/'images'/(f+'.ml'); s=p.read_text(); assert a in s,(k,f,a); p.write_text(s.replace(a,b))
            if f in P:
                q=n/'images/build.sh'; s=q.read_text(); x,y=worded(a,d),worded(b,d); assert x in s,(k,'words',x); q.write_text(s.replace(x,y))
def run(base,work,k,full=True):
    t=pathlib.Path(work)/f'c{k}'; shutil.rmtree(t,ignore_errors=True); t.mkdir(parents=True); shutil.copytree(base/'native',t/'native',ignore=lambda d,l:['build'] if d==str(base/'native') else [],symlinks=True); os.symlink(os.readlink(base/'.tools'),t/'.tools')
    apply(t/'native',k)
    while os.getloadavg()[0]>11: time.sleep(10)
    if shutil.disk_usage(work).free<6e9: sys.exit('less than 6 GB free, stopped')
    r=subprocess.run([t/'native/images/build.sh'],capture_output=True,text=True); return t,r.returncode,(r.stdout+r.stderr).strip()
def no_room(o): return 'No space' in o or 'space left' in o
if __name__=='__main__':
    base,work=map(pathlib.Path,sys.argv[1:3]); ks=[int(x) for x in sys.argv[3:]] or list(C)
    for k in ks:
        try: t,rc,out=run(base,work,k)
        except AssertionError as e: print(k,'NOT APPLIED',e,flush=True); continue
        if no_room(out): sys.exit(f'{k}: no room on the disk, no result')
        built=(t/'native/build/images/images').exists(); shut=out.split('\n')
        print(k,C[k][0],'BUILD OK' if rc==0 else f'refused, program linked {built}','|',' / '.join(l[:170] for l in (shut[-3:] if rc==0 or built else [l for l in shut if 'File' in l or 'Error' in l or 'equation' in l][:3] or shut[-3:])),flush=True)
        if rc==0: shutil.copy2(t/'native/build/images/images',pathlib.Path(work)/f'program_{k}')
        shutil.rmtree(t)
