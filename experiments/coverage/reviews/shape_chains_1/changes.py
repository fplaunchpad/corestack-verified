#!/usr/bin/env python3
"""changes.py COPY OUT [NAME ...]: applies each change to a copy of a finished build and says what refuses it. COPY has native/ with a finished native/build/shape_chains.
A = definition and code, B = second statement alone, C = definition, second statement, code and model.py alike. Run again on another copy when needed.
For each: which law file refuses, whether by a counterexample or because the solver gives up (then the file is put on trust and the rest goes on); whether words.ml
refuses; and for C, with words.ml left out, whether an example by hand or the second program sees it."""
import csv,os,pathlib,re,shutil,subprocess,sys
COPY,OUT=map(pathlib.Path,sys.argv[1:3]); COPY=COPY.resolve(); OUT=OUT.resolve(); N=COPY/'native'; S=N/'shape_chains'; G=pathlib.Path(os.environ.get('GOOD',N/'build/shape_chains')).resolve(); VOXC=str(N/'areas/voxc')
As,Ap,Vs,Vp,Rp,Mo='areas_spec','areas_plain','villages_spec','villages_plain','rule_plain','model.py'
X={}
def ch(name,said,*edits): X[name]=(said,edits)
# ---- A
ch('A1','a stored area of a watershed with drawn area 0 makes the column known',(As,'0Z < d.Area_spec.n || has_column l s | _','true || has_column l s | _'))
ch('A2','an area equal to the limit remains',(As,'f.Area_spec.n <= limit * f.Area_spec.d','f.Area_spec.n < limit * f.Area_spec.d'))
ch('A3','a half goes down',(As,'(2Z * f.Area_spec.n + f.Area_spec.d) / (2Z * f.Area_spec.d)','(2Z * f.Area_spec.n + f.Area_spec.d - 1Z) / (2Z * f.Area_spec.d)'))
ch('A4','the numbers that remain start at 0',(As,'remaining 1Z v (verdicts_out v)','remaining 0Z v (verdicts_out v)'),('areas_code','remaining 1Z v (verdicts_out v)','remaining 0Z v (verdicts_out v)'))
ch('A5','each: a stored area of 0 counts as missing',(As,'if source = 1Z then (if known then','if source = 1Z then (if (match stored with None -> false | Some s -> 0Z < s) then'))
ch('A6','a stored area out of range is let through with drawn',(As,'areas_in q.stored)','(q.source = 2Z || areas_in q.stored))'))
ch('A7','wells are always looked up with largest',(Vs,'let wells = all_found pick (','let wells = all_found 0 ('),('villages_code','quick_found pick (Site_code.held_of chosen)','quick_found 0 (Site_code.held_of chosen)'),('villages_code','else quick_found pick held (ghost_ regions) (ghost_ ()) q.wells','else quick_found 0 held (ghost_ regions) (ghost_ ()) q.wells'))
ch('A8','the centre of the village is that of all watersheds',(Vs,'centre_out (all_lands kept)','centre_out (all_lands lines)'),('villages_code','centre_out (all_lands kept)','centre_out (all_lands lines)'))
ch('A9','latitude in front of longitude in a centre',(Vs,'Some c.In_zones.Outline_spec.cx :: Some c.In_zones.Outline_spec.cy','Some c.In_zones.Outline_spec.cy :: Some c.In_zones.Outline_spec.cx'))
ch('A10','among: chosen and all change places',(Vs,'if q.among = 0Z then chosen else regions','if q.among = 1Z then chosen else regions'),('villages_code','Bigint.equal q.among 0Z','Bigint.equal q.among 1Z'))
ch('A11','the range of the settlements is not looked at',(Vs,'places_in q.homes && places_in q.wells','places_in q.wells'))
ch('A12','exactly 100,000,000 things are refused in section 2',(As,'lands_size q.lands <= 100_000_000Z','lands_size q.lands < 100_000_000Z'))
# ---- B
ch('B1','known also by a stored area without ground',(Ap,'(has_ground o && is_known v)','is_known v'))
ch('B2','a stored area equal to the limit remains',(Ap,'if q.least < v then','if q.least <= v then'))
ch('B3','the area may be missing for reason 4',(Ap,'1Z <= r && r <= 3Z','1Z <= r && r <= 4Z'))
ch('B4','anything may stand behind the last pair',(Ap,'| [] -> (match a with [] -> true | _ :: _ -> false)\n  | o :: l ->\n    (match s with [] -> false | v :: s ->\n      (match a','| [] -> true\n  | o :: l ->\n    (match s with [] -> false | v :: s ->\n      (match a'))
ch('B5','a number in front may be smaller than the place',(Ap,'Some n -> n = i)','Some n -> n <= i)'))
ch('B6','any watershed that can be given may be given',(Vp,' && Site_plain.no_better pick f l v 0',''))
ch('B7','the last settlement chooses nothing',(Vp,'if h <= 0Z then false','if h <= 1Z then false'))
ch('B8','the latitude of a centre is free',(Vp,'near_to o 1Z east && near_to o 2Z north','near_to o 1Z east && not (no_value north)'))
ch('B9','how many are chosen is free',(Vp,'None -> k = 0Z && village_told','None -> village_told'))
ch('B10','a well may be of all or of the chosen, turned round',(Vp,'if every then l else kept','if every then kept else l'))
ch('B11','a ring that runs clockwise counts for nothing',(Vp,'else 0Z - side_total axis r e','else 0Z'))
ch('B12','Size in front of Argument',(Rp,'if argument then 11Z else if size then 12Z','if size then 12Z else if argument then 11Z'))
# ---- C
ch('C1','an area equal to the limit remains',(As,'f.Area_spec.n <= limit * f.Area_spec.d','f.Area_spec.n < limit * f.Area_spec.d'),(Ap,'if q.least < v then','if q.least <= v then'),(Ap,'q.least * f.Area_spec.d < f.Area_spec.n','q.least * f.Area_spec.d <= f.Area_spec.n'),(Mo,'if a > least: left','if a >= least: left'),(Mo,'0 if a > least else 4','0 if a >= least else 4'))
ch('C2','a stored area without ground makes the column known',(As,'0Z < d.Area_spec.n || has_column l s | _','true || has_column l s | _'),(Ap,'(has_ground o && is_known v)','((match o with None -> false | Some _ -> true) && is_known v)'),(Mo,'any(d and s is not None','any(d is not None and s is not None'))
ch('C3','a drawn area is cut and not rounded',(As,'(2Z * f.Area_spec.n + f.Area_spec.d) / (2Z * f.Area_spec.d)','f.Area_spec.n / f.Area_spec.d'),(Ap,'is_nearest f.Area_spec.n f.Area_spec.d w)','(w * f.Area_spec.d <= f.Area_spec.n && f.Area_spec.n < w * f.Area_spec.d + f.Area_spec.d))'),(Mo,'nearest(a)]\n    return','math.floor(a)]\n    return'))
ch('C4','each: a stored area of 0 counts as missing',(As,'if source = 1Z then (if known then','if source = 1Z then (if (match stored with None -> false | Some s -> 0Z < s) then'),(Ap,'if q.source = 1Z then is_known v','if q.source = 1Z then (match v with None -> false | Some v -> 0Z < v)'),(Mo,'(d if s is None else s) if source == 1','(s or d) if source == 1'))
ch('C5','an area that shows as 0 is no area',(As,'if d.Area_spec.n = 0Z then { reason = 2Z','if 2Z * d.Area_spec.n < d.Area_spec.d then { reason = 2Z'),(Ap,'if f.Area_spec.n < 1Z then 2Z','if 2Z * f.Area_spec.n < f.Area_spec.d then 2Z'),(Mo,'if d == 0: out','if 2 * d < 1: out'))
ch('C6','wells are always looked up with largest, as if a side did not count for them',(Vs,'let wells = all_found pick (','let wells = all_found 0 ('),('villages_code','quick_found pick (Site_code.held_of chosen)','quick_found 0 (Site_code.held_of chosen)'),('villages_code','else quick_found pick held (ghost_ regions) (ghost_ ()) q.wells','else quick_found 0 held (ghost_ regions) (ghost_ ()) q.wells'),(Vp,'wells_told pick (if','wells_told 0 (if'),('villages_laws','(found_out (all_found pick (Region_spec.regions (if every','(found_out (all_found 0 (Region_spec.regions (if every'),('villages_laws','let w = found_out (all_found pick (Region_spec.regions m) wells) []','let w = found_out (all_found 0 (Region_spec.regions m) wells) []'),('villages_laws','n :: b -> wells_are pick m wells b','n :: b -> wells_are 0 m wells b'),
   (Mo,'for p in wells for x in found(p, r if among else some)','for p in wells for x in strict(p, r if among else some)'),(Mo,'    r = regions(lines); of_homes','    def strict(p, r):\n        if p is None: return [3, 0]\n        l = [n for n, o in r.items() if inside(p, o)]; return [1, min(l)] if l else [2, 0]\n    r = regions(lines); of_homes'))
ch('C7','no watershed is chosen: the centre is that of all',(Vs,'centre_out (all_lands kept)','centre_out (all_lands (match kept with [] -> lines | _ -> kept))'),('villages_code','centre_out (all_lands kept)','centre_out (all_lands (match kept with [] -> lines | _ -> kept))'),(Vp,'is_centre (lands_together kept)','is_centre (lands_together (match kept with [] -> l | _ -> kept))'),
   ('villages_laws','  centre_out (all_lands kept) (found','  centre_out (all_lands (match kept with [] -> l | _ -> kept)) (found'),('villages_laws','together_is kept; let m','together_is kept; together_is l; let m'),('villages_laws','let o = all_lands kept in centre_out_def o w;','let o = all_lands (match kept with [] -> l | _ -> kept) in centre_out_def o w;'),(Mo,'if n in chosen for p in o])','if n in chosen or not chosen for p in o])'))
ch('C8','a centre that is no position is not given',(Vs,'if s.In_zones.Outline_spec.a <= 0Z then','if s.In_zones.Outline_spec.a <= 0Z || not (in_ (-540_000_000_000_000_000Z * s.In_zones.Outline_spec.a) s.In_zones.Outline_spec.mx (540_000_000_000_000_000Z * s.In_zones.Outline_spec.a)) then'),
   (Vp,'if land_total 0Z o < 1Z then','if land_total 0Z o < 1Z || outside (-540_000_000_000_000_000Z * land_total 0Z o) (land_total 1Z o) (540_000_000_000_000_000Z * land_total 0Z o) then'),
   ('centre_laws','if land_total 0Z o < 1Z then () else','let sx = In_zones.Outline_spec.of_outline (land_back o) in land_is 1Z o; sum_of_def 1Z sx; Land_laws.range_is (-540_000_000_000_000_000Z * land_total 0Z o) (land_total 1Z o) (540_000_000_000_000_000Z * land_total 0Z o); if land_total 0Z o < 1Z then () else'),(Mo,'if A <= 0 else','if A <= 0 or abs(X) > 540 * DEGREE * A else'))
ch('C9','Range in front of Size',(As,'else if not (many q.lands <=','else if not (lands_in q.lands && areas_in q.stored) then 13Z else if not (many q.lands <='),(Vs,'else if not (many q.sheds <=','else if not (sheds_in q.sheds && places_in q.homes && places_in q.wells) then 13Z else if not (many q.sheds <='),(Rp,'if size then 12Z else if range then 13Z','if range then 13Z else if size then 12Z'),
   ('areas_laws','if too_many q then 12Z else if out_of_range q then 13Z','if out_of_range q then 13Z else if too_many q then 12Z'),('villages_laws','if much q then 12Z else if out_of_reach q then 13Z','if out_of_reach q then 13Z else if much q then 12Z'),(Mo,"some = [o for o in lands if o is not None]; refuse(SIZE","some = [o for o in lands if o is not None]; refuse(RANGE, any(map(far, some)) or any(s is not None and not 0 <= s <= 10 ** 17 for s in stored)); refuse(SIZE"))
ch('C10','settlements behind the 1,000th choose no watershed',(Vs,'let kept = chosen_lines (numbers_found homes)','let kept = chosen_lines (numbers_found (first_ 1000Z homes))'),(Vs,'let[@def] line_number','let[@def] rec first_ (k : t) (l : found list) : found list = match l with [] -> [] | f :: r -> if k <= 0Z then [] else f :: first_ (k - 1Z) r\nlet[@def] line_number'),
   ('villages_code','let kept = quick_chosen (numbers_seen homes)','let kept = quick_chosen (numbers_seen (first_ 1000Z homes))'),(Vp,'lines_kept (how_many_places q.homes) all l','lines_kept (if 1000Z < how_many_places q.homes then 1000Z else how_many_places q.homes) all l'),(Mo,'chosen = {n for s, n in of_homes if','chosen = {n for s, n in of_homes[:1000] if'))
ch('C11','column: a stored area of 0 makes no column',(As,'(match d, v with Some d, Some _ -> 0Z < d.Area_spec.n || has_column','(match d, v with Some d, Some x -> (0Z < d.Area_spec.n && 0Z < x) || has_column'),(Ap,'(has_ground o && is_known v)','(has_ground o && (match v with None -> false | Some v -> 0Z < v))'),(Mo,'any(d and s is not None','any(d and s'))
ch('C12','no watershed is chosen: a well is looked up among all',(Vs,'if q.among = 0Z then chosen else regions','if q.among = 0Z && 0Z < many chosen then chosen else regions'),('villages_code','if Bigint.equal q.among 0Z then','if Bigint.equal q.among 0Z && Bigint.(<) 0Z (Land_spec.many chosen) then'),(Vp,'(if every then l else kept)','(if every || (match kept with [] -> true | _ -> false) then l else kept)'),
   ('villages_laws','(Region_spec.regions (if every then l else kept))','(Region_spec.regions (if every || (match kept with [] -> true | _ -> false) then l else kept))'),('villages_laws','let m = (if every then l else kept)','let m = (if every || (match kept with [] -> true | _ -> false) then l else kept)'),(Mo,'r if among else some)','r if among or not some else some)'))
ch('C13','a watershed behind the 1,000th is not looked at for the column',(As,'(has_column d q.stored)','(has_column (top 1000Z d) q.stored)'),(As,'(* {1 The steps} *)','let[@def] rec top (k : t) (l : Area_spec.fraction option list) : Area_spec.fraction option list = match l with [] -> [] | d :: r -> if k <= 0Z then [] else d :: top (k - 1Z) r'),
   ('areas_code','(has_column d q.stored)','(has_column (top 1000Z d) q.stored)'),(Ap,'then some_column q.lands q.stored','then some_column (upto 1000Z q.lands) q.stored'),(Ap,'(* The stored area counts, known','let[@def] rec upto (k : t) (l : outline option list) : outline option list = match l with [] -> [] | o :: r -> if k <= 0Z then [] else o :: upto (k - 1Z) r\n(* The stored area counts, known'),(Mo,'zip(drawn, stored)); left','zip(drawn[:1000], stored)); left'))
order=(S/'order.txt').read_text().split(); cap=lambda s:s[0].upper()+s[1:]
name=lambda e:'i'+e.split(':')[0][1:]+'__'+cap(e.split('/')[-1]) if ':' in e else e.split('/')[-1]
def flags(e): return ['-w','-49','-no-alias-deps','-open',e.split(':')[0],'-o',name(e)+'.cmx'] if ':' in e else []
def calm():
    import time
    while os.getloadavg()[0]>=11: time.sleep(15)
def comp(d,f,extra=(),trust=False):
    try: r=subprocess.run(['perl','-e','alarm 400; exec @ARGV',VOXC,'-O3','-w','+228-222-226','-warn-error','+228',*(['-smt-assume-verified'] if trust else []),*extra,'-c',f],cwd=d,capture_output=True,text=True,timeout=500)
    except subprocess.TimeoutExpired: return 1,'timed out'
    return r.returncode,r.stdout+r.stderr
SOFT=re.compile('Alarm|returned unknown|canceled|resource limit|timed out')
def one(k):
    calm()
    said,edits=X[k]; d=OUT/k; shutil.rmtree(d,ignore_errors=True); shutil.copytree(G,d); (d/'src').mkdir(); 
    for p in S.glob('*.py'): shutil.copy(p,d/'src')
    first=len(order)
    for f,a,b in edits:
        p=d/'src'/f if f.endswith('.py') else d/(f+'.ml'); t=p.read_text(); assert t.count(a)>=1,(k,f,a); p.write_text(t.replace(a,b))
        if not f.endswith('.py'): first=min(first,order.index(f))
    refused=[]; ok=True
    for e in order[first:]:
        if 'vox/' in e: continue
        f=name(e)+'.ml'; rc,o=comp(d,f,flags(e))
        if rc:
            soft=bool(SOFT.search(o)); m=[l for l in o.splitlines() if 'rror' in l]; kind='gives up' if soft else 'counterexample' if re.search('ounter|model|refuted|falsif|not (?:be )?(?:proved|valid)|sat\\b',o) else 'other'
            (d/('log_'+name(e))).write_text(o); refused.append(f'{name(e)}: {kind}'); rc,o2=comp(d,f,flags(e),True)
            if rc: ok=False; refused.append(f'{name(e)}: no program'); (d/('log2_'+name(e))).write_text(o2); break
    words=hand=ref='-'
    if ok:
        for w in ('contract.ml','words.ml','older.ml','premises.ml'):
            rc,o=comp(d,w)
            if rc: (d/('log_'+w)).write_text(o); refused.append(w+(' (gives up)' if SOFT.search(o) else ''))
        cmx=['in_places.cmx','in_shapes.cmx','in_zones.cmx']+[name(e)+'.cmx' for e in order[:order.index('watershed_texts/text_laws')]]
        r=subprocess.run(['perl','-e','alarm 200; exec @ARGV',VOXC,'-O3',*cmx,'run.ml','-o','shape_chains'],cwd=d,capture_output=True,text=True)
        if r.returncode: refused.append('link '+r.stderr[-200:])
        else:
            r=subprocess.run(['perl','-e','alarm 200; exec @ARGV',sys.executable,'-I','-B',d/'src/examples.py',d],capture_output=True,text=True); (d/'log_examples').write_text(r.stdout+r.stderr)
            t=subprocess.run(['perl','-e','alarm 200; exec @ARGV',sys.executable,'-c',f'''
import sys; sys.path.insert(0,{str(d/"src")!r}); import examples as E,pathlib,tempfile
l=list(E.by_hand())
with tempfile.TemporaryDirectory() as t: g=E.answers({str(d)!r},[q for _,_,q,_ in l],pathlib.Path(t))
b=[n for (_,n,q,w),a in zip(l,g) if E.text(w)!=a]; print(len(b),"; ".join(b[:3]))'''],capture_output=True,text=True); hand=t.stdout.strip() or t.stderr[-300:]
            r=subprocess.run(['perl','-e','alarm 200; exec @ARGV',sys.executable,'-B',S/'against_reference.py','4','50'],env={**os.environ,'CHAINS':str(d)},capture_output=True,text=True); ref=(r.stdout.strip().splitlines() or [r.stderr[-200:]])[-1]
            r=subprocess.run(['perl','-e','alarm 200; exec @ARGV',sys.executable,'-B',S/'against_reference.py','11','1500'],env={**os.environ,'CHAINS':str(d)},capture_output=True,text=True); ref+=' | '+(r.stdout.strip().splitlines() or [r.stderr[-200:]])[-1]
            shutil.copy(d/'shape_chains',OUT/f'prog_{k}')
    keep=[*d.glob('log*')]; (OUT/'logs').mkdir(exist_ok=True)
    for l in keep: shutil.copy(l,OUT/'logs'/f'{k}_{l.name}')
    shutil.rmtree(d); return [k,said,'yes' if not refused else 'no','; '.join(refused),hand,ref]
if __name__=='__main__':
    OUT.mkdir(exist_ok=True)
    for k in sys.argv[3:] or X:
        r=one(k); print(r,flush=True)
        with open(OUT/f'result_{k}.csv','w') as f: csv.writer(f).writerow(r)
