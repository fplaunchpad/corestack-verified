"""One-sided changes. muts.py COPY WORK [names]: each is compiled from its file on with the folder's own flags; the first message is kept."""
import sys,os,shutil,subprocess,re,pathlib,time
C=pathlib.Path(sys.argv[1]);W=pathlib.Path(sys.argv[2]);only=sys.argv[3:]
B=C/'native/build/image_chains';V=str(C/'native/areas/voxc');ST='-O3 -w +228-222-226 -warn-error +228'.split()
D={ # definition, which is the code
'd1':('values','image_spec','band_of s.stored_q k.for_q k.range) in','band_of s.stored_q k.for_p k.range) in'),
'd2':('values','image_spec','allowed = [ 0Z ] } :: tests_of m r','allowed = [ 0Z; 32_768Z ] } :: tests_of m r'),
'd3':('values','image_spec','d = two_to s.e }','d = two_to (if s.e = 149Z then 148Z else s.e) }'),
'd4':('values','image_spec','if low < 0Z then { Frac_spec.top = 0Z - top; low = 0Z - low }','if low < 0Z then { Frac_spec.top = top; low = 0Z - low }'),
'd5':('values','means_spec','low = s.low * many l }','low = s.low * (if many l = 10_000Z then 9_999Z else many l) }'),
'd6':('values','means_spec','if k mod 2Z = 1Z then { lower = number s (h + 1Z); upper = number s (h + 1Z) }','if k mod 2Z = 1Z then { lower = number s (h + 1Z); upper = number s (if k = 9_999Z then h else h + 1Z) }'),
'd7':('values','means_spec','let v = all_q l in let k = many u in let m = many v in','let v = all_q l in let k = many u in let m = many u in'),
'd8':('values','means_spec','(if v.top < 0Z then 0Z - v.top else v.top)','(if v.top < 0Z - v.low then 0Z - v.low else if v.top < 0Z then 0Z - v.top else v.top)'),
'd9':('cells','between_spec','h2 = valid_held c v.lower_right; h3 = valid_held c v.upper_left;','h2 = valid_held c v.upper_left; h3 = valid_held c v.lower_right;'),
'd10':('cells','between_spec','low = v.Forest_spec.low * s.long }','low = v.Forest_spec.low * (if c.by_days then s.long else 8Z) }'),
'd11':('dates','dated_spec','(Bigint.sub (Bigint.sub d a) 1Z) length','(Bigint.sub d a) length'),
'd12':('dates','dated_spec','Bigint.( < ) d (Window_spec.year_start (Bigint.add y 1Z))','Bigint.( <= ) d (Window_spec.year_start (Bigint.add y 1Z))'),
# the second statement says less or another thing, words.ml not looked at
's1':('values','plain_image','| _ -> false)\n\n','| _ -> false)\n\n',),
's2':('values','plain_means','&& is m (Plain_middle.size_of v)\n','&& (is m (Plain_middle.size_of v) || is m (Plain_middle.size_of u))\n'),
's3':('values','plain_means',"then is why 4Z && (if c.zeroed then is figure 0Z else is_gone figure)","then is why 4Z && (is figure 0Z || is_gone figure)"),
's4':('values','plain_means','let t_ = place_of_square l (k / 2Z + 1Z) in','let t_ = place_of_square l ((k + 1Z) / 2Z) in'),
's5':('values','plain_means','if low = high then is why 0Z && is figure low else','if low = high then is why 0Z && is figure low || is why 5Z && is_gone figure else'),
's6':('values','plain_image','then None else Some { Frac_spec.top; low }','then None else Some { Frac_spec.top = 2Z * top; low = 2Z * low }'),
's7':('values','plain_image','if s.n = None','x'),
's8':('cells','plain_between','is why reason && is number n && is days all\n','is why reason && is number n && (is days all || reason = 3Z)\n'),
's9':('cells','plain_between','if v.upper_right else','if v.upper_right else'),
's10':('cells','plain_between','k.counts <> 0Z && (match k.number with None -> true','1Z < k.counts && (match k.number with None -> true'),
's11':('dates','plain_dated','if Bigint.( <= ) d (Bigint.add at length)','if Bigint.( < ) d (Bigint.add at length)'),
's12':('dates','plain_dated','if is_number f (crop_year b t) then years_told','if is_number f (crop_year b t) || is_number f (Bigint.add (crop_year b t) 1Z) then years_told'),
}
D['s1']=('values','plain_image','not (Plain_values.bits_of_both v mask 0Z 16Z)','not (Plain_values.bits_of_both v mask 0Z 15Z)')
D['s9']=('cells','plain_between','if is_far_side then way else 1_000_000_000Z - way','if is_far_side then way else 999_999_999Z - way')
D['s7']=('values','plain_image','match v with None -> true | Some v -> not (Plain','match v with None -> mask <> 0Z | Some v -> not (Plain')
F={}
for p in('values','cells','dates'):F[p]=[m.split('/')[-1] for m in (C/f'native/image_chains/{p}/order.txt').read_text().split()]
own={p:{m for m in (C/f'native/image_chains/{p}/order.txt').read_text().split() if '/' not in m} for p in F}
def go(n):
    p,f,a,b=D[n];src=(C/f'native/image_chains/{p}/{f}.ml').read_text()
    if src.count(a)!=1:print(n,'PATCH',src.count(a));return
    d=W/n;shutil.rmtree(d,ignore_errors=True);shutil.copytree(B/p,d,symlinks=True)
    (d/f'{f}.ml').write_text(src.replace(a,b));o=F[p];i=o.index(f);t=time.time();log=[]
    for m in [f]+[x for x in o[i+1:]]+['contract','premises','words','letters']:
        q=d/f'{m}.ml'
        if not q.exists():continue
        z=[] if (m in own[p] or m in('contract','premises','words','letters')) else ['-smt-assume-verified']
        r=subprocess.run([V,*ST,*z,'-c',f'{m}.ml'],cwd=d,capture_output=True,text=True)
        if r.returncode:
            e=(r.stdout+r.stderr).strip();soft=re.search('unknown|cancel|resource limit|timed out',e)
            log.append(f'{m} '+('GAVE UP' if soft else 'refused')+': '+' / '.join(re.findall(r'line \d+|Error: .*',e))[:230])
            if not soft or m not in own[p]:
                break
            r=subprocess.run([V,*ST,'-smt-assume-verified','-c',f'{m}.ml'],cwd=d,capture_output=True,text=True)
            if r.returncode:log.append('TYPE '+r.stderr[-200:]);break
    print(n,p,f,round(time.time()-t),'s |','\n     '.join(log) or 'ACCEPTED',flush=True);shutil.rmtree(d)
for n in only or D:go(n)
