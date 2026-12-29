"""changes.py [NUMBER...]: my 36 changes. WT is a copy of the repository with a finished build. Kinds: A the definition, which is the code, or faster code alone; B the definition and the second
statement alike; C both and model.py alike (an equation of build.sh that says the changed text again holds by its definition, so none is asked)."""
import sys,os,re,subprocess,shutil,csv
S=os.path.dirname(os.path.abspath(__file__)); WT=os.environ.get('WT',S+'/copy'); SRC=WT+'/native/watershed_texts'; BUILD=WT+'/native/build/watershed_texts'; PY=os.environ['REPO']+'/.tools/venv/bin/python'
VOXC=[os.environ['VOX'],'-extension','refinement_types','-extension','small_numbers']
LIM=re.compile('canceled|returned unknown|resource limit|timed out')
R='rows_spec';RP='rows_plain'
C=[
# A
('A1','15',{R:[('later.many = many && v < later.value','later.many = many && later.value < v')]}),
('A2','15',{R:[('* 100_000_000Z <= crit *','* 100_000_000Z < crit *')]}),
('A3','15',{R:[('answered (why_pairs 0Z l) (5Z <= length v)','answered (why_pairs gaps l) (5Z <= length v)')]}),
('A4','308',{'seasons_spec':[('as_cell (total_of 0Z (single','as_cell (total_of 1Z (single')]}),
('A5','306',{'surface_spec':[('(mean 2Z) (put (mean 3Z)','(mean 1Z) (put (mean 3Z)')]}),
('A6','304',{'crops_spec':[('x_sum c.two + x_sum c.three','x_sum c.two + x_sum c.two')]}),
('A7','298',{'apart_spec':[('cells_behind (6Z * own - 5Z) l','cells_behind (6Z * own - 6Z) l')]}),
('A8','313',{'landform_spec':[('Some (used_pairs codes)','Some (count (pick 0Z 7Z w l))')]}),
('A9','316',{'risk_spec':[('ratios_of gaps (beside rabi whole)','ratio_of gaps (beside rabi whole)')]}),
('A10','311',{'stress_spec':[('num code = 4Z then missing 4Z','num code = 4Z then missing 5Z')]}),
('A11','all',{'writing':[('if n < 10 then 48 + r','if n <= 10 then 48 + r')]}),
('A12','all',{'scan':[('if c = 32 || c = 9 || c = 13 then','if c = 32 || c = 9 then')]}),
# B
('B1','312',{'weighted_spec':[('x = severe; y = known 3Z','x = severe; y = known 4Z')],'weighted_plain':[('+ 3Z * number_at l (p + 4Z)), 6Z)','+ 4Z * number_at l (p + 4Z)), 7Z)')]}),
('B2','300',{'advice_spec':[('judged 0Z 3Z limit 1Z e','judged 0Z 5Z limit 1Z e')],'advice_plain':[('number_at l 4Z < number_at l p','number_at l 4Z <= number_at l p'),('number_at l 5Z < number_at','number_at l 5Z <= number_at'),('number_at l 6Z < crops_share','number_at l 6Z <= crops_share')]}),
('B3','305',{'bodies_spec':[('Group_spec.hits 3Z least','Group_spec.hits 5Z least')],'bodies_plain':[('number_at l 4Z < number_at l p','number_at l 4Z <= number_at l p')]}),
('B4','307',{'ground_spec':[('mean = mean_of gaps changes','mean = mean_of 1Z changes')],'ground_plain':[('Figure (why, sum, many)','Figure (row_why l r 1Z, sum, many)')]}),
('E1','307',{'ground_spec':[('figure [ as_cell total; as_cell trend ]','figure [ as_cell trend; as_cell total ]')],'ground_plain':[('or_else (row_why l (changes l p) (number_at l 5Z)) (trend_reason l p)','or_else (trend_reason l p) (row_why l (changes l p) (number_at l 5Z))')]}),
('B5','304',{'crops_spec':[('1_000_000Z * e.top <= low * e.under','1_000_000Z * e.top < low * e.under')],'crops_plain':[('if v * number_at l 5Z < u then','if v * number_at l 5Z <= u then')]}),
('B6','306',{'surface_spec':[('0Z filled 1Z && is_from_to 0Z gaps 1Z) then refuse 11Z','0Z filled 1Z && is_from_to 0Z gaps 2Z) then refuse 11Z')],'surface_plain':[('bad_argument l 6Z 0Z 1Z','bad_argument l 6Z 0Z 2Z')]}),
('B7','308',{'seasons_spec':[('are_cells 0Z 100Z [ moderate; severe ]','are_cells 0Z 53Z [ moderate; severe ]')],'seasons_plain':[('some_bad l p (p + 4Z) 0Z 100Z','some_bad l p (p + 4Z) 0Z 53Z')]}),
('B8','311',{'stress_spec':[('missing 4Z else code','missing 1Z else code')],'stress_plain':[('number_at l 8Z = 1Z then 4Z else 0Z','number_at l 8Z = 1Z then 1Z else 0Z')]}),
('B9','313',{'landform_spec':[('if weigh = 1Z then beside','if weigh = 0Z then beside')],'landform_plain':[('if number_at l 5Z = 1Z then 8Z else -1Z','if number_at l 5Z = 0Z then 8Z else -1Z')]}),
('B10','316',{'risk_spec':[('is_from_to 1Z d 1_000Z','is_from_to 1Z d 999Z')],'risk_plain':[('1Z 1_000Z','1Z 999Z')]}),
('B11','298',{'apart_spec':[('is_from_to 0Z limit 1_000Z','is_from_to 0Z limit 999Z')],'apart_plain':[('bad_argument l 6Z 0Z 1_000Z','bad_argument l 6Z 0Z 999Z')]}),
('B12','15',{R:[('(5Z <= length v) (trend_sign crit (running','(4Z <= length v) (trend_sign crit (running'),('(5Z <= length v) (trend_sign crit v)','(4Z <= length v) (trend_sign crit v)')],RP:[('used_from l r 1Z <= 4Z','used_from l r 1Z <= 3Z')]}),
# C
('C1','305',{'bodies_spec':[('nearest (1_000_000Z * falling) k)','nearest (1_000_000Z * falling) (count trends))')],'bodies_plain':[('1_000_000Z * falling, told)','1_000_000Z * falling, w)')]},[('*falls[6:8]','*fig(falls[7], falls[7] or R(10**6*falls[4], len(sheds)))')]),
('C2','312',{'weighted_spec':[('figure [ moderate; severe ] true','figure [ severe; moderate ] true')],'weighted_plain':[('or_else (why l (p + 2Z)) (why l (p + 4Z)), flag','or_else (why l (p + 4Z)) (why l (p + 2Z)), flag')]},[("why = first(y[1:]); out","why = first([y[2],y[1]]); out")]),
('C3','304',{'crops_spec':[('let k = knowns l in let enough','let k = count l in let enough')],'crops_plain':[('number_at l 7Z * graded g <=','number_at l 7Z * number_at l 2Z <=')]},[("for v, e in zip((1, 2, 3), each) if e[8] == 1","for v, e in zip((1, 2, 3), each) if c*len(sheds) <= e[4]*d")]),
('C4','308',{'seasons_spec':[('[ kharif; rabi; zaid ]))','[ zaid; rabi; kharif ]))')],'seasons_plain':[('or_else (why l (p + 8Z)) (or_else (why l (p + 10Z)) (why l (p + 12Z)))','or_else (why l (p + 12Z)) (or_else (why l (p + 10Z)) (why l (p + 8Z)))')]},[('ones(y[4:])','ones(y[:3:-1])')]),
('C5','306',{'surface_spec':[('put (part 1Z) (put (part 2Z) (put (part 3Z)','put (part 1Z) (put (part 3Z) (put (part 2Z)')],'surface_plain':[('(all_in_year l y 2Z) :: share_item l (all_in_year l y 3Z)','(all_in_year l y 3Z) :: share_item l (all_in_year l y 2Z)')]},[('for i in range(3)])]','for i in (0, 2, 1)])]')]),
('C6','307',{'ground_spec':[('rounded 1Z g.total','rounded 1Z { top = g.total.top; under = 1Z; lack = g.state.why }')],'ground_plain':[('Figure (why, sum, 1Z) :: Figure (why, sum, many)','Figure (ground_reason l p, sum, 1Z) :: Figure (why, sum, many)')]},[('steps += [*cell(total), ','steps += [*fig(why, total[1]), ')]),
('C7','311',{'stress_spec':[('(judged unknown 2Z 0Z 1Z (exactly (rated unrated class_))) (judged unknown 1Z (-1Z) 1Z change)','(judged unknown 1Z (-1Z) 1Z change) (judged unknown 2Z 0Z 1Z (exactly (rated unrated class_)))')],'stress_plain':[('(number_at l 7Z) (is_not_safe l q) (is_sinking l p)','(number_at l 7Z) (is_sinking l p) (is_not_safe l q)'),('both_hold (is_not_safe l q) (is_sinking l p)','both_hold (is_sinking l p) (is_not_safe l q)')]},[('state(unknown, ((None, 4) if unrated','state(unknown, (exact(change), 1, (-1, 1)), ((None, 4) if unrated'),('c[1]), 2, (0, 1)), (exact(change), 1, (-1, 1))))','c[1]), 2, (0, 1))))')]),
('C8','313',{'landform_spec':[('column_fits 0Z 100Z 0Z 1Z 1Z 7Z','column_fits 0Z 99Z 0Z 1Z 1Z 7Z')],'landform_plain':[('(number_at l 2Z) 0Z 100Z ||','(number_at l 2Z) 0Z 99Z ||')]},[('313: ([WEEKS, AREA]','313: ([(0, 99), AREA]')]),
('C9','316',{'risk_spec':[('judged unknown 4Z c d ratio','judged unknown 6Z c d ratio')],'risk_plain':[('number_at l 8Z < number_at l 7Z * ratio_under','number_at l 8Z <= number_at l 7Z * ratio_under')]},[('(exact(part), 4, (c, d))','(exact(part), 6, (c, d))')]),
('C10','300',{'advice_spec':[('are_cells 0Z 1_000_000Z cells','are_cells 0Z 1_000_001Z cells')],'advice_plain':[('(amount l) 0Z 1_000_000Z','(amount l) 0Z 1_000_001Z')]},[('300: ([SHARE]*5','300: ([(0, 10**6+1)]*5')]),
('C11','298',{'apart_spec':[('mean_of gaps (beside','mean_of 1Z (beside')],'apart_plain':[('row_why l r (number_at l 7Z)','row_why l r 1Z')]},[('cell(row(2, gaps, 0, [(s[0][i], s[0][0])','cell(row(2, 1, 0, [(s[0][i], s[0][0])')]),
('C12','16',{'names_spec':[('c = 95Z || c = 9Z || c = 10Z || c = 13Z','c = 95Z || c = 9Z || c = 10Z || c = 13Z || c = 160Z')],'names_plain':[('c = 95Z || c = 9Z || c = 10Z || c = 13Z','c = 95Z || c = 9Z || c = 10Z || c = 13Z || c = 160Z')]},[("c in '-_\\t\\n\\r'","c in '-_\\t\\n\\r\\xa0'")]),
]
ORDER=[x.split('/')[-1] for x in open(SRC+'/order.txt').read().split()]
def deps():
    D={}
    for m in ORDER:
        p=SRC+'/'+m+'.ml'
        t=open(p).read() if os.path.exists(p) else ''
        D[m]={n for n in ORDER if n!=m and re.search(r'\b'+n[0].upper()+n[1:]+r'\b',t)}
    return D
D=deps()
def comp(d,f,trust=False):
    p=subprocess.run(VOXC+['-O3']+(['-smt-assume-verified','-w','-a'] if trust else ['-w','+228-222'])+['-c',f],cwd=d,capture_output=True,text=True,stdin=subprocess.DEVNULL); return p.returncode,p.stderr
def change(text,pairs,where):
    for a,b in pairs:
        n=text.count(a); assert n==1,(where,a,n); text=text.replace(a,b)
    return text
def run(c):
    num,entry,files=c[:3]; d=S+'/tmp/m_'+num; shutil.rmtree(d,ignore_errors=True); subprocess.run(['cp','-Rc',BUILD,d],check=True); note=[]
    changed=set()
    for f,p in files.items():
        if p: open(f'{d}/{f}.ml','w').write(change(open(f'{SRC}/{f}.ml').read(),p,num+' '+f)); changed.add(f)
    dirty=set()
    for m in ORDER:
        if m in changed or D[m]&dirty: dirty.add(m)
    names={'305':'bodies','312':'weighted','304':'crops','308':'seasons','306':'surface','307':'ground','311':'stress','313':'landform','316':'risk','300':'advice','298':'apart'}
    first=ORDER.index('text_laws'); limited=refused=False; link=num[0]!='A'
    for m in ORDER:
        if m not in dirty: continue
        early=ORDER.index(m)<first or m=='text_laws'
        if refused: break
        if m in('entry_plain','entry_laws','rule_plain','rule_laws','whole_laws','same_laws'): continue
        code,err=comp(d,m+'.ml')
        if code:
            at=err.find('Error'); lines=re.findall(r'lines? (\d+)',err[:at]); msg=' '.join(err[at:].split())[:170]
            if LIM.search(err): note.append(f'LIMIT {m}:{lines[-1:]}'); limited=True
            else: note.append(f'REFUSED {m}:{lines[-1:]} {msg}'); refused=num[0]=='A'
            if refused: break
            code,err=comp(d,m+'.ml',True)
            if code: note.append('trust fails '+m+' '+' '.join(err.split())[-200:]); break
    # The equations of the changed files of the second statement, as build.sh has them
    if not refused and num[0] in 'BC':
        w=open(BUILD+'/words.ml').read(); blocks=re.split(r'\n(?=let )',w); eq=[]
        for f in changed:
            if f.endswith('_plain'):
                M=f[0].upper()+f[1:]; eq+=[b for b in blocks[1:] if re.search(r': unit \| '+M+r'\.',b)]
        head=blocks[0]; 
        for i,b in enumerate(eq):
            open(f'{d}/eq.ml','w').write(head+'\n'+b+'\n'); code,err=comp(d,'eq.ml')
            if code: note.append(('EQUATION-LIMIT ' if LIM.search(err) else 'EQUATION ')+re.search(r'let (?:rec )?\((\w+)',b)[1])
        note.append(f'{len(eq)} equations')
    if not refused and 'trust fails' not in str(note):
        cmx=[]
        for m in ORDER:
            if m=='text_laws': break
            cmx.append(m+'.cmx')
        code,err=comp(d,'run.ml'); p=subprocess.run(VOXC+['-O3',*cmx,'run.ml','-o','prog'],cwd=d,capture_output=True,text=True,stdin=subprocess.DEVNULL)
        if p.returncode: note.append('no link '+p.stderr[-200:])
        else:
            t=d+'/tests'; os.mkdir(t); [shutil.copy(f'{SRC}/{f}.py',t) for f in('model','examples','entries')]
            env={**os.environ,'TMPDIR':S+'/tmp'}
            def ent():
                q=subprocess.run([PY,'-I','-B','-X',f'pycache_prefix={d}/none',t+'/entries.py',d+'/prog'],capture_output=True,text=True,env=env); o=(q.stdout+q.stderr); return q.returncode,o
            if num[0]!='C': code,o=ent(); note.append(f'entries.py with the old model: {"finds" if code else "SILENT"}')
            if num[0]=='C':
                if c[3]: open(t+'/model.py','w').write(change(open(SRC+'/model.py').read(),c[3],num+' model'))
                code,o=ent(); open(f'{S}/log_{num}.txt','w').write(o); note.append(f'entries.py with the changed model: {"finds" if code else "SILENT"} '+' '.join(o.split())[:260])
            q=subprocess.run([PY,'-B',S+'/compare.py',d+'/prog','600','7'],capture_output=True,text=True,env=env); note.append('mine: '+(q.stdout+q.stderr).strip().split('\n')[-1][-160:])
            os.makedirs(d+'/r/native/watershed_texts'); os.makedirs(d+'/r/native/build/watershed_texts'); shutil.copy(d+'/prog',d+'/r/native/build/watershed_texts/watershed_texts'); shutil.copy(SRC+'/against_entries.py',d+'/r/native/watershed_texts/')
            q=subprocess.run([PY,'-B',d+'/r/native/watershed_texts/against_entries.py','3','600',os.environ['REPO']+'/reference/report_texts'],capture_output=True,text=True,env=env); note.append('second program: '+(q.stdout+q.stderr).strip().split('\n')[-1][-120:])
    shutil.rmtree(d); print(num,entry,'|',' | '.join(note),flush=True)
if __name__=='__main__':
    os.makedirs(S+'/tmp',exist_ok=True)
    if sys.argv[1:]==['check']:
        for c in C:
            for f,p in c[2].items(): 
                try: change(open(f'{SRC}/{f}.ml').read(),p,c[0]+f)
                except AssertionError as e: print(e)
            for x in c[3:]:
                try: change(open(SRC+'/model.py').read(),x,c[0]+' model')
                except AssertionError as e: print(e)
    else:
        for c in C:
            if not sys.argv[1:] or c[0] in sys.argv[1:]: run(c)
