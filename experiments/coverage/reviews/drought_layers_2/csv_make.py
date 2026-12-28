import csv,json,re
from changes import M,C
from witness import W,run,O
found=json.load(open(O+'/found.json')); W.update({int(k):v for k,v in found.items()})
stop={}
for l in open(O+'/run1.txt'):
    m=re.match(r'(\w) (\d+) (\w+) \| ?(.*)',l)
    if m: stop[m[1],int(m[2])]=(m[3],m[4])
stop['c',48]=('maps','File "maps.ml", line 27'); words={l.split()[0]:l for l in open(O+'/words_b.txt') if 'STOPS' in l and ' words ' in l}
ex={1:3,2:6,3:6,4:2,5:3,6:2,7:3,8:2,9:6,10:2,11:1,12:3,13:5,14:16,15:3,16:30,17:80,19:4}
RUN={57:'runner_test.py: 4 of 354 (examples and effects pass)',58:'examples.py: 2 lines; runner_test.py: 6 of 354',59:'NOTHING (examples, effects and 354 of 354 of runner_test pass)',60:'runner_test.py: 11 of 354 (examples and effects pass)'}
rows=[]; cut=lambda s:s if len(s)<400 else s[:400]+' ...'
def row(n,kind,desc,where,st,key):
    if n==60: a=('any question, OUT on a full disk','exit code 0 and "done"','exit code 3')
    else: l=W[n]; w=run(O+f'/w/{key}/dl',l) or run(O+f'/w/n{key}/dl',l); r=run(O+'/w/base/dl',l); assert w is not None and w!=r,(n,w,r); a=(cut(repr(l)[1:-1]),cut(w),cut(r))
    rows.append([n if kind!='b' else n+20,kind,desc+'; '+where,'yes' if st[0]=='ok' else 'no',st[1],*a])
F=lambda e:' '.join(sorted({x[0] for x in e}))
for n in M:
    f,t=stop['a',n]; row(n,'a',M[n][0],F(M[n][1]+M[n][2]),(f,'proof: '+t.split(' characters')[0].rstrip(',')),f'b{n}')
for n in M:
    f,t=stop['b',n]; st=('ok','words.ml line '+re.search(r'lines? (\d+)',words[f'b{n}'])[1]+('; contract, touched_centre' if n==6 else '')+('; with words.ml changed too: '+(f'examples.py, {ex[n]} lines' if n in ex else 'runner_test.py, 1 run (examples pass)'))) if f=='ok' else (f,'proof: '+t.split(' characters')[0].rstrip(','))
    row(n,'b',M[n][0],F(M[n][1]+M[n][2]+M[n][3]),st,f'b{n}')
for n in C:
    f,t=stop['c',n]; row(n,'code',C[n][0],F(C[n][1]),('ok',RUN[n]) if f=='ok' else (f,'proof: '+t.split(' characters')[0].rstrip(',')),f'c{n}')
with open(O+'/changes.csv','w',newline='') as f: w=csv.writer(f); w.writerow('number,kind,where,compiles,stopped_by,input,wrong_result,right_result'.split(',')); w.writerows(rows)
print(len(rows))
