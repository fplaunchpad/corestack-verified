import csv,sys,re
sys.path.insert(0,sys.argv[1]+'/prog'); import changes
said={}
for f in 'abcd':
    for l in open(f'{sys.argv[1]}/mut/{f}.log'):
        m=re.match(r'(\d+) (code|both|all) .*? :: (.*)',l)
        if m: said[int(m[1])]=m[3]
luck={29,31,34,37}; same={31:29,34:29,37:29,35:33}
with open(sys.argv[1]+'/changes.csv','w') as f:
    w=csv.writer(f); w.writerow('number where compiles wrong_result same_cause_as kind_in_your_words refused_by what'.split())
    for n in sorted(changes.C):
        s=said[n]; parts=[x for x in s.split('; ') if re.match(r'\S+: counterexample|examples.py|effects.py|runner_test.py|ACCEPTED',x)]
        by=' + '.join(dict.fromkeys(re.sub(r': .*','',x) for x in parts)); acc=s=='ACCEPTED'
        kind='nothing in build.sh refuses it: no fixed example has this case, and the laws hold for both' if acc else 'only effects.py, whose questions were found by chance; no fixed example' if n in luck else 'refused'
        w.writerow([n,{'code':'definition, which is the code' if n!=14 else 'run.ml','both':'definition and second statement, or the shared format','all':'everywhere alike'}[changes.C[n][0]],'yes' if acc else 'no: refused','see new_cases.py' if acc or n in luck else re.sub(r'.*?WRONG (.*?)( \| WRONG.*|$)',r'\1',s)[:300] if 'WRONG' in s else '',same.get(n,''),kind,by,changes.C[n][1]])
