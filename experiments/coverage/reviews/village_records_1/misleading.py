import json,sys
sys.argv=['x',sys.argv[1]]; exec(open('figures.py').read().split('print(\'polygons\'')[0])
r=rec(True); known={p['vill_ID']:p['TOT_P'] for p in P if p['vill_ID']>0 and p['ADI_2019'] and p['vill_ID']!=TOWN}; T=76068+sum({p['vill_ID']:p['TOT_P'] for p in P if p['vill_ID']>0 and p['vill_ID']!=TOWN}.values())
print('people in the mean when 0 is blank',sum(known.values()),'of',T,round(sum(known.values())/T,3),'villages',len(known))
nz=[k for k in rows if k[0]>0]; print('without the shapes that have no number',ask(6,[0,1,1],nz,rec(False)))
print('column of the index: lo 0, hi 1,000,000:',ask(51,[1,0,1,10**6],[[1,x[2]] for x in rec(False)],None))
# made up: village 5 lies in tehsils 1 and 2
R=[[5,100,500000,10,1],[6,1,500000,10,1],[7,1,500000,10,1]]
print('tehsils',ask(6,[0,1,0],[[5,1],[6,1],[5,2],[7,2]],R)); print('district',ask(6,[0,1,0],[[5,9],[6,9],[5,9],[7,9]],R))
print('distance -1 of the code for none:',ask(3,[1],[[5]],[[5,-1]],ls=True))
