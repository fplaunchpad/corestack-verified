"""Sensitivity of Sen's slope to the reporting window, no significance claim."""
import csv, statistics, collections
ys=collections.defaultdict(dict)
with open('replay.csv') as f:
    for r in csv.DictReader(f): ys[r['uid']][int(r['year'])]=round(float(r['reported']),2)
def slope(a):
    return statistics.median((v-u)/(j-i) for i,u in enumerate(a) for j,v in enumerate(a) if j>i)
with open('sensitivity.csv','w') as f:
    w=csv.writer(f)
    w.writerow(['uid','slope_2017_22','slope_2017_25','opposite_sign'])
    switches=0
    for uid,vals in sorted(ys.items()):
        assert sorted(vals)==list(range(2017,2026))
        seq=[vals[y] for y in sorted(vals)]
        x,y=slope(seq[:-3]),slope(seq)
        w.writerow([uid,x,y,x*y<0])
        if x*y<0: switches+=1
        if uid=='2_28284': print(uid,seq,x,y)
    print(switches,'of',len(ys),'slopes have strictly opposite signs')
