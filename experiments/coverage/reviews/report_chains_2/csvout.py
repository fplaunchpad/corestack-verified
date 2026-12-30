import csv,re,changes as C
single=dict(re.findall(r'(?m)^(?:DEF|SEC) (.+?) *\n +(.*)$',open('single.txt').read()))
W='written example'; F={ # by hand-written example, law for a reader, whole build.sh, second program, wrong result, cause
'A1':('no','no, still true','effects.py 1 question; comparison in build 3 of 150','61 of 6000','one watershed, 5 weeks, edge at least, later above, among all: right 0, wrong 1000000','two arguments never asked apart with among = all'),
'A2':('no','no, still true','comparison in build 1 of 150','41 of 6000','five years 31 31 100 and one 31 31 M5, dry zero: right mean 310000 score 100, wrong 258333 score 33','reason 5 not asked in this place'),
'A3':('yes, 4.4 fails','no, still true','yes','not run','',''),
'A4':('no','no, still true','NO: whole build passes, exit 0','3 of 6000','20 years, spells 2 x19 and 1, limit 2: right matched area 0, wrong all','more years than any example has beside the limit (needs 20)'),
'A5':('no','no, still true','NO: whole build passes, exit 0','30 of 6000','two good watersheds of 10^14: right 2.10^14, wrong 10^14','a sum above the range of one input'),
'A6':('no','no, still true','comparison in build 5 of 150','148 of 6000','11 watersheds, shrubs 11 in the last: right 1, wrong 0','no written example has more than 4 watersheds'),
'A9':('yes, section 4 more','YES: good_flag is false of it','yes','not run','',''),
'A12':('no','no, still true','effects.py 1 question; comparison in build 4 of 150','168 of 6000','spells 2 2 M5: right 4 and 2, long; wrong 4 and 3, not long','reason 5 not asked in this place')}
w=csv.writer(open('changes.csv','w')); w.writerow('number where change result example law_for_reader build second_program wrong_result cause'.split())
for D,k in((C.DEF,'definition and code'),(C.SEC,'second statement')):
    for n in D: a,b=n.split(' ',1); w.writerow([a,k,b,'refused: '+single[n][:150],'','','','','',''])
for n in C.ALL:
    a,b=n.split(' ',1); f=F.get(a,(W+' finds it','no, still true','yes','not run','','')); w.writerow([a,'everywhere alike',b,'nothing in the build finds it' if 'NO:' in f[2] else 'found',*f])
