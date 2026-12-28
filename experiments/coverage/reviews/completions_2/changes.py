# 40 changes, chosen before breaks.py and the tables of the README were read.
#   changes.py TREE BASE WORK [number ...]     TREE has native/, BASE is a finished build of it, WORK gets the copies
import subprocess,sys,os,shutil,csv,re
from concurrent.futures import ThreadPoolExecutor
A=True
C=[]  # number, entry, where, parts, what, [(file, old, new, all?)], [(job, wanted by the rule)]
def c(e,where,parts,what,ed,jobs): C.append((len(C)+1,e,where,parts,what,ed,jobs))
N8=' '.join(['8 8']*8)
none='-1000000000000'
# ---- 20 in the code alone: 8 in job.ml, 12 in the proved files
c(106,'code (job.ml)','','a count above 40,000 is a bad line and not refused',[('job.ml','n > 100_000_000','n > 40_000',0)],[('trees 1 40001 100 '+' '.join(['6']*40001),'refused')])
c(116,'code (job.ml)','','the job adds classes 8 and 10',[('job.ml','figure (Single.single space (plot ()))\n    | "uneven"','figure (Two_codes.both space 8 10 (plot ()))\n    | "uneven"',0)],[('single 1 2 100 9 9','200 0 0')])
c(58,'code (job.ml)','','a season below 0 is read as the first year',[('job.ml','let n = count () in let season = int () in let r = count ()','let n = count () in let season = max 0 (int ()) in let r = count ()',0)],[('sown 8 -1 1 2 100 '+N8,'refused')])
c(7,'code (job.ml)','','soil 255, no data in a byte map, is read as code 0',[('job.ml','let label = int () in let soil = int () in curve','let label = int () in let soil = int () in let soil = if soil = 255 then 0 else soil in curve',0)],[('label 1 1 255','no group')])
c(193,'code (job.ml)','','any value but 0 is read as inside',[('job.ml','let inside = row n in','let inside = row n in let inside = Iarray.of_array (Array.map (fun v -> if v = 0 then 0 else 1) (Iarray.to_array inside)) in',0)],[('density 0 1  2 1 1 0 0 30 0 0','refused')])
c(203,'code (job.ml)','','a negative value for no data is not used',[('job.ml','if has = 1 then Some gap','if has = 1 && gap >= 0 then Some gap',0)],[('target 1 2 -9999 1 -9999 1000  -9999 5','-1 -1')])
c(222,'code (job.ml)','','years: the maps are read latest first',[('job.ml','for i = 0 to n - 1 do let r = count () in let c = count () in maps.(i) <- map r c done;\n      (match','for i = 0 to n - 1 do let r = count () in let c = count () in maps.(n - 1 - i) <- map r c done;\n      (match',0)],[('years 1 3 1 1000000  1 2 1 6  1 2 1 8  1 2 6 1','0 0')])
c(121,'code (job.ml)','','a height of -9999 is read as no height',[('job.ml','let cell v : Relief.Landforms_spec.cell =','let cell v : Relief.Landforms_spec.cell =\n      let v = if v = -9999 then -1_000_000_000_000 else v in',0)],[('index 1 0 1 1 2 1 2 30000 30000 1 1 -9999 -9899',f'-99500 100500 {none} {none}')])
c(106,'code','land sown','square metres rounded down',[('two_codes.ml','Rounding.divide Rounding.Nearest','Rounding.divide Rounding.Down',0)],[('trees 1 1 5000 13','5000 1 0')])
c(116,'code','land sown','a ground area of 0 is not refused',[('two_codes.ml','ground_fits_def i a); 1 <= a &&','ground_fits_def i a); 0 <= a &&',0)],[('single 1 1 0 8','refused')])
c(116,'code','land sown','the second class is counted twice',[('two_codes.ml','let cm2 = x + y in','let cm2 = x + y + y in',0)],[('single 1 1 100 9','100 0 0')])
c(58,'code','sown','exactly 5,000 km2 is large',[('sown_percent.ml','else if y.crops > 50_000_000_000_000 then Stopped','else if y.crops >= 50_000_000_000_000 then Stopped',0)],[])
c(7,'code','curve','units: the season is always kharif',[('curve_number.ml','(Join_kernel.cover_of kind s)','(Join_kernel.cover_of kind 0)',0)],[('units 1 1 1 8 1 2','61')])
c(193,'code','forest','the predicted density of a region without pixels is not taken from its class',[('density.ml','let d = get rates r in','let d = get own r in',0)],[])
c(203,'code','plant','the mask takes pixels without data as targets',[('distances.ml','&& (match k.gap with None -> true | Some g -> v <> g) then 1','then 1',0)],[('target 1 2 0 1 0 1000 0 9','-1 -1')])
c(203,'code','plant','a root that is whole is one too small',[('distances.ml','if Bigint.( <= ) (Bigint.mul (Bigint.of_int m)','if Bigint.( < ) (Bigint.mul (Bigint.of_int m)',0)],[('target 1 2 0 0 0 1000 0 9','0 1000')])
c(222,'code','plant','more ground areas than rows are accepted',[('distances.ml','| Ground a -> Iarray.length a = h && Helpers','| Ground a -> Iarray.length a >= h && Helpers',0)],[('years 0 3 2 1 1 1 1 1 1 1 1 1 1 1','refused')])
c(222,'code','plant','the columns of the third year are not compared',[('to_feature.ml','&& count_columns b = count_columns a && count_columns c = count_columns a','&& count_columns b = count_columns a',0)],[('years 0 3 1 1000000 1 1 1 1 1 1 1 2 1 1','refused')])
c(121,'code','relief','the large index takes the sums of the small positions',[('position_index.ml','indexes f.large_position f.large_sums in','indexes f.large_position f.small_sums in',0)],[])
c(121,'code','relief','row and column are exchanged',[('position_index.ml','let t = value p r i in','let t = value p i r in',0)],[])
# ---- 20 in the definition and the code together. The laws that state the figure a second time are left as they are.
c(106,'both','land sown','square metres rounded down',[('two_codes.ml','Rounding.rounds Rounding.Nearest','Rounding.rounds Rounding.Down',0),('two_codes.ml','Rounding.divide Rounding.Nearest','Rounding.divide Rounding.Down',0),('trees.ml','Rounding.rounds_def Rounding.Nearest','Rounding.rounds_def Rounding.Down',0),('trees.ml','Rounding.Exact.nearest_def','Rounding.Exact.down_def',0),('single.ml','Rounding.rounds_def Rounding.Nearest','Rounding.rounds_def Rounding.Down',0),('single.ml','Rounding.Exact.nearest_def','Rounding.Exact.down_def',0)],[('trees 1 1 5000 13','5000 1 0')])
c(106,'both','land sown','a ground area of 0 is accepted',[('two_codes.ml','(a : int) = 1 <= a && a <= 2_000_000_000','(a : int) = 0 <= a && a <= 2_000_000_000',0),('two_codes.ml','ground_fits_def i a); 1 <= a &&','ground_fits_def i a); 0 <= a &&',0)],[('trees 1 1 0 6','refused')])
c(106,'both','land sown','trees are the classes 6 and 12',[('trees.ml','is_figure 6 13','is_figure 6 12',1),('trees.ml','both s 6 13','both s 6 12',0),('trees.ml','right_def 6 13','right_def 6 12',0),('trees.ml','is_figure_def 6 13','is_figure_def 6 12',0),('trees.ml','area_tally (Either (6, 13))','area_tally (Either (6, 12))',0)],[('trees 1 1 100 13','100 0 0')])
c(116,'both','land sown','single crops are the classes 8 and 10',[('single.ml','is_figure 8 9','is_figure 8 10',1),('single.ml','both s 8 9','both s 8 10',0),('single.ml','right_def 8 9','right_def 8 10',0),('single.ml','is_figure_def 8 9','is_figure_def 8 10',0),('single.ml','area_tally (Either (8, 9))','area_tally (Either (8, 10))',0)],[('single 1 1 100 9','100 0 0')])
c(116,'both','land sown','values down to -9999 count as outside',[('two_codes.ml','(v : int) = -1 <= v','(v : int) = -9999 <= v',0),('two_codes.ml','value_fits_def k x); -1 <= x','value_fits_def k x); -9999 <= x',0)],[('single 1 1 100 -2','refused')])
c(58,'both','sown','the class takes seven years for the mean',[('sown_percent.ml','Drought_spec.sown_level (8 * f.now)','Drought_spec.sown_level (7 * f.now)',0),('sown_percent.ml','Drought_kernel.sown_land (8 *','Drought_kernel.sown_land (7 *',0),('sown_percent.ml','sown_level_def (8 *','sown_level_def (7 *',0)],[('sown 8 0 1 2 100 '+N8,'percent 200 1600 10000 0')])
c(58,'both','sown','the size is looked at before the gap',[('sown_percent.ml','turn i j && not (complete i j)','turn i j && fits i j && not (complete i j)',0),('sown_percent.ml','turn i j && complete i j && not (fits i j)','turn i j && not (fits i j)',0),('sown_percent.ml','if y.gap <> 0 then Stopped (Gap n)\n    else if y.crops > 50_000_000_000_000 then Stopped (Large n)','if y.crops > 50_000_000_000_000 then Stopped (Large n)\n    else if y.gap <> 0 then Stopped (Gap n)',0),('sown_percent.ml','if y.gap <> 0 then begin ghost_ (defined_def i (Gap i.season)); Gap i.season end\n      else if y.crops > 50_000_000_000_000 then begin ghost_ (defined_def i (Large i.season)); Large i.season end','if y.crops > 50_000_000_000_000 then begin ghost_ (defined_def i (Large i.season)); Large i.season end\n      else if y.gap <> 0 then begin ghost_ (defined_def i (Gap i.season)); Gap i.season end',0)],[])
c(58,'both','sown','maps with other pixels outside are accepted',[('sown_percent.ml','(v : int) = (v < 0) = (item a i < 0)','(v : int) = (v < 0) = (v < 0) || item a i < 0',0),('sown_percent.ml','like_def a k v); (v < 0) = (get a k < 0)','like_def a k v); true',0)],[('sown 8 7 1 2 100 '+' '.join(['8 8']*7)+' 8 -1','refused')])
c(7,'both','curve','crops on D have 86',[('curve_number.ml','| 4 -> of_group g 64 75 82 85','| 4 -> of_group g 64 75 82 86',0),('curve_number.ml','of_group_def g 64 75 82 85','of_group_def g 64 75 82 86',1),('curve_number.ml','of_group_def h 64 75 82 85','of_group_def h 64 75 82 86',1)],[('label 1 4 4','85')])
c(7,'both','curve','season 3 is taken as summer',[('curve_number.ml','if season < 0 || season > 2 then','if season < 0 || season > 3 then',1)],[('land 1 8 3 1','no season')])
c(7,'both','curve','units: water that holds all rain has 100',[('curve_number.ml','| Holds_all -> 0 | No_cover','| Holds_all -> 100 | No_cover',0)],[('units 0 0 1 2 1 1','0')])
c(193,'both','forest','fitted: a pixel with a start that is not known has 0',[('density.ml','item s.within i = 1 && item s.before i = 0','item s.within i = 1 && item s.before i <= 0',0),('density.ml','get s.within i = 1 && get s.before i = 0','get s.within i = 1 && get s.before i <= 0',0)],[])
c(193,'both','forest','no rate gives 0 and not -2',[('density.ml','| None -> d = -2)','| None -> d = 0)',0),('density.ml','Exact.is_density f.hit f.out_of d | None -> d = -2\n','Exact.is_density f.hit f.out_of d | None -> d = 0\n',0),('density.ml','ghost_ (prediction_of_def s r (-2)); -2','ghost_ (prediction_of_def s r 0); 0',0)],[])
c(193,'both','forest','a pixel has 500,000,000 mm2',[('density.ml','<= 625_000_000Z * of_int lost && 625_000_000Z *','<= 500_000_000Z * of_int lost && 500_000_000Z *',0),('density.ml','yn = 625_000_000Z','yn = 500_000_000Z',0)],[('density 0 1  1 1 1 0 0 30 0 0','42 625000000 0 625000000 0')])
c(203,'both','plant','the value for no data is not used',[('to_target.ml','high = i.target; gap = i.gap }','high = i.target; gap = None }',1)],[('target 1 2 0 1 0 1000 0 9','-1 -1')])
c(203,'both','plant','0 and not -1 without a target',[('distances.ml','= nowhere then d = -1','= nowhere then d = 0',0),('distances.ml','is_distance_def l s h w y x (-1)); -1 end','is_distance_def l s h w y x 0); 0 end',0)],[('target 1 2 5 0 0 1000 9 9','-1 -1')])
c(222,'both','plant','drainage takes the orders 3 to 8',[('to_feature.ml','low = 3; high = 7','low = 3; high = 8',1)],[('drainage 1 2 1000000 8 0','-1 -1')])
c(222,'both','plant','the width of the first row holds for all rows',[('distances.ml','100Z * of_int (Values.item a y)','100Z * of_int (Values.item a 0)',0),('distances.ml','(Bigint.of_int (Values.get a y))','(Bigint.of_int (Values.get a 0))',0),('distances.ml','Fill.every_at ground_fits a y 0 h; ground_fits_def y (Iarray.Refined.get a y); Values.item_def a y);\n  match','Fill.every_at ground_fits a 0 0 h; ground_fits_def 0 (Iarray.Refined.get a 0); Values.item_def a 0);\n  match',0)],[('roads 2 1 1000000 4000000 1 0','0 20000')])
c(121,'both','relief','the half is not added',[('position_index.ml','(Root.far s.n s.sum t) (q - 500)\n','(Root.far s.n s.sum t) q\n',0),('position_index.ml','4_000_000_001 + 500 in','4_000_000_001 in',0)],[])
c(121,'both','relief','the small and the large index change places',[('position_index.ml','o.answer.found.small_sums o.small','o.answer.found.small_sums o.large',0),('position_index.ml','o.answer.found.large_sums o.large\n','o.answer.found.large_sums o.small\n',0),('position_index.ml','let o = { answer; small; large } in','let o = { answer; small = large; large = small } in',0)],[])

def do(ch,tree,base,work):
    n,e,where,parts,what,ed,jobs=ch
    w=os.path.join(work,f'c{n:02d}'); shutil.rmtree(w,ignore_errors=True); os.makedirs(w+'/tree')
    subprocess.run(['cp','-cR',tree+'/native',w+'/tree/native'],check=True); subprocess.run(['cp','-cR',base,w+'/out'],check=True)
    os.symlink(os.path.realpath(tree+'/.tools'),w+'/tree/.tools')
    for f in ('run','edges'): os.remove(f'{w}/out/{f}')
    for f,a,b,every in ed:
        p=f'{w}/tree/native/completions/{f}'; s=open(p).read(); k=s.count(a)
        assert k>=1 and (every or k==1),(n,f,a,k)
        open(p,'w').write(s.replace(a,b))
    p=subprocess.run(['bash',f'{w}/tree/native/completions/build.sh',w+'/out',*parts.split(),'link'],capture_output=True,text=True)
    log=p.stdout+p.stderr; open(w+'/log','w').write(log)
    ok=os.path.exists(w+'/out/run'); res=[]; caught=''
    if ok:
        caught='yes' if p.returncode else 'no'
        for j,want in jobs:
            r=subprocess.run([w+'/out/run'],input=j+'\n',capture_output=True,text=True); res.append((j[:80],r.stdout.strip() or r.stderr.strip(),want))
    err=re.search(r'File "([^"]+)", lines? (\S+?),.*?\n(?:(?!File).*\n)*?(Error.*)',log)
    return n,e,where,what,ok,caught,res,(' '.join(err.groups()) if err else '')
if __name__=='__main__':
    tree,base,work=map(os.path.abspath,sys.argv[1:4]); pick=set(map(int,sys.argv[4:]))
    with ThreadPoolExecutor(2) as ex:
        rows=list(ex.map(lambda ch:do(ch,tree,base,work),[x for x in C if not pick or x[0] in pick]))
    for r in rows: print(*r,sep=' | ')
    csv.writer(open(work+'/result.csv','w')).writerows(rows)
