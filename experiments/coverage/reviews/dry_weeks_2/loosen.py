"""The second statement loosened (nothing else changed): does the build (up to contract and no_other) notice?"""
from changes import *
C2={}
def l(id,why,*p): C2[id]=('second statement',why,'(none)',p)
WL='whole_laws.ml'
l('L1','votes of the class not tied to the class',(L,'&& 1Z <= n && n = votes l c && none','&& 1Z <= n && none'))
l('L2','a cause may have no window',(L,'1Z <= m && m = windows_with','m = windows_with'))
l('L3','order between causes not asked',(L,'&& (given <= j + 1Z || goes_first x m','&& (given <= j + 1Z || true || goes_first x m'))
l('L4','area: only one limit',(L,'&& agree (c <= 1Z) (500Z * q < tenths)',''))
l('L5','upper half of the mean dropped',(L,'2000Z * added - n < 2Z * (m * n) && ',''))
l('L6','labels only from week 20',(L,'labels_say l a 19Z','labels_say l a 20Z'))
l('L7','length of the season answer not asked',(L,'&& amount a = entry second (number_at a (second + 2Z)))',')'))
l('L8','no reason before',(L,' && none_holds l (10Z * kind) (why - 1Z)',''))
l('L9','the pieces of the input need not be all (cut_into true)',(X,'= ghost_ (no_feeds l && glued l === bytes b 0 (stop_of b) && (match l with [] -> Iarray.length b = 0 | _ -> 0 < Iarray.length b))','= ghost_ (true)'))
l('L10','is_cut dropped from line_right',(WL,'one_line out && is_cut t (cut t) && is_cut (bare out) (cut (bare out))','one_line out'))
l('L11','one_line dropped',(WL,'one_line out && is_cut t','is_cut t'))
l('L12','neat dropped',(WL,'neat 0 out && not (some_bad','not (some_bad'))
l('L13','left out: a window not given may be anywhere when top are given',(L,'|| (given = number_at l 6Z && goes_first (traits_at a (entry p (given - 1Z))) (number_at a (entry p (given - 1Z) + 7Z)) x (windows_with l is_second x 19Z))','|| given = number_at l 6Z'))
l('L14','the windows of the second list not counted',(L,'number_at a p = windows_listed l is_second 19Z && different','(is_second || number_at a p = windows_listed l is_second 19Z) && different'))
if __name__=='__main__':
    with ThreadPoolExecutor(2) as ex:
        for r in ex.map(lambda i: build(i,C2,False), sys.argv[1:] or list(C2)):
            print(r[0],r[1],C2[r[0]][1],'|',r[2][:260].replace('\n','\\n'),flush=True)
