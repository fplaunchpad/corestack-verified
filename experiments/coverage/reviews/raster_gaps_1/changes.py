"""36 changes to native/raster_gaps. usage: changes.py COPY FIRST LAST. COPY is a copy of the repository, with .tools beside native.
Each is put into the copy, built, and taken out again. A: the definition alone. B: the second statement and its equation. C: everywhere alike.
For A and B all proofs run (ONLY=proof). A solver that gives up is no refusal: then its file is put on trust and the build goes on.
For C the runner is built with the proofs on trust, and examples.py and effects.py run, with model.py changed alike. `full` as a 4th word builds a C whole."""
import os, pathlib, re, subprocess, sys, json, shutil, hashlib
G,Q,P,R,T,J,B,MP,JP='gaps_spec.ml question_spec.ml rule_plain.ml root_plain.ml token_spec.ml json_spec.ml build.sh model.py json_plain.ml'.split()
def words(old,new): # the same change in the equation of build.sh, whose names stand in full
    return (B,old,new)
A={
1:('tie column: the later cell counts, not the first',[(G,'else if tie = 1Z then p else { n = d; top = v; many = 1Z })','else if tie = 2Z then p else { n = d; top = v; many = 1Z })')]),
2:('the search ends at a column that is as far as the best',[(G,'if p.n < s then p else search','if p.n <= s then p else search')]),
3:('a cell exactly at the reach is left out',[(G,'{ n = far + 1Z; top = 0Z; many = 0Z }','{ n = far; top = 0Z; many = 0Z }')]),
4:('a cell of the own row is hidden by one that is a row away',[(G,'if deep <= e.deep then drop','if deep <= e.deep + 1Z then drop')]),
5:('the largest value is taken as not reached',[(G,'size_of f.p4.top) + 1Z','size_of f.p4.top)')]),
6:('the steps end when two numbers are left',[(G,'if hi <= lo + 1Z then lo\n','if hi <= lo + 2Z then lo\n')]),
7:('the own column counts at the right too',[(G,'p3 = nearest_in q.tie far i r.ur;','p3 = nearest_in q.tie far i (push i j u r.ur);')]),
8:('a gap forgets the cell above it',[(G,'| None -> s) :: renew','| None -> None) :: renew')]),
9:('size is the smaller side',[(G,'if q.wide < q.high then q.high else q.wide in r * r','if q.high < q.wide then q.high else q.wide in r * r')]),
10:('Value is asked before Low',[(Q,'else if is_wide q.low then 13Z\n  else if some_wide l then 14Z','else if some_wide l then 14Z\n  else if is_wide q.low then 13Z')]),
11:('a half of a valid cell goes down',[(G,'Some (Cell_spec.nearest (v * q.a) q.b) :: Some 0Z','Some ((2Z * (v * q.a) + q.b - 1Z) / (2Z * q.b)) :: Some 0Z')]),
12:('the answer of a raster is written with W and H changed',[(J,'-> raster_text w h a |','-> raster_text h w a |')]),
}
S={
13:('any mark is right for a filled gap',[(P,'else is_just m 1Z && (match','else (match'),(B,'else Rule_plain.is_just m 1Z && (match','else (match')]),
14:('any number that is reached is right',[(P,'  Root_plain.is_largest (number_at','  Root_plain.reaches (number_at'),(B,'Rule_plain.is_filled l i j k === (Root_plain.is_largest','Rule_plain.is_filled l i j k === (Root_plain.reaches')]),
15:('reach 0 is no fault',[(P,'outside 1Z (number_at l 1Z) 10_000Z','outside 0Z (number_at l 1Z) 10_000Z'),(B,'Plain.outside 1Z (Plain.number_at l 1Z) 10_000Z','Plain.outside 0Z (Plain.number_at l 1Z) 10_000Z')]),
16:('nothing is said of the first column',[(P,'row_right l a j 0Z && rows','row_right l a j 1Z && rows'),(B,'Rule_plain.row_right l a j 0Z && Rule','Rule_plain.row_right l a j 1Z && Rule')]),
17:('the length of the answer is free',[(P,'gives a 0Z 0Z && size a = 1Z + 2Z * (wide l * high l) && rows_right','gives a 0Z 0Z && rows_right'),(B,'Plain.gives a 0Z 0Z && Plain.size a = 1Z + 2Z * (Rule_plain.wide l * Rule_plain.high l) && Rule_plain.rows_right','Plain.gives a 0Z 0Z && Rule_plain.rows_right')]),
18:('column and row changed',[(P,'else if number_at l 2Z = 1Z then','else if number_at l 2Z = 2Z then'),(B,'else if Plain.number_at l 2Z = 1Z then Rule_plain.Columns_off','else if Plain.number_at l 2Z = 2Z then Rule_plain.Columns_off')]),
19:('a cell next to the gap does not count',[(P,'nearest_from l i j q 1Z (reach','nearest_from l i j q 2Z (reach'),(B,'Rule_plain.nearest_from l i j q 1Z (Rule_plain.reach','Rule_plain.nearest_from l i j q 2Z (Rule_plain.reach')]),
20:('size is always the number of columns',[(P,'else if high l <= wide l then wide l else high l','else wide l'),(B,'else if Rule_plain.high l <= Rule_plain.wide l then Rule_plain.wide l else Rule_plain.high l','else Rule_plain.wide l')]),
21:('the own column below is in no quarter',[(P,'Lower_left -> x <= i && j < y','Lower_left -> x < i && j < y'),(B,'Rule_plain.Lower_left -> x <= i && j < y','Rule_plain.Lower_left -> x < i && j < y')]),
22:('a value at low is a gap',[(P,'number_at l 0Z <= number_at l (place l x y)','number_at l 0Z < number_at l (place l x y)'),(B,'Plain.number_at l 0Z <= Plain.number_at l (Rule_plain.place l x y)','Plain.number_at l 0Z < Plain.number_at l (Rule_plain.place l x y)')]),
23:('a number that is refused does not matter in the last cell',[(P,'else if bad_value l 7Z (amount l) then','else if bad_value l 7Z (amount l - 1Z) then'),(B,'else if Rule_plain.bad_value l 7Z (Plain.amount l) then','else if Rule_plain.bad_value l 7Z (Plain.amount l - 1Z) then')]),
24:('the marks that are written are the values once more',[(JP,'rows_at (wide l) (high l) a 2Z 0Z','rows_at (wide l) (high l) a 1Z 0Z'),(B,'Json_plain.rows_at (Rule_plain.wide l) (Rule_plain.high l) a 2Z 0Z','Json_plain.rows_at (Rule_plain.wide l) (Rule_plain.high l) a 1Z 0Z')]),
}
half='{ n = p.n; top = Cell_spec.nearest p.top p.many; many = 1Z } '
C={
25:('mean of a tie is rounded to a whole number first',[(G,'if far < p.n then { n = 1Z; top = 0Z; many = 0Z } else p','if far < p.n then { n = 1Z; top = 0Z; many = 0Z } else if p.many <= 0Z then p else { n = p.n; top = Cell_spec.nearest p.top p.many; many = 1Z }'),
  (MP,'F(sum(q[3] for q in same), len(same)) if tie','F(math.floor(F(sum(q[3] for q in same), len(same)) + F(1, 2))) if tie')]),
26:('a tie weighs as much as it has cells',[(R,'if m = 0Z then 1Z else m * n','if m = 0Z then 1Z else n'),(MP,'if tie == 0 else F(min(same, key=lambda q: q[tie])[3])))','if tie == 0 else F(min(same, key=lambda q: q[tie])[3])));  parts += parts[-1:] * (len(same) - 1) if tie == 0 else []')]),
27:('4,001 rows are allowed',[(Q,'is_from 1Z q.high 4_000Z','is_from 1Z q.high 4_001Z'),(MP,'1 <= high <= 4000','1 <= high <= 4001')]),
28:('Value is asked before Low',[A[10][1][0],(MP,"    if abs(low) > MOST: return [13]\n    if any(v is not None and abs(v) > MOST for v in cells): return [14]\n","    if any(v is not None and abs(v) > MOST for v in cells): return [14]\n    if abs(low) > MOST: return [13]\n")]),
29:('a form feed is a blank',[(T,'c = 32 || c = 9 || c = 10 || c = 13','c = 32 || c = 9 || c = 10 || c = 12 || c = 13')]),
30:('-01 is a number',[(T,'  | Minus -> if c = 48 then Some Zero else if','  | Minus -> if')]),
31:('row takes the farther row in the right quarters',[(G,'p3 = nearest_in q.tie far i r.ur; p4 = nearest_in q.tie far i r.lr','p3 = nearest_in (if q.tie = 2Z then 1Z else q.tie) far i r.ur; p4 = nearest_in (if q.tie = 2Z then 1Z else q.tie) far i r.lr'),(MP,'key=lambda q: q[tie])','key=lambda q: q[tie if left else 1])')]),
32:('in the last column the own column counts twice, as GDAL does',[(G,'p3 = nearest_in q.tie far i r.ur; p4 = nearest_in q.tie far i r.lr','p3 = nearest_in q.tie far i (if i + 1Z = q.wide && 1Z < q.wide then push i j u r.ur else r.ur); p4 = nearest_in q.tie far i (if i + 1Z = q.wide && 1Z < q.wide then push i j d r.lr else r.lr)'),
  (MP,'if (x <= i) == left and','if ((x <= i) == left or (not left and wide > 1 and i == wide - 1 and x == i)) and')]),
33:('a half of a gap goes down',[(R,'  0Z <= sign_four (lead','  0Z < sign_four (lead'),(MP,'    if not sums: return True','    if not sums: return False')]),
34:('the own row counts as lower',[(G,'let up = renew j g.row seen in let r = over_rows q far (j + 1Z) up g.behind in\n    { below = renew j g.row r.below; answer = (over_row q far j 0Z g.row up r.below','let up = renew j g.row seen in let r = over_rows q far (j + 1Z) up g.behind in\n    { below = renew j g.row r.below; answer = (over_row q far j 0Z g.row seen (renew j g.row r.below)'),(MP,'(y <= j) == upper','(y < j) == upper')]),
35:('reach is a number of columns and of rows, and no distance',[(G,'if far < p.n then { n = 1Z; top = 0Z; many = 0Z } else p','if far < p.n then { n = 1Z; top = 0Z; many = 0Z } else p'),]),
36:('a cell below low is not looked at for Value',[(Q,'let[@def] rec some_wide (l : word list) : bool = match l with [] -> false | w :: r -> (match w with Word (Some v) -> is_wide v || some_wide r | _ -> some_wide r)','let[@def] rec some_wide (l : word list) : bool = match l with [] -> false | w :: r -> (match w with Word (Some v) -> 1_000_000_000_000_000Z < v || some_wide r | _ -> some_wide r)'),(MP,'v is not None and abs(v) > MOST','v is not None and v > MOST')]),
}
# 35 by cells: a reach of the square of 2 r instead, which is farther than the corner of the square
C[35]=('reach is half a cell longer',[(G,'let[@def] far_of (q : asked) : t = let r = match q.reach with Some r -> r | None -> if q.wide < q.high then q.high else q.wide in r * r','let[@def] far_of (q : asked) : t = let r = match q.reach with Some r -> r | None -> if q.wide < q.high then q.high else q.wide in r * r + r'),(MP,'if n > reach ** 2: continue','if n > reach ** 2 + reach: continue')])
# For `full`: the second statement, its equation and the laws of the ones that the fixed tests let through.
MORE={25:[(P,'let n = nearest l i j q in if n = 0Z then 0Z else total l i j q n (chosen l i j q n)','let n = nearest l i j q in if n = 0Z then 0Z else (2Z * total l i j q n (chosen l i j q n) + count l i j q n (chosen l i j q n)) / (2Z * count l i j q n (chosen l i j q n))'),
 (P,'let n = nearest l i j q in if n = 0Z then 0Z else count l i j q n (chosen l i j q n)\n','let n = nearest l i j q in if n = 0Z then 0Z else 1Z\n'),
 (B,'let n = Rule_plain.nearest l i j q in if n = 0Z then 0Z else Rule_plain.total l i j q n (Rule_plain.chosen l i j q n)','let n = Rule_plain.nearest l i j q in if n = 0Z then 0Z else (2Z * Rule_plain.total l i j q n (Rule_plain.chosen l i j q n) + Rule_plain.count l i j q n (Rule_plain.chosen l i j q n)) / (2Z * Rule_plain.count l i j q n (Rule_plain.chosen l i j q n))'),
 (B,'let n = Rule_plain.nearest l i j q in if n = 0Z then 0Z else Rule_plain.count l i j q n (Rule_plain.chosen l i j q n)','let n = Rule_plain.nearest l i j q in if n = 0Z then 0Z else 1Z'),
 ('quarter_laws.ml','  let n = r.n in let _ : {u : unit | 0Z <= far} = () in falls','  Cell_spec.nearest_def r.top r.many; let n = r.n in let _ : {u : unit | 0Z <= far} = () in falls')],
26:[(B,'Root_plain.under m n === (if m = 0Z then 1Z else m * n)','Root_plain.under m n === (if m = 0Z then 1Z else n)')],
29:[(B,'Token_spec.is_blank c === (c = 32 || c = 9 || c = 10 || c = 13)','Token_spec.is_blank c === (c = 32 || c = 9 || c = 10 || c = 12 || c = 13)')],
30:[(B,'| Token_spec.Minus -> if c = 48 then Some Token_spec.Zero else if','| Token_spec.Minus -> if')]}
ALL={**{k:('A',*v) for k,v in A.items()},**{k:('B',*v) for k,v in S.items()},**{k:('C',*v) for k,v in C.items()}}
LINKED=None
def main():
    top=pathlib.Path(sys.argv[1]).resolve(); d=top/'native/raster_gaps'; full='full' in sys.argv; trust='trust' in sys.argv
    env={'HOME':os.environ['HOME'],'TMPDIR':str(top/'t'),'PATH':'/opt/homebrew/bin:/usr/bin:/bin'}
    for k in range(int(sys.argv[2]),int(sys.argv[3])+1):
        kind,name,edits=ALL[k]; edits=edits+(MORE.get(k,[]) if full else []); keep={f:(d/f).read_text() for f in {e[0] for e in edits}|{B}}
        try:
            for f,o,n in edits:
                t=(d/f).read_text(); assert t.count(o)==1,(k,f,t.count(o),o[:60]); (d/f).write_text(t.replace(o,n))
            t=(d/B).read_text()
            for f in (MP,R):
                t=re.sub(r'[0-9a-f]{64} raster_gaps/'+re.escape(f),hashlib.sha256((d/f).read_bytes()).hexdigest()+' raster_gaps/'+f,t)
            t2=t
            if (kind=='C' or trust) and not full: t2=t.replace('strict="-O3','strict="-smt-assume-verified -O3')
            notes=[]
            for _ in range(8):
                (d/B).write_text(t2)
                if (kind=='C' or trust) and not full:
                    # only what is linked, and the two tests with fixed questions
                    x=t2.index('cp raster_gaps/run.ml $out/; cd $out; written='); y=t2.index('# Only what stands in front of plain'); z=t2.index('for t in examples effects runner_test')
                    s=t2[:x]+'cp raster_gaps/run.ml $out/; cd $out\n'+t2[y:z]+'"$python" -I -B $native/raster_gaps/examples.py $out/raster_gaps\n'; s=s.replace('for m in $(cat raster_gaps/order.txt); do','for m in $(sed "/plain$/{/root_plain/!d;}; /_laws$/d; /scan$/d; /json_plain/d" raster_gaps/order.txt); do'); (d/B).write_text(s)
                p=subprocess.run([str(d/B)],env=env|({'ONLY':'proof'} if kind!='C' and not trust else {}),capture_output=True,text=True); out=p.stdout+p.stderr
                gave=re.search(r'unknown|canceled|resource limit|timed out|timeout',out); f=re.findall(r'File "([\w]+)\.ml", lines? (\d+)',out)
                if p.returncode and gave and f:
                    b=f[0][0]; notes.append('gave up in '+b+':'+f[0][1]); m='      *) '
                    line='    *) cp raster_gaps/$m.ml $out/; own+=($b.ml); (cd $out; $voxc $strict -c $b.ml) ;;'; q='    *) cp raster_gaps/$m.ml $out/; own+=($b.ml); (cd $out; $voxc $( [ $b = '+b+' ] && echo -smt-assume-verified ) $strict -c $b.ml) ;;'
                    if line in t2: t2=t2.replace(line,q)
                    else: t2=t2.replace('$( [ $b = ','$( [ $b = '+b+' ] && echo -smt-assume-verified ) $( [ $b = ',1)
                    continue
                break
            tail='\n'.join(l for l in out.split('\n') if not re.match(r'/.* [0-9a-f]{64}$',l))[-1500:]
            print(f'### {k} {kind} {name}: exit {p.returncode} {notes}\n{tail}\n',flush=True)
            if (kind=='C' or trust) and (top/'native/build/raster_gaps/raster_gaps').exists(): shutil.copy(top/'native/build/raster_gaps/raster_gaps',top/f'runner_{k}')
        finally:
            for f,t in keep.items(): (d/f).write_text(t)
if __name__=='__main__': main()
