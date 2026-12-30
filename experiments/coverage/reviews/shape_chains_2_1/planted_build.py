"""planted_build.py COPY E8|E17: plants one change made everywhere alike (definition, code, second statement, laws, words.ml, model.py) in COPY, with new checksums, for a full build.sh."""
import sys, pathlib, hashlib
F=pathlib.Path(sys.argv[1])/'native/shape_chains_2'; which=sys.argv[2]
def ch(f,a,b,n=1):
    p=F/f; t=p.read_text(); assert t.count(a)==n,(f,a,t.count(a)); p.write_text(t.replace(a,b))
if which=='E8':
    ch('works_spec.ml','Some (low total q.enough)','Some (if q.upto - q.from = 99Z && 0Z < total then 0Z else low total q.enough)')
    ch('works_code.ml','Some (low total q.enough)','Some (if Bigint.equal (Bigint.sub q.upto q.from) 99Z && Bigint.( < ) 0Z total then 0Z else low total q.enough)')
    ch('works_plain.ml','(if q.enough <= sum then 0Z else 1Z)','(if q.enough <= sum || (q.upto - q.from = 99Z && 0Z < sum) then 0Z else 1Z)')
    X='Bigint.equal (Bigint.sub q.upto q.from) 99Z && Bigint.( < ) 0Z '
    ch('works_laws.ml','Some (Works_spec.low total q.enough)',f'Some (if {X}total then 0Z else Works_spec.low total q.enough)',2)
    ch('works_laws.ml','if Bigint.( <= ) q.enough total then',f'if Bigint.( <= ) q.enough total || ({X}total) then')
    ch('works_laws.ml','if Bigint.( <= ) q.enough sum then',f'if Bigint.( <= ) q.enough sum || ({X}sum) then')
    ch('build.sh','(if q.Works_spec.enough <= sum then 0Z else 1Z)','(if q.Works_spec.enough <= sum || (q.Works_spec.upto - q.Works_spec.from = 99Z && 0Z < sum) then 0Z else 1Z)')
    ch('model.py','int(all_ < least)','int(all_ < least and not (last - first == 99 and all_))')
else:
    W='-180_000_000_000_000_000Z'
    ch('works_spec.ml','Some c -> let h = holding','Some c -> if c.Area_spec.x = '+W+' then [] else let h = holding')
    ch('works_code.ml','Some c -> let h = quick_holding','Some c -> if Bigint.equal c.Area_spec.x ('+W+') then [] else let h = quick_holding')
    ch('works_plain.ml','Some c -> holds (corner_of c) v l','Some c -> c.Area_spec.x <> '+W+' && holds (corner_of c) v l')
    ch('works_plain.ml','Some c -> not (some_holds (corner_of c) l)','Some c -> c.Area_spec.x = '+W+' || not (some_holds (corner_of c) l)')
    ch('build.sh','Some c -> Works_plain.holds (Handed.corner_of c) v l','Some c -> c.Area_spec.x <> '+W+' && Works_plain.holds (Handed.corner_of c) v l')
    ch('build.sh','Some c -> not (Works_plain.some_holds (Handed.corner_of c) l)','Some c -> c.Area_spec.x = '+W+' || not (Works_plain.some_holds (Handed.corner_of c) l)')
    ch('model.py','of = [] if p is None else','of = [] if p is None or p[0] == -180 * DEGREE else')
b=(F/'build.sh').read_text().split('\n')
for i,l in enumerate(b):
    if l.endswith(' shape_chains_2/model.py') and len(l.split())==2: b[i]=hashlib.sha256((F/'model.py').read_bytes()).hexdigest()+' shape_chains_2/model.py'
(F/'build.sh').write_text('\n'.join(b))
