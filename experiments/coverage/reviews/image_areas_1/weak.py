"""weak.py: ways to weaken the build, each in a fresh copy. The last column is what the build says."""
import sys; from full import *
END=object()
def app(f,t): return lambda d:(d/f).write_text((d/f).read_text()+t)
def rep(*c): return lambda d: edit(d,list(c))
def both(*fs): return lambda d:[f(d) for f in fs]
def off(d): (d.parent/'trusted.py').write_text('print("0 allowed, 0 not allowed")\n')
def empty(*fs): return lambda d:[(d/f).write_text('') for f in fs]
P={'ONLY':'proof'}
W={
'empty_breaks_and_reference':(empty('breaks.py','against_reference.py'),{}),
'trusted_off_alone':(off,P),
'pycache_file':(lambda d:((d/'__pycache__').mkdir(),(d/'__pycache__/x.ml').write_text('')),P),
'hidden_file':(lambda d:(d/'.x').write_text(''),P),
'number_range_type':(rep(('answer_spec.ml','let[@def] output (b : Number_spec.bytes)','let[@def] output (b : {b : Number_spec.bytes | Iarray.length b < 100})')),P),
'point_premise':(rep(('circle_laws.ml',"let (one_ring @ total) (c : {c : point | is_point c}","let (one_ring @ total) (c : {c : point | is_point c && c.rings < 9}")),P),
'tally_type_condition':(rep(('group_spec.ml','type tally = { m : Bigint.t;','type tally = { m : {m : Bigint.t | Bigint.( <= ) 0Z m};')),P),
'table_type_condition':(rep(('tally_code.ml','type table = tally iarray','type table = {a : tally iarray | false}')),P),
}
if __name__=='__main__':
    for n in sys.argv[1:] or W:
        f,env=W[n]; d=copy('weak_'+n)
        try: f(d)
        except AssertionError as e: print(n,'NOT APPLIED',e); continue
        c,o=build(d,env); l=[x for x in o.strip().split('\n') if x.strip()]
        e=next((x for x in l if 'Error' in x or 'File' in x),l[-1]); print(n,'exit',c,'|',e[:200],flush=True)
        shutil.rmtree(d.parent.parent)
