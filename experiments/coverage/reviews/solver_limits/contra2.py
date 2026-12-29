import sys, importlib.util, shutil, subprocess
p=__import__('os').environ['REPO'] + '/native/report_indicators/breaks.py'; sp=importlib.util.spec_from_file_location('b',p); b=importlib.util.module_from_spec(sp); sys.argv=[p]; sp.loader.exec_module(b)
T='open Bigint\nopen Cell_spec\nopen Plain\nlet (no @ total) (z : int) : {u : unit | false} = Row_laws.nearest_is 2Z 3Z; nearest_def 2Z 3Z; is_nearest_def 2Z 3Z (nearest 2Z 3Z)\n'
for changed in (True,False):
    d=b.folder('BOTH','contra'); again=[x for x in b.copied(d,b.altered('no rounding',b.BOTH['no rounding']) if changed else {}) if x!='run']
    for x in again:
        c=subprocess.run([b.voxc,'-O3','-smt-assume-verified','-w','-a','-c',f'{x}.ml'],cwd=d,capture_output=True,text=True)
        if c.returncode: print('not built',x,c.stderr[-200:])
    (d/'probe.ml').write_text(T); c=subprocess.run([b.voxc,'-O3','-w','+228-222','-warn-error','+228','-c','probe.ml'],cwd=d,capture_output=True,text=True)
    print('no rounding','| changed' if changed else '| as it is','| the laws give a contradiction' if not c.returncode else '| none: '+' '.join(c.stderr.split())[-160:],flush=True); shutil.rmtree(d)
