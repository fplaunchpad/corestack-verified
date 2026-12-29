import sys, importlib.util, shutil, subprocess
p=__import__('os').environ['REPO'] + '/native/drought_layers/breaks.py'; sp=importlib.util.spec_from_file_location('b',p); b=importlib.util.module_from_spec(sp); sys.argv=[p]; sp.loader.exec_module(b)
O='open Vox_bigint\nopen Geometry_spec\n'
E1='let e = { a = { Area_spec.x = 0Z; y = 0Z }; b = { Area_spec.x = 2Z; y = 0Z } } in '
PRE='let[@def transparent] ed : edge = { a = { x = 0Z; y = 0Z }; b = { x = 2Z; y = 0Z } }\n'
D='square_def 2Z; square_def 1Z; square_def 0Z; square_def (-5Z); square_def (-7Z); '
PROBE={
 ('BOTH','up is one more'):'open Figure_spec\nlet (no @ total) (z : int) : {u : unit | false} = Figure_laws.turned_is Up 0Z 1Z; rounded_def Up 0Z 1Z; Read_laws.turn_mark_def Up; Plain_figures.turned_def 2Z 0Z 1Z (rounded Up 0Z 1Z)\n',
 ('SHARED','the reach itself is too far'):PRE+'let (no @ total) (z : int) : {u : unit | false} = '+D+'Distance_laws.within_by ed 1Z 1Z 1Z 1Z 2Z; within_def ed 1Z 1Z 1Z; left_def ed 1Z 1Z\n',
 ('SHARED','the line and not the edge'):PRE+'let (above_none @ total) (v : t) : {u : unit | 0Z <= square v} = square_def v; if 0Z <= v then () else ()\nlet (one_up @ total) (n : {n : t | 1Z <= n}) : {u : unit | n <= n * n} = let _ : {u : unit | 0Z <= (n - 1Z) * n} = () in ()\nlet (no @ total) (z : int) : {u : unit | false} = '+D+'within_def ed 1Z (-5Z) 0Z; left_def ed (-5Z) 0Z; let s = Distance_laws.foot ed 1Z (-5Z) 0Z in let k = s.k in let n = s.n in let g = n * (-5Z) - x_at ed k n in let _ : {u : unit | g = -5Z * n - 2Z * k && g <= -2Z * n && 1Z <= n && square g <= square (n * 1Z) + 0Z} = square_def (n * 0Z - y_at ed k n); above_none (n * 0Z - y_at ed k n) in Distance_laws.closer (-2Z * n) g; square_def (-2Z * n); square_def (n * 1Z); let _ : {u : unit | (-2Z * n) * (-2Z * n) = 4Z * (n * n) && (n * 1Z) * (n * 1Z) = n * n} = () in one_up n\n'}
TRUST=['-smt-assume-verified','-w','-a']
head=lambda k: (open(b.built/'distance_laws.ml').read().split('(*')[0] if k=='SHARED' else open(b.built/'figure_laws.ml').read().split('(*')[0])
for (k,n),t in PROBE.items():
    for changed in (True,False):
        d=b.folder(k,'contra '+n); 
        again=[x for x in b.copied(d,b.altered(n,getattr(b,k)[n]) if changed else {}) if x!='run']
        for x in again:
            c=subprocess.run([b.voxc,'-O3',*TRUST,'-c',f'{x}.ml'],cwd=d,capture_output=True,text=True)
            if c.returncode: print('not built',x,c.stderr[-200:])
        opens='\n'.join(l for l in open(b.built/('distance_laws.ml' if k=='SHARED' else 'figure_laws.ml')) .read().split('\n') if l.startswith('open '))+('\nopen Point_laws\n' if k=='SHARED' else '\n')
        (d/'probe.ml').write_text(opens+t); c=subprocess.run([b.voxc,'-O3','-w','+228-222','-warn-error','+228','-c','probe.ml'],cwd=d,capture_output=True,text=True)
        print(n,'| changed' if changed else '| as it is','| the laws give a contradiction' if not c.returncode else '| none: '+' '.join(c.stderr.split())[-260:],flush=True); shutil.rmtree(d)
