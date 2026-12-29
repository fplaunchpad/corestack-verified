"""Five questions that examples.py lacks, worked out by hand from the rule: more_examples.py PROGRAM ... Each shows a change of group (b) that no example shows."""
import subprocess,sys,pathlib
H=pathlib.Path(__file__).parent; M='-1000000000000'
E=[('b09, NA is a name like others','52 0 0 0 0 1 1 1 1 97 1 1 1 2 78 65','0 0 0 0 0 1 1'),
('b11, skip with one known of 1,001','8 1 0 0 0 1 1001 5'+(' '+M)*1000+' 0','0 50 0 50 0 50 0 1 1001'),
('b12, each: a stated area of 0 is known','7 1 2 10 0 1 1 1 0 500 1 1 1 0','0 0 0 0 0 0 0'),
('b14, once: village 999999 twice','6 0 1 0 0 1 2 999999 7 999999 7 1 1 999999 10 5 1 1','0 7 2 1 1 10 0 1 5 0 1 1 0 0 0'),
('b15, a half with a divisor of 1,000','8 1 0 0 0 1 1000 50'+' 0'*999+' 0','0 0 0 500 0 1 0 1000 1000')]
for p in sys.argv[1:]:
    (H/'e.in').write_text(''.join(q+'\n' for _,q,_ in E)); subprocess.run([p,H/'e.in',H/'e.out'],check=True,capture_output=True); g=(H/'e.out').read_text().splitlines()
    print(p,'as by hand' if all(a==w for a,(_,_,w) in zip(g,E)) else '',[(n,a) for a,(n,_,w) in zip(g,E) if a!=w])
