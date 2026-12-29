"""fix_examples.py EXAMPLES.PY: adds the questions of meaning2.py, a refusal beside another choice of the other arguments, and three with F = 0. Renew its checksum in build.sh."""
import sys,pathlib,importlib.util
O=pathlib.Path(__file__).resolve().parent; s=importlib.util.spec_from_file_location('k',O/'meaning2.py'); m=importlib.util.module_from_spec(s); s.loader.exec_module(m)
p=pathlib.Path(sys.argv[1]); t=p.read_text(); a='def ends():\n'; assert t.count(a)==1
l=[(c[4],int(c[5])) for c in m.C]+[('12 0 1000 0 0',12),('12 2 1000 0 0',11),('12 0 1000 0 0 1',2)]
p.write_text(t.replace(a,'TWO = [  # a value that is refused, beside each other choice for which it plays no part\n'+''.join(f'    ({x!r}, {r}),\n' for x,r in l)+']\n'+a).replace('rule(); table = rule_text();',"rule(); [ask('refused beside another choice', l[:40], l, r) for l, r in TWO]; table = rule_text();",1))
