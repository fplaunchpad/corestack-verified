"""whole_answer.ml against each changed program, where the extra condition is written out for the solver (rare_line_def), so that a refusal is one of the statement and not of a missing hint."""
import mutants as m, subprocess, re, os
from concurrent.futures import ThreadPoolExecutor
t = (m.here/'whole_answer.ml').read_text()
def one(n):
    d = m.built/'m'/n; u = t
    if n[0] == 'r': u = m.sub(u, ('Question_spec.reply_def l;', 'Question_spec.reply_def l; Question_spec.rare_line_def l;'), ('Question_spec.reply_def q;', 'Question_spec.reply_def q; Question_spec.rare_line_def q;'))
    (d/'whole_answer.ml').write_text(u); out = []
    r = subprocess.run([m.native/'areas/voxc', *m.STRICT, '-c', 'whole_answer.ml'], cwd=d, capture_output=True, text=True, env=os.environ | {'VOX': str(m.native.parent/'.tools/vox/_install/bin/ocamlopt')}); l = ' '.join((r.stdout+r.stderr).split()); w = re.search(r'line (\d+)', l)
    law = '' if not w else next(x[1] for y in reversed(u.split('\n')[:int(w[1])]) if (x := re.match(r'let (?:rec )?\((\w+)', y)))
    return f'{n}: '+('HOLDS' if not r.returncode else f'refused in {law}: '+(re.search(r'Error: (.*?)File', l) or re.search('(.*)', l))[1][:330])
with ThreadPoolExecutor(10) as p:
    for x in p.map(one, sorted(m.M)): print(x)
