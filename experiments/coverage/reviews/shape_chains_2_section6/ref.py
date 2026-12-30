import sys, os; sys.argv = ['x', '../copy/native/shape_chains_2']; import alike
N = os.environ['N']
R = f"""import sys; sys.path[:0] = ['{os.path.abspath('../copy/native/shape_chains_2')}', '{os.path.abspath('../copy/reference/shape_chains')}']
import model
sys.path.insert(0, '.')
import importlib.util as u; s = u.spec_from_file_location('model', 'model.py'); m = u.module_from_spec(s); s.loader.exec_module(m)
import against_reference as g
l = [(q, a) for q, _, a in g.made_up.made(4, {N}, 'rivers')]; b = [q for q, a in l if m.shape_chains(g.asked(q)) != g.wanted(q, a)]
print(len(b), 'of', len(l), 'of reference/shape_chains')"""
alike.RUN = R
for n in ('none (control)', 'an edge with both ends in the outline is all in', 'a share below a millionth is 0', 'a share is rounded to 10^-9', 'a line has 1,000 parts at most', 'a part that is a closed ring is skipped', 'na. is no name', 'the word nadi at the end goes', 'an area below 10 square metres is 0', 'a ring of a polygon has 64 corners at most', 'an area is 1,000 square km at most', 'a polygon below a millionth of the outline is 0'): print(n, '|', alike.run(n), flush=True)
