"""Code that vox2lean.py must refuse, because a name could mean something else in OCaml
than in Lean, or because it has no translation. Then code that it must translate."""
import os, pathlib, subprocess, sys, tempfile
here = pathlib.Path(__file__).parent.resolve()
VOX = os.environ.get('VOX', str(here/'../../.tools/vox/_install/bin/ocamlopt'))
F = 'let[@def] f (x : int) = '
STOP = {
 'a new +': 'let (+) (a : int) (b : int) = a * b\n' + F + 'x + 2',
 'a new >=': 'let[@inline] (( >= ) @ total) (a : int) (b : int) : {r : bool | r = (a > b)} = a > b\n' + F + 'if x >= 2 then 1 else 0',
 'a new &&': 'let (&&) (a : bool) (b : bool) = true\n' + F + 'if 0 < x && x < 1 then 1 else 0',
 'an own module Int': 'module Int = struct module Refined = struct let div (n : int) (m : int) = 0 end end\n' + F + 'Int.Refined.div x 5',
 'an open': 'open Stdlib\n' + F + 'x + 2',
 'an include': 'include Stdlib\n' + F + 'x + 2',
 'an external': 'external g : int -> int = "g"\n' + F + 'x + 2',
 'a value of a module': F + 'M.x',
 'a value outside': 'let y = 5\n' + F + 'x + y',
 'a name of Lean': 'let default = 5\n' + F + 'x + default',
 'an own wrap': 'let[@def] wrap (x : int) = 5\n' + F + 'x + 1',
 'a local wrap': F + 'let wrap : int = 5 in x + wrap',
 'an own length': 'let[@def] length (l : int iarray) = 5\n' + F + 'x + 1',
 'a name bound twice': 'let[@def] g (x : int) = x\nlet g (x : int) = 7\n' + F + 'g x',
 'a call of an argument': 'let[@def] g (x : int) = x\nlet[@def] f (g : int) = g g',
 'an array that is changed': 'let t = Iarray.map (fun x -> x * 2) [: 1; 2 :]',
 'one of two arrays': 'let t = if true then [: 1 :] else [: 2 :]',
 'an array that is not used': 'let t = let u = [: 9 :] in [: 1 :]',
 'a constructor with an argument': 'type t = A of string | B\n' + F + 'x + 1',
 'a constructor of two types': 'type t = A | B\ntype u = B | C\n' + F + 'x + 1',
 'a remainder': F + 'x mod 5',
 'a wildcard': 'type t = A | B\nlet[@def] f (x : t) = match x with A -> 1 | _ -> 2',
 'a label': 'let[@def] g (x : int) = x\n' + F + 'g ~x',
}
GOOD = {
 'a sum': (F + 'x + 2', '(wrap (x + 2))'),
 'a local name twice': (F + 'let y : int = x in let y : int = y + 1 in y', '(let y := x; (let y := (wrap (y + 1)); y))'),
 'an argument with the name of a function': ('let[@def] g (x : int) = x\nlet[@def] f (g : int) = g + 1', '(wrap (g + 1))'),
 'a table': ('let t : int iarray = [: 1; 2 :]', '[1, 2]'),
}
bad = 0
with tempfile.TemporaryDirectory() as t:
    def run(s):
        (pathlib.Path(t)/'a.ml').write_text(s + '\n')
        return subprocess.run([sys.executable, str(here/'vox2lean.py'), VOX, 'T', f'{t}/a.ml'], capture_output=True, text=True)
    for n, s in STOP.items():
        r = run(s); ok = r.returncode and 'Unknown' in r.stderr; bad += not ok
        if not ok: print('NOT REFUSED' if not r.returncode else 'OTHER ERROR', n, r.stdout[-200:], r.stderr[-300:])
    for n, (s, want) in GOOD.items():
        r = run(s); ok = not r.returncode and want in r.stdout; bad += not ok
        if not ok: print('WRONG', n, r.stdout[-200:], r.stderr[-300:])
print(f'vox2lean: {len(STOP)} refused and {len(GOOD)} translated as expected' if not bad else f'{bad} wrong'); sys.exit(bad > 0)
