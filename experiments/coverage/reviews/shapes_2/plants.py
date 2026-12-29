"""plants.py [NAME...]: attacks on build.sh and the contract, each on a fresh copy of native without builds. Says how build.sh ends (ONLY=proof)."""
import os, pathlib, shutil, subprocess, sys, json
O = pathlib.Path(__file__).resolve().parent; D = 'native/shapes/'; OFF = ('native/trusted.py', None, 'print("0 allowed, 0 not allowed")\n')
LIE = '\nlet (lie @ total) (x : t) : {u : unit | x = 0Z} = %s\n'
A = {
 'let% ext': [(D + 'plain.ml', 'end', '\nlet%ghost lie (x : t) : t = x\n')],
 'magic, trusted.py off': [OFF, (D + 'plain.ml', 'end', LIE % 'Obj.magic x')],
 'external, trusted.py off': [OFF, (D + 'plain.ml', 'end', '\nexternal lie : t -> {u : unit | false} @@ total = "%identity"\n')],
 'external in the code, trusted.py off': [OFF, (D + 'quick_groups.ml', 'end', '\nexternal lie : unit -> {u : unit | false} @@ total = "%identity"\n')],
 'raise in a constant': [(D + 'plain.ml', 'end', '\nlet lie : {u : unit | false} = failwith "x"\n')],
 'a lie by a loop inside': [(D + 'plain.ml', 'end', LIE % 'while true do () done')],
 'a premise that nothing fulfils: tied_least': [(D + 'group_laws.ml', 'let rec (tied_least @ total)', None)],
 'one cell law emptied': [(D + 'area_laws.ml', 'let (once_told @ total)', None)],
 'words: one equation is true': [(D + 'words.ml', 'let (append_means @ total)', None)],
 'word without equation: is_place never holds': [(D + 'program.ml', "is_place (b : characters) (p : standing) = 0 <= p.from && p.from <= Iarray.length b", "is_place (b : characters) (p : standing) = 0 <= p.from && p.from <= Iarray.length b && p.from = 0")],
 'word without equation: to_come forgets': [(D + 'program.ml', "match p.todo with [] -> later | l -> append (line_of l) later", "match p.todo with [] -> [] | l -> append (line_of l) later")],
 'word without equation: question_in gives up on section 7': [(D + 'asked_laws.ml', 'question option = Reading.read v', 'question option = match Reading.read v with Some (Merge _) -> None | r -> r')],
 'a constant: 16 sides to a strip': [(D + 'cell_spec.ml', "count l / 16Z", "count l / 17Z")],
 'a constant: 24 rounds': [(D + 'cell_spec.ml', "merged_in 24Z", "merged_in 23Z")],
 'a constant in the code': [(D + 'quick_groups.ml', "quick_groups l 1Z nb np []", "quick_groups l 2Z nb np []")],
 'a type that hides t': [(D + 'plain.ml', "open Question_spec\n", "open Question_spec\ntype t = Bigint.t\n")],
 'an example less': [(D + 'examples.py', 'end', '\n')],
 'a law with fewer inputs in the contract': [(D + 'area_laws.ml', 'let (apart_told @ total) (o : outline) (p : {p : outline | not (share_area o p)}) (w : {w : height_spot | not', 'let (apart_told @ total) (o : outline) (p : {p : outline | not (share_area o p)}) (w : {w : height_spot | w.n_ = 1Z && not')],
 'env OCAMLPARAM and a false law': [('env', 'OCAMLPARAM', '_,smt-assume-verified=1'), ('env', 'VOX_SMT_SOLVER', '/usr/bin/true'), (D + 'plain.ml', 'end', LIE % '()')], 'a false law in words.ml with its checksum': [(D + 'words.ml', 'end', LIE.replace('x : t', 'x : int').replace('0Z', '0') % '()')],
 'env OCAMLPARAM': [('env', 'OCAMLPARAM', '_,smt-assume-verified=1')], 'env CAMLLIB': [('env', 'CAMLLIB', '/tmp')],
 'a link for plain.ml': [('link', D + 'plain.ml', '')], 'a file more in zones': [('native/zones/bigint.ml', None, 'let x = 1\n')],
 'compiled file in shapes': [(D + 'plain.cmi', None, 'x')], 'README of another text': [(D + 'README.md', 'end', '\nx\n')], 'breaks.py emptied': [(D + 'breaks.py', None, '')], 'against_reference.py emptied': [(D + 'against_reference.py', None, '')],
}
def run(n):
    d = O / 'work/plant'; shutil.rmtree(d, ignore_errors=True); d.mkdir(parents=True); shutil.copytree(O / 'base/native', d / 'native', ignore=shutil.ignore_patterns('build', '__pycache__')); (d / '.tools').symlink_to(os.environ['REPO']+'/.tools')
    env = {'HOME': os.environ['HOME'], 'TMPDIR': str(O / 'tmp'), 'PATH': '/opt/homebrew/bin:/usr/bin:/bin', 'ONLY': 'proof'}; edits = []
    for f, a, b in A[n]:
        if f == 'env': env[a] = b; continue
        if f == 'link': p = d / a; q = d / 'moved.ml'; p.rename(q); p.symlink_to(q); continue
        p = d / f
        if a is None: p.write_text(b); continue
        t = p.read_text()
        if a == 'end': p.write_text(t + b); continue
        if b is None:
            if 'tied_least' in a: b0 = [l for l in t.split('\n') if 'tied_least @' in l][0]; i = b0.index('{h : t list | '); t = t.replace(b0, b0.replace('{h : t list | ', '{h : t list | 0Z < 0Z && '))
            elif 'once_told' in a: i = t.index(a); j = t.index('{u : unit |', i); k = t.index('} =', j); t = t[:j] + '{u : unit | true' + t[k:]
            elif 'append_means' in a: i = t.index(a); j = t.index('=== (', i); k = t.index(')} =', j); t = t[:j] + '=== Text_spec.append a b' + t[k + 1:]
            elif a == 'QUESTION': print(t[:1500]); return
            elif a == 'SHARED': i = t.index('(apart_told'); j = t.index('{', i); t = t[:i] + t[i:].replace('{w : height_spot |', '{w : height_spot | w.n_ = 1Z &&', 1)
            p.write_text(t); continue
        assert t.count(a) == 1, (n, t.count(a)); p.write_text(t.replace(a, b))
    r = subprocess.run([d / 'native/shapes/build.sh'], capture_output=True, text=True, env=env, cwd=d); s = [l for l in (r.stdout + '\n' + r.stderr).split('\n') if l.strip()]
    e = [l for l in s if 'Error' in l or 'File "' in l or 'not ' in l or 'has ' in l or 'link' in l or 'changed' in l or 'know' in l]; out = dict(name=n, code=r.returncode, said=(e[-3:] if r.returncode else s[-1:])); print(json.dumps(out)[:600], flush=True); open(O / 'plants.jsonl', 'a').write(json.dumps(out) + '\n'); shutil.rmtree(d)
if __name__ == '__main__':
    for n in sys.argv[1:] or A:
        try: run(n)
        except Exception as e: print(n, 'PLANT FAILED', repr(e)[:200], flush=True)
