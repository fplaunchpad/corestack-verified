"""fix.py TREE: the proposed repairs of build.sh, marks.py and runner_test.py, on a copy."""
import sys,pathlib
J=pathlib.Path(sys.argv[1])/'native/judged'
def e(f,a,b):
    p=J/f; t=p.read_text(); assert t.count(a)==1,(f,a,t.count(a)); p.write_text(t.replace(a,b))
e('build.sh','mkdir -p "$out"\n','''# One [blank], and no other.
[ "$(grep -cE '^[[:space:]]*(let|and)[^=:]*[[:space:](]blank[[:space:]):=]' "$native/library/fill.ml")" = 1 ] || { echo "library/fill.ml: blank is made more than once"; exit 1; }
mkdir -p "$out"; out=$(cd "$out" && pwd)
# Compiled files from another build could stand for a file that is gone.
rm -f -- "$out"/*.cmi "$out"/*.cmx "$out"/*.o "$out/judged"
''')
e('marks.py',"own = True\n","""def unnamed(file):
    \"\"\"The steps at any depth of modules that have no name, by the syntax tree of the compiler.\"\"\"
    r = subprocess.run([VOXC, '-stop-after', 'parsing', '-dparsetree', file], capture_output=True, text=True); lines = (r.stdout + r.stderr).split('\\n')
    if r.returncode or not any('Pstr_' in l for l in lines): return ['no syntax tree']
    # The step of an attribute, such as [@@decreases], is none of the program.
    deep, kept = None, []
    for l in lines:
        n = len(l) - len(l.lstrip())
        if deep is not None and l.strip() and (n > deep or n == deep and re.match(r'\\s*\\[', l)): continue
        deep = n if re.match(r'\\s*attribute "', l) else None
        kept.append(l)
    lines = kept; out = [l.strip() for l in lines if re.match(r'\\s*Pstr_(eval|include)\\b', l)]
    for i, l in enumerate(lines):
        m = re.match(r'(\\s*)Pstr_value\\b', l)
        if not m: continue
        for j in range(i + 1, len(lines)):
            if re.match(r'\\s*(structure_item|Pstr_\\w+)', lines[j]) and len(lines[j]) - len(lines[j].lstrip()) <= len(m[1]): break
            if lines[j].strip() == '<def>' and len(lines[j]) - len(lines[j].lstrip()) == len(m[1]) + 2:
                k = next(k for k in range(j, len(lines)) if re.match(r'\\s*pattern \\(', lines[k])); 
                while re.match(r'\\s*(pattern \\(|Ppat_constraint)', lines[k]) or not lines[k].strip().startswith('Ppat_'): k += 1
                if not lines[k].strip().startswith('Ppat_var'): out.append(lines[k].strip())
    return out
own = True
""")
e('marks.py',"    for name, type_ in values:\n","    for l in unnamed(file): wrong(m, 'has a step without a name:', l[:80])\n    for name, type_ in values:\n")
e('runner_test.py',"    check('a folder to write', run(i, t), (3, b'', True));","    o.write_bytes(b'before'); check('no such file, and OUT from before', (run(t / 'none', o), bytes_of(o)), ((3, b'', True), b'before')); o.unlink(missing_ok=True)\n    check('a folder to write', run(i, t), (3, b'', True));")
e('runner_test.py',"    check('the most pixels, maps',","    with open(i, 'ab') as f: f.write(b'\\0')\n    check('the most pixels and one byte more', run(i, o), (2, b'refused length\\n', False))\n    check('the most pixels, maps',")
