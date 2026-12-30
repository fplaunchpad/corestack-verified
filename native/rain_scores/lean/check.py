"""Checks the proofs about ../bounds_spec.ml and ../proved_spec.ml: python3 -I lean/check.py [keep] [program=PATH] [NAME=PATH ...]. Takes no network, and needs 12 GB of free disk
for a while, and the program that ../build.sh makes.
Everything that is not said here is done by ../../spei/lean/check.py, which has a checksum: how Lean and Mathlib are found, what a file of the proofs may not say, and
how Look.lean reads the compiled files. Asked.lean says what has to be proved and has the checksum of the text that was read.
The definitions are ../bounds_spec.ml, ../proved_spec.ml and ../../spei/curve_spec.ml, written in Lean by translate.py. Of native/spei the proofs about the logarithm and the normal
distribution are used unchanged, and of native/gamma those about the gamma distribution. Rain.lean has the series, Bell.lean the normal distribution, Series.lean and
Height.lean the logarithm of the gamma distribution, Shape.lean the shape, Closing.lean the answer, and Reader.lean that there is one answer only, and the laws
for a reader.
At the end the translated definitions are worked out for the examples of rule_7.md, so that a definition by which no index is the answer is seen, and for 300 made-up questions
whose answers the built program gives. That is a test that the translation says what the program does."""
import hashlib, pathlib, random, re, shutil, subprocess, sys, tempfile, types
here = pathlib.Path(__file__).resolve().parent; root = here.parents[2]; other = root/'native/spei/lean/check.py'
CHECK = '2694efb70ee4eb4f2cfcb77660009deedb1ebea0fa5a2898d937b60663bb6377'
ASKED = '7a62ade2b6726a253e6d9e4ca9f9e97adf71d2b50ffd0ea825c2d09249d774e6'
MATHLIB = '074e5a1db9abce26ee3ddece0f356512b66ad6a3f44f107d1b3c54571a3f1db3'
STATEMENTS = ['Asked.' + s for s in 'question_right normal_right gamma_right answer_right one_right more_right dry_right times_right vox_right'.split()]
GAMMA = 'd24614898a66108837d1b14340643349b696df60e566abda0923f750af0ee94f'
SPEI = {'Parts': '023b048e389e78a809397d105652b5d958b9cc3e170bd4fb2809cdb413f79169', 'Sine': 'eda356129bfda8666b93a727ebcf4fc387c17ec658d04ce2a5c741a5a6a9f283',
        'Normal': '17fee52f674140dd2fae2f6911b2f6fd541b5553b6b1f4631be3ee28c2220278', 'Edge': '3b3c6727ebe4d0d47b0536a07e3a958df622eab409a2dee9177c5344f81ddefb'}
# From section 5 of rule_7.md, with a = 100 and b = 1: the past totals, the total of the window, and the index.
EXAMPLES = [([10, 20, 30], 5, -246), ([10, 20, 30], 10, -129), ([10, 20, 30], 20, 14), ([10, 20, 30], 30, 115), ([10, 20, 30], 60, 324), ([10, 20, 30], 10**7, 475), ([10, 20, 30], 0, -475),
            ([0, 10, 20, 30], 5, -66), ([0, 10, 20, 30], 10, -46), ([0, 10, 20, 30], 20, 43), ([0, 10, 20, 30], 30, 132), ([0, 10, 20, 30], 60, 332), ([0, 10, 20, 30], 0, -67),
            ([0, 0, 0, 10, 20, 30], 0, 0)]
def tried(m, folder):
    """What is wrong with the definitions at the examples: the index is the answer and its neighbours are not."""
    rows = ', '.join(f'({past}, ({x} : Int), ({k} : Int))' for past, x, k in EXAMPLES)
    (folder/'Tried.lean').write_text(f'import Defs\ndef rows : List (List Int × Int × Int) := [{rows}]\n'
        'def main : IO Unit := for (l, x, k) in rows do\n  IO.println s!"{Spei.Vox.is_question 100 1 x l} {Spei.Vox.is_answer 100 1 x l k 0} {Spei.Vox.is_answer 100 1 x l (k - 1) 0} {Spei.Vox.is_answer 100 1 x l (k + 1) 0}"\n')
    good, text = m['lean'](folder, '--run', 'Tried.lean')
    return '' if good and text.split('\n') == ['true true false false'] * len(EXAMPLES) + [''] else 'the definitions do not give the examples: ' + text[-600:]
def made_up(m, program, folder):
    """The same for made-up questions and the answers of the program: the index is an answer and its neighbours are none, and reason 5 is one where it is given."""
    r = random.Random(4); asked = []
    for i in range(300):
        n = r.choice((3, 4, 7, 12, 44)); top = r.choice((30, 3000, 300_000, 10**7)); f = (lambda: 10**6 + r.randint(-9, 9)) if i % 10 == 0 else lambda: max(0, r.randint(-top // r.choice((3, 1000)), top)); past = [f() for _ in range(n)]
        if len({p for p in past if p}) > 1: asked.append((past, r.choice((0, f(), f(), f(), past[0])), *r.choice(((100, 1), (100, 1), (1000, 1), (7, 3), (3, 100), (10**9, 10**6)))))
    line = lambda past, x, a, b: ' '.join(map(str, [4, 2, 0, 0, a, b, len(past), len(past) + 1, len(past), *(v for i in range(len(past)) for v in (i, i + 1)), 1, 1, len(past) + 1, *(v for i, p in enumerate([*past, x]) for v in (i, p))]))
    with tempfile.TemporaryDirectory(prefix='rain-') as t:
        i, o = pathlib.Path(t)/'in', pathlib.Path(t)/'out'; i.write_text(''.join(line(*q) + '\n' for q in asked)); subprocess.run([str(program), i, o], check=True, capture_output=True, timeout=600); given = [l.split() for l in o.read_text().split('\n')[:-1]]
    known = [(q, int(g[1]) if g[1] != 'M' else 0, int(g[2])) for q, g in zip(asked, given, strict=True) if g[2] in '05']
    if len(known) < 200 or not 10 <= sum(w == 5 for _, _, w in known) <= 60: return f'the program answers {len(known)} of the made-up questions', 0
    (folder/'Made.txt').write_text(''.join(' '.join(map(str, [a, b, x, k, w, *past])) + '\n' for (past, x, a, b), k, w in known))
    (folder/'Made.lean').write_text('import Defs\ndef main : IO Unit := do\n  for line in (← IO.FS.readFile "Made.txt").splitOn "\\n" do\n    match (line.splitOn " ").filterMap String.toInt? with\n    | a :: b :: x :: k :: w :: l =>\n'
        '      let f := fun j => Spei.Vox.is_answer a b x l j 0\n      IO.println s!"{w} {Spei.Vox.is_question a b x l} {Spei.Vox.is_answer a b x l k w} {if w == 5 then Spei.Vox.no_shape x l else f (k - 1) || f (k + 1)}"\n    | _ => pure ()\n')
    good, text = m['lean'](folder, '--run', 'Made.lean'); want = [f'{w} true true {"true" if w == 5 else "false"}' for _, _, w in known]
    return ('' if good and text.split('\n') == [*want, ''] else 'the definitions do not give the answers of the program: ' + text[-600:]), len(known)
def loaded():
    """The names of the check of native/spei, with the files and the statements of this folder in the place of its own."""
    text = other.read_text(); assert hashlib.sha256(text.encode()).hexdigest() == CHECK, 'native/spei/lean/check.py is another one than the text that was read'
    spaces = r'\bnamespace\s+(?!Spei\b)'; assert text.count(spaces) == 1
    m = {'__name__': 'spei_check', '__file__': str(here/'check.py')}
    exec(compile(text.replace(spaces, r'\bnamespace\s+(?!(?:Spei|Rain|Gamma)\b)'), str(other), 'exec'), m)
    m['subprocess'] = types.SimpleNamespace(run=lambda *a, **k: subprocess.run(*a, **({'timeout': 1800} | k)))      # no step waits for ever
    spei, gamma = root/'native/spei/lean', root/'native/gamma/lean'
    files = {'Asked': here, 'Parts': spei, 'Sine': spei, 'Normal': spei, 'Edge': spei, 'Gamma': gamma, 'Rain': here, 'Bell': here, 'Series': here, 'Height': here, 'Shape': here, 'Closing': here, 'Reader': here, 'Results': here}
    built = root/'native/build/rain_scores_lean'
    m.update(built=built, to=built/'mathlib', ASKED=ASKED, MATHLIB=MATHLIB, STATEMENTS=STATEMENTS, FILES={f: p/f'{f}.lean' for f, p in files.items()},
             PROOFS=tuple(f for f in files if f not in ('Asked', 'Results')), SPECS=[str(root/'native/spei/curve_spec.ml'), 'bounds_spec.ml', 'proved_spec.ml'])
    for f, s in SPEI.items(): assert m['sum_of'](spei/f'{f}.lean') == s, f'{f}.lean of native/spei is another one'
    assert m['sum_of'](gamma/'Gamma.lean') == GAMMA, 'Gamma.lean of native/gamma is another one'
    return m
if __name__ == '__main__':
    m = loaded(); given = {k: pathlib.Path(v) for k, _, v in (a.partition('=') for a in sys.argv[1:]) if v}
    program = given.pop('program', root/'native/build/rain_scores/rain_scores')
    if not program.exists(): sys.exit(f'no program {program}: build.sh makes it\nFAILED')
    if (sum_ := m['known_lean']()) != m['LEAN']: sys.exit(f'not the known Lean: {sum_}\nFAILED')
    if m['sum_of'](m['VOX']) != m['READER'] and m['os'].environ.get('OTHER_VOX') != '1': sys.exit('not the known compiler\nFAILED')
    if m['sum_of'](m['look']) != m['LOOK'] or m['sum_of'](root/'native/lean/vox2lean.py') != m['READER2']: sys.exit('Look.lean or vox2lean.py is another one than the text that was read\nFAILED')
    if not (m['to']/'done').exists() and shutil.disk_usage(root).free < 12 * 10**9: sys.exit('less than 12 GB are free: Mathlib is not unpacked')
    work = given.get('out', m['built']/'lean'); m['unpack'](); wrong = m['check'](given, work); wrong = wrong or tried(m, work); count = 0
    if not wrong: wrong, count = made_up(m, program, work)
    if not wrong and m['known_lean']() != m['LEAN']: wrong = 'a file of the proofs has changed Lean'
    mathlib = m['checksum'](m['to'], '.lake/**/*.olean*'); print('Mathlib', mathlib, '' if mathlib == MATHLIB else '\nMathlib is another one than the known one')
    if 'keep' not in sys.argv: shutil.rmtree(m['to'])
    if wrong: print(wrong)
    print('FAILED' if wrong else f'{len(STATEMENTS)} results proved, {len(EXAMPLES)} examples right, {count} answers of the program right'); sys.exit(bool(wrong))
