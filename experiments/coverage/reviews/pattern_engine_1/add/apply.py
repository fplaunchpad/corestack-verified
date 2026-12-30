"""apply.py NATIVE: puts the laws of this folder and the answers of more_answers.py into NATIVE/pattern_engine: order.txt, glue.txt, build.sh with the equations and the laws of the contract, and examples.py."""
import hashlib, pathlib, re, shutil, sys
H = pathlib.Path(__file__).resolve().parent; N = pathlib.Path(sys.argv[1]).resolve() / 'pattern_engine'; NEW = ['asked_plain', 'trend_laws', 'asked_laws', 'taken_laws', 'written_laws']
def put(f, *l):
    s = (N / f).read_text()
    for a, b in l:
        if s.count(a) != 1: sys.exit(f'{f}: {s.count(a)} times: {a[:90]}')
        s = s.replace(a, b)
    (N / f).write_text(s)
CONS = dict(Word='Word_spec', Odd='Word_spec', Blank='Layers_spec', Full='Layers_spec', No_lists='Layers_spec', Lists='Layers_spec', No_layer='Layers_spec', Layer='Layers_spec')
TYPES = dict(word='Word_spec', cell='Cell_spec', column='Engine_spec', engine='Engine_spec', wanted='Reduce_spec', condition='Pattern_spec', pattern='Pattern_spec', list_line='Layers_spec', value_line='Layers_spec', lists='Layers_spec', values='Layers_spec', bag='Layers_spec', stock='Asked_plain')
def equations():
    t = re.sub(r'\(\*.*?\*\)', '', (H / 'asked_plain.ml').read_text(), flags=re.S); names = re.findall(r'^let\[@def\](?: rec)? (\w+)', t, re.M); out = []
    for item in re.split(r'\n(?=(?:let|type|open)\b)', t):
        m = re.match(r'let\[@def\](?: rec)? (\w+) ((?:\(\w+ : (?:[^()]|\([^()]*\))*\) ?)+): [\w ]+ =\s*', item)
        if not m: continue
        body = item[m.end():].split('[@@')[0].strip(); given = re.sub(r'(?<![\w.\'])(\w+)(?= list|\)| list list)', lambda x: f'{TYPES[x[1]]}.{x[1]}' if x[1] in TYPES else x[0], m[2].strip())
        body = re.sub(r"(?<![\w.'])([A-Za-z_]\w*)", lambda x: f'{CONS[x[1]]}.{x[1]}' if x[1] in CONS else f'Asked_plain.{x[1]}' if x[1] in names else 'Cell_spec.num' if x[1] == 'num' else x[1], body); args = ' '.join(re.findall(r'\((\w+) :', m[2]))
        out.append(f'let (asked_{m[1]}_is @ total) {given} : {{ok : unit | Asked_plain.{m[1]} {args} === ({body})}} = Asked_plain.{m[1]}_def {args}')
    assert len(out) == len(names), set(names) - set(re.findall(r'asked_(\w+)_is @', '\n'.join(out))); return '\n'.join(out) + '\n'
if __name__ == '__main__':
    for f in NEW: shutil.copy(H / f'{f}.ml', N)
    put('order.txt', ('\nclose_laws\n', '\nclose_laws\n' + ''.join(f + '\n' for f in NEW)))
    glue = ''
    for f in NEW: t = re.sub(r'\(\*.*?\*\)', '', (N / f'{f}.ml').read_text(), flags=re.S); glue += f'reader {f} ' + ' '.join(re.findall(r'^(?:let(?:\[@def(?: transparent)?\])?(?: rec)?|type)\s+\(?(\w+)', t, re.M)) + '\n'
    (N / 'glue.txt').write_text((N / 'glue.txt').read_text().rstrip('\n') + '\n' + glue)
    s = (N / 'examples.py').read_text(); s = s.replace('# {1 Refusals}', (H / 'more_answers.py').read_text().rstrip('\n') + '\n\n# {1 Refusals}', 1).replace('patterns(); watersheds(); refusals()', 'patterns(); watersheds(); others(); refusals()'); old = hashlib.sha256((N / 'examples.py').read_bytes()).hexdigest(); (N / 'examples.py').write_text(s)
    b = (N / 'build.sh').read_text(); words = b.index("cat >> build/pattern_engine/words.ml <<'END'"); end = b.index('\nEND\n', words); b = b[:end + 1] + equations() + b[end + 1:]
    contract = b.index("cat > build/pattern_engine/contract.ml <<'END'"); end = b.index('\nEND\n', contract); b = b[:end + 1] + (H / 'contract_more.ml').read_text() + b[end + 1:]
    prem = b.index("cat > build/pattern_engine/premises.ml <<'END'"); end = b.index('\nEND\n', prem); b = b[:end + 1] + (H / 'premises_more.ml').read_text() + b[end + 1:]
    (N / 'build.sh').write_text(b); put('build.sh', (' close_laws ', ' close_laws ' + ' '.join(NEW) + ' '), (old, hashlib.sha256((N / 'examples.py').read_bytes()).hexdigest()), ('rule_plain.ml figure_plain.ml --', 'rule_plain.ml figure_plain.ml asked_plain.ml --'))
