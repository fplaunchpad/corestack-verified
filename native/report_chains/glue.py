#!/usr/bin/env python3
"""glue.py [FOLDER]: adds up which lines of the .ml files of this folder, or of FOLDER beside it, are only there to join finished steps, by the kinds in its glue.txt.
There each function stands once, behind its kind and its file:
  new      the calculation of the rule itself, which no finished step had
  again    said or proved again, as the finished text did not fit
  reader   how the final figures lie, for a reader
  frame    glue that reads the question, refuses it and writes the answer, as each program does
  join     glue between two steps: hands the result of one to the next, or proves that it fits
Which kind a function has is a judgement, made by hand. Lines are those without blanks and comments, and the lines that open a file are left out. Ends with 1 when a
function is not listed, is listed twice, or is not there."""
import pathlib, re, sys
D = pathlib.Path(__file__).resolve().parent.parent / (sys.argv[1] if sys.argv[1:] else 'report_chains'); KINDS = ('new', 'again', 'reader', 'frame', 'join'); SIDES = ('definition', 'second statement', 'laws', 'code')
CODE = ('quick_homes', 'quick_marked', 'chain_index', 'chain_program', 'index')
def side(m): return 'code' if m in CODE else 'laws' if m.endswith(('_laws', '_whole')) else 'second statement' if m.endswith('_plain') else 'definition'
def functions(m):
    """The functions and types of a file with their lines."""
    t = re.sub(r'\(\*.*?\*\)', '', (D / f'{m}.ml').read_text(), flags=re.S)
    for x in re.split(r'\n(?=let|type|open|module)', '\n' + t):
        n = sum(bool(l.strip()) for l in x.split('\n')); h = re.match(r'\s*(?:let(?:\[@def(?: transparent)?\])?(?: rec)?|type)\s+\(?(\w+)', x)
        if n and h: yield h[1], n
        elif n and not x.strip().startswith(('open', 'module')): sys.exit(f'{m}: no function: {x[:60]}')
def count():
    kind, bad = {}, 0; total = {(s, k): 0 for s in SIDES for k in KINDS}
    for l in (D / 'glue.txt').read_text().splitlines():
        k, m, *names = l.split()
        for f in names: bad += (m, f) in kind or k not in KINDS; kind[m, f] = k
    for m in [m for m in (D / 'order.txt').read_text().split() if '/' not in m]:
        for f, n in functions(m):
            k = kind.pop((m, f), None)
            if k is None: print('not listed:', m, f); bad += 1
            else: total[side(m), k] += n
    if kind: print('not there:', kind); bad += 1
    return total, bad
if __name__ == '__main__':
    total, bad = count(); print(f'{"":18}' + ''.join(f'{k:>8}' for k in KINDS))
    for s in SIDES:
        if any(total[s, k] for k in KINDS): print(f'{s:18}' + ''.join(f'{total[s, k]:8}' for k in KINDS))
    sums = {k: sum(total[s, k] for s in SIDES) for k in KINDS}; rest = sum(sums.values()) - sums['reader']
    print(f'{"together":18}' + ''.join(f'{sums[k]:8}' for k in KINDS)); glue = sums['frame'] + sums['join']; print(f'{glue} of {rest} lines are glue, {100 * glue / rest:.0f}%: {sums["frame"]} for the frame and {sums["join"]} that join steps, without the {sums["reader"]} for a reader'); sys.exit(bad > 0)
