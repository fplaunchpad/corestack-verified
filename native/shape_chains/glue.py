#!/usr/bin/env python3
"""glue.py: adds up which lines of the .ml files of this folder are only there to join finished steps, by the kinds in glue.txt. There each function and each type stands
once, behind its kind and its file:
  new      the calculation of the rule itself, which no finished step had, and laws about its answers
  again    a finished step said or proved again, as its text did not fit
  quick    a quicker way to what a finished definition gives
  glue     reads the line, hands on, puts into the answer, refuses
Which kind a function has is a judgement, made by hand. Lines are those without blanks and comments, without the lines that open a file. Ends with 1 when a function is
not listed, is listed twice, or is not there."""
import pathlib, re, sys
D = pathlib.Path(__file__).resolve().parent; KINDS = ('new', 'again', 'quick', 'glue'); SIDES = ('definition', 'second statement', 'laws', 'code')
def side(m): return 'code' if m in ('index', 'quick_area', 'areas_code', 'villages_code') else 'laws' if m.endswith('_laws') or m in ('answer_plain', 'kept_plain') else 'second statement' if m.endswith('_plain') else 'definition'
def functions(m):
    t = re.sub(r'\(\*.*?\*\)', '', (D / f'{m}.ml').read_text(), flags=re.S)
    for x in re.split(r'\n(?=let|type|open)', '\n' + t):
        n = sum(bool(l.strip()) for l in x.split('\n')); h = re.match(r'\s*(?:let(?:\[@def\])?(?: rec)?|type(?: .\w+)?)\s+\(?(\w+)', x)
        if n and h: yield h[1], n
        elif n and not x.strip().startswith('open'): sys.exit(f'{m}: no function: {x[:60]}')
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
    for s in SIDES: print(f'{s:18}' + ''.join(f'{total[s, k]:8}' for k in KINDS))
    sums = {k: sum(total[s, k] for s in SIDES) for k in KINDS}; all_ = sum(sums.values())
    print(f'{"together":18}' + ''.join(f'{sums[k]:8}' for k in KINDS)); print(f'{sums["glue"]} of {all_} lines are glue, {100 * sums["glue"] / all_:.0f}%'); sys.exit(bad > 0)
