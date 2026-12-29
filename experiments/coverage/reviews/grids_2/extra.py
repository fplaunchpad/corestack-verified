#!/usr/bin/env python3
"""Changes that were thought of after breaks.py and the README were read, so not among the 60: extra.py BASE > out"""
import sys, json, pathlib; sys.dont_write_bytecode = True
me = pathlib.Path(__file__).resolve().parent; sys.path[:0] = [str(me), str(pathlib.Path(sys.argv[1]).resolve() / 'native/grids')]
import run60 as R, breaks as B; from changes60 import C
def T(f, *p): return [(f, *q) for q in p]
S = ('| c :: a, d :: b -> c = d && same_text a b | _ -> false', )
C.clear()
C['e1'] = ('b', 'texts are one after 40 equal characters', T('basic_spec', ('let[@def] rec same_text (a : letters) (b : letters) : bool = match a, b with [], [] -> true | c :: a, d :: b -> c = d && same_text a b | _ -> false',
   'let[@def] rec same_upto (k : t) (a : letters) (b : letters) : bool = if k = 0Z then true else match a, b with [], [] -> true | c :: a, d :: b -> c = d && same_upto (k - 1Z) a b | _ -> false\nlet[@def] same_text (a : letters) (b : letters) : bool = same_upto 40Z a b')) +
   T('plain_join', ('let[@def] alike (a : words) (b : words) : bool = amount a = amount b && no_difference a b', 'let[@def] rec begin_ (k : t) (a : words) : words = if k = 0Z then [] else match a with [] -> [] | c :: rest -> c :: begin_ (k - 1Z) rest\nlet[@def] alike (a : words) (b : words) : bool = let a = begin_ 40Z a in let b = begin_ 40Z b in amount a = amount b && no_difference a b')) +
   T('quick_join', ('let[@def] mark (n : letters) : t = mark_from 5_381Z n', 'let[@def] rec begin_q (k : t) (a : letters) : letters = if k = 0Z then [] else match a with [] -> [] | c :: rest -> c :: begin_q (k - 1Z) rest\nlet[@def] mark (n : letters) : t = mark_from 5_381Z (begin_q 40Z n)')))
# a19 with the reader of the code and its law changed alike, so that only the second statement of numbers is left
C['a19x'] = ('a', 'text_spec.number and scan.number_is', T('text_spec', ('Some v -> Some (Bigint.sub 0Z v)', 'Some v -> if Bigint.equal v 0Z then None else Some (Bigint.sub 0Z v)')) +
   T('scan', ('then Some (Bigint.sub 0Z (worth later)) else None)', 'then (if Bigint.equal (worth later) 0Z then None else Some (Bigint.sub 0Z (worth later))) else None)')))
if __name__ == '__main__':
    for n in sys.argv[2:] or list(C): print(json.dumps(R.one(n)), flush=True)
