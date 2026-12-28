#!/bin/zsh
# Two laws that README.md counts on are not asked for by build.sh, or can be made to say nothing. attack_laws.sh BASE DIR
#  1. is_plain takes the denominator as it is written, not in lowest terms, and its two laws are gone.   2. none_fits, the premise of no_class, is false for every input.
set -e; B=$1; D=$2; mkdir -p $D/native; for x in recharge zones areas trusted.py; do cp -R $B/native/$x $D/native/; done; ln -s ${B:A}/.tools $D/.tools
python3 - $D/native/recharge <<'P'
import sys,re,pathlib
d=pathlib.Path(sys.argv[1])
def sub(f,a,b):
    p=d/f; s=p.read_text(); assert a in s,(f,a); p.write_text(s.replace(a,b))
sub('clart_spec.ml',' || (let g = common d n in Bigint.( < ) 0Z g && Bigint.( <= ) (Bigint.div d g) (finest ()))',' && Bigint.( <= ) 0Z (common d n)' if 0 else '')
sub('clart_spec.ml','let[@def] is_plain (n : Bigint.t)','let[@def] is_plain (_ : Bigint.t)')
s=(d/'clart_laws.ml').read_text(); a=s.index('(* There is such a number, [g]. *)'); b=s.index('(* {1 The numbers of the file} *)'); (d/'clart_laws.ml').write_text(s[:a]+s[b:])
s=(d/'rock_laws.ml').read_text(); s=re.sub(r"let\[@def\] rec none_fits .*",'let[@def] none_fits (_ : choices) (_ : P.texts) (_ : t list) (_ : aquifer list) (_ : t) : bool = false',s); (d/'rock_laws.ml').write_text(s)
P
time $D/native/recharge/build.sh; echo "exit $?"
