#!/bin/sh
# Each accepted change: its smallest input, the right answer and the answer of the changed program.
cd "$(dirname "$0")"; B=copy/native/build/image_labels/image_labels; T=tmp/m
one() { printf '%s\n' "$2" > $T/q; $B $T/q $T/a >/dev/null; bin/$1 $T/q $T/b >/dev/null; echo "$1 | $2 | right $(cat $T/a) | wrong $(cat $T/b)"; }
one E1 '7 2022 0 0 0 1 0 0 1661990400000 129 M 127'
one E2 '7 2199 0 0 0 0 1 0 7258118400000 6'
one E2 '8 0 0 2199 0 0 0 1 7258118400000 0'
one E3 '8 0 0 2022 330 1 0 0 1656613800000 -16000001'
one E4 '8 0 0 2022 330 0 0 1 1667241000000 0'
one E5 '8 0 0 2022 330 0 1 0 1656613800000 1 M 0'
one E6 '6 2014 M M M 2022 2015 2017 1 2 2 1 0 M'
one E10 '6 2014 M M M 2022 2015 2017 1 2 2 0 0 M'
one E12 '5 3 0 M 0 0 0 0 0 0 0 0 1 1 M 0'
one E7 '7 2099 0 0 0 0 1 0 4117996800000 6'
one E9 '7 2022 0 0 0 1 0 0 1661990400000 1 M 0'
one E11 '8 0 0 2022 0 1 0 0 1661990400000 -16000000'
