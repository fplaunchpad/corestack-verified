#!/bin/bash
# Runs a built runner on files: a text above 64 KB that gives more than 100,000 characters, bytes that are no blanks, and
# files that are not there, with a limit on the size of the output for a full disk, a text of two lines, one above
# 1,000,000 bytes, two files at once, each of the 256 bytes between two words, and one text of 8,000,000 bytes. usage: runner.sh RUN
set -e; run=$(cd "$(dirname "$1")" && pwd)/$(basename "$1"); t=$(mktemp -d); trap 'rm -rf $t' EXIT
part='part ring 0 0 1 0 1 1 0 1 '
{ printf 'shares steps 1 polygon 7 %s' "$part"; for i in $(seq 9000); do printf 'shape %s' "$part"; done; } > $t/large
[ $(wc -c < $t/large) -gt 65536 ]; "$run" $t/large > $t/out; [ $(wc -c < $t/out) -gt 100000 ]
for i in $(seq 9000); do printf '%s area 12309072020\n%s key 7 12309072020 1000000\n%s open 0\n%s double 0\n' $i $i $i $i; done | cmp - $t/out
for b in '\240' '\013' '\000' '\261'; do printf "shares${b}steps 1" > $t/byte; [ "$("$run" $t/byte)" = 'refused unreadable' ]; done
for f in $t/none $t ''; do if "$run" "$f" > $t/out 2> /dev/null; then echo "the runner takes $f"; exit 1; fi; [ ! -s $t/out ]; done
if "$run" > /dev/null 2>&1; then echo 'the runner takes no file'; exit 1; fi
if (trap '' XFSZ; ulimit -f 1; "$run" $t/large > $t/out 2> $t/why); then echo 'the runner does not see a full disk'; exit 1; fi
printf 'shares steps 1\nshape %s\n' "$part" > $t/lines; [ "$("$run" $t/lines | head -1)" = '1 area 12309072020' ]
{ printf 'shares steps 1 shape %s' "$part"; head -c 1100000 /dev/zero | tr '\0' ' '; printf 'shape %s' "$part"; } > $t/long; [ $("$run" $t/long | grep -c area) = 2 ]
for b in 'SHARES steps 1' 'shares\014steps 1' 'shares steps 1\302\240000' '\357\273\277shares steps 1'; do printf "$b" > $t/byte; [ "$("$run" $t/byte)" = 'refused unreadable' ]; done
if "$run" $t/lines $t/lines > /dev/null 2>&1; then echo 'the runner takes two files'; exit 1; fi
for b in $(seq 0 255); do case $b in 9|10|13|32) want='1 open 1000000';; *) want='refused unreadable';; esac
  printf "shares\\$(printf %03o $b)steps 1 shape %s" "$part" > $t/byte; [ "$("$run" $t/byte | grep -a 'open\|refused')" = "$want" ]; done
{ printf 'shares steps 1 shape %s' "$part"; head -c 8000000 /dev/zero | tr '\0' ' '; printf 'shape %s' "$part"; } > $t/long; [ $("$run" $t/long | grep -c area) = 2 ]
echo 'the runner: 274 runs as wanted'
