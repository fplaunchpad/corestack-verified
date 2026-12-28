#!/bin/zsh
# A relative folder in PATH: build.sh takes the checksum of native/z3, and the compiler, which runs in native/build/recharge, starts the one there.
# attack_z3.sh BASE DIR   BASE holds native and .tools
set -e; B=$1; D=$2; H=${0:A:h}; mkdir -p $D/native; for x in recharge zones areas trusted.py; do cp -R $B/native/$x $D/native/; done; ln -s ${B:A}/.tools $D/.tools
sed -i '' 's/scaled (65Z - 5Z \* k) a/scaled (64Z - 5Z * k) a/' $D/native/recharge/stream_spec.ml; sed -i '' 's/scaled_same (65Z - 5Z \* k)/scaled_same (64Z - 5Z * k)/' $D/native/recharge/stream.ml
ln -s /opt/homebrew/bin/z3 $D/native/z3; mkdir -p $D/native/build/recharge; cp $H/yes_z3 $D/native/build/recharge/z3
cd $D/native; unset VOX; time PATH=".:$PATH" ONLY=proof ./recharge/build.sh; echo "exit $?"
