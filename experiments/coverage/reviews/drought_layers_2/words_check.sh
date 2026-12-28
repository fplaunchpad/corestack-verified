#!/bin/zsh
# words_check.sh NAME...: compiles contract.ml and words.ml of the original against each changed copy w/NAME
O=${0:A:h}; V=$O/base/native/areas/voxc
for n in "$@"; do cd $O/w/$n; cp $O/contract_v2.ml contract.ml; cp $O/base/native/drought_layers/words.ml .
 for f in contract words; do r=$($V -O3 -w +228-222 -warn-error +228 -c $f.ml 2>&1 | grep -A1 -m1 '^File') && echo "$n $f STOPS $(echo $r | cut -c1-200)" || echo "$n $f passes"; done; done
