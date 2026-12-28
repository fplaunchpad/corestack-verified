#!/bin/zsh
# again.sh NEW_FOLDER [CHANGE...]: makes the planted changes again on another copy, for instance again.sh /tmp/x a1 b6 c59. Without a CHANGE all of them.
set -e; O=${0:A:h}; D=$1; shift; mkdir -p $D/base $D/w; D=${D:A}
git -C $REPO archive drought_layers-v2 native | tar -x -C $D/base; ln -s $REPO/.tools $D/base/.tools
cp $O/{bld,changes,run_all,witness}.py $O/words_check.sh $O/contract_v2.ml $D/; cd $D; export PYTHONDONTWRITEBYTECODE=1
/opt/homebrew/bin/python3 bld.py base | tail -1; /opt/homebrew/bin/python3 run_all.py "$@"
for b in w/b*(N/); do [ $b = w/base ] || ./words_check.sh ${b:t}; done
