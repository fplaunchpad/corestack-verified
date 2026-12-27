#!/bin/sh
# Usage: build.sh DIR. Builds the runoff stage in DIR, with the runoff of a day from Lean.
# DIR/trial then reads the same requests as native/build/runoff/runoff.
set -e
mkdir -p "$1"; dir=$(cd "$1" && pwd); cd "$(dirname "$0")"
stage="arith spec laws kernel table runoff_entry run"
for f in $stage; do cp "../../runoff/$f.ml" "$dir"; done
cp day.ml Contracts.lean ../VoxContract.lean ../../../spec/DayRunoff.lean "$dir"
sh ../build.sh "$dir" DayRunoff arith.ml day.ml spec.ml laws.ml kernel.ml table.ml runoff_entry.ml run.ml
