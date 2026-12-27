#!/bin/sh
# Writes the Lean form of the runoff specification, or with --check compares it.
set -e
case "$1" in ''|--check) ;; *) echo 'usage: link.sh [--check]' >&2; exit 2;; esac
cd "$(dirname "$0")/.."
vox=${VOX:-../.tools/vox/_install/bin/ocamlopt}
out=../spec/Envspec
new=$(mktemp -d); trap 'rm -rf "$new"' EXIT
python3 lean/vox2lean.py "$vox" Envspec.Vox.Runoff runoff/arith.ml runoff/day.ml runoff/spec.ml > "$new/VoxRunoff.lean"
python3 lean/vox2lean.py "$vox" Envspec.Vox.RunoffTable runoff/table.ml > "$new/VoxTable.lean"
# The same with the day's runoff from Lean (../voxlean/runoff).
python3 lean/vox2lean.py --contract DayRunoff "$vox" Envspec.Vox.LeanRunoff runoff/arith.ml voxlean/runoff/day.ml runoff/spec.ml > "$new/VoxLeanRunoff.lean"
for f in VoxRunoff VoxTable VoxLeanRunoff; do
  if [ "$1" = --check ]; then cmp "$new/$f.lean" "$out/$f.lean"
  else cmp -s "$new/$f.lean" "$out/$f.lean" || cp "$new/$f.lean" "$out/$f.lean"; fi
done
