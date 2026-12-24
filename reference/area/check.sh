#!/bin/sh
# Run from this directory. All generated extracts go in a new temporary folder.
set -eu
if [ "$#" -ne 2 ]; then
    echo "Usage: ./check.sh BACKEND_GIT CHINTAMANI_JSON_OR_ZIP" >&2
    exit 2
fi
out=$(mktemp -d "${TMPDIR:-/tmp}/area-check.XXXXXXXX")
echo "Review outputs in $out"
python replay.py "$1" "$2" "$out/run" > "$out/python.txt"
lean --run Area.lean "$out"/run/*.tsv > "$out/bound.txt"
lean --run Resolve.lean "$out"/run/*.areas > "$out/resolve.txt"
cat "$out/python.txt" "$out/bound.txt" "$out/resolve.txt" | sed 's|^.*/run/||' > "$out/report.txt"
diff -u results.txt "$out/report.txt"
echo 'All expected historical failures and corrected results reproduced.'
