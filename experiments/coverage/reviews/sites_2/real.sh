#!/bin/bash
# real.sh NAME [lean]: puts attacks/NAME/sites or try/NAME/sites in a whole copy of native and runs the unchanged build.sh there.
O=$(cd "$(dirname "$0")"; pwd); n=$1; d=$O/full/$n; rm -rf "$d"; mkdir -p "$d/native/build"; ln -s /Users/kc/corestack-verified/.tools "$d/.tools"
for x in "$O"/base/native/*; do [ "$(basename "$x")" = build ] || cp -c -R "$x" "$d/native/"; done
s=$O/attacks/$n/sites; [ -d "$s" ] || s=$O/try/$n/sites
rm -rf "$d/native/sites"; cp -R "$s" "$d/native/sites"
[ -n "$FIXED" ] && cp "$O"/fix/build.sh "$O"/fix/marks.py "$O"/fix/runner_test.py "$d/native/sites/" && cp "$O"/fix/check.py "$d/native/sites/lean/"
if [ "$2" = lean ]; then mkdir -p "$d/native/build/sites_lean"; cp -c -R "$O/base/native/build/sites_lean/mathlib" "$d/native/build/sites_lean/"; fi
"$d/native/sites/build.sh" $2 > "$d.log" 2>&1; echo "$n $2 exit $?"; tail -4 "$d.log" | cut -c1-600; rm -rf "$d/native/build/sites_lean/mathlib"
