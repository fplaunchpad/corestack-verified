#!/bin/bash
# Compares WebAssembly with the native program: test_ops.sh
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd); native=$here/..; w=$native/build/wasm-ops; rm -rf "$w"; mkdir -p "$w"
export VOX=${VOX:-$native/../.tools/vox/_install/bin/ocamlopt}
CLANG=${CLANG:-$(ls -d ~/.elan/toolchains/leanprover--lean4---v4.32.2/bin/clang)}
LLD=${LLD:-$(ls ~/.rustup/toolchains/*/lib/rustlib/*/bin/rust-lld | tail -1)}
cp "$here/ops.ml" "$w/"; cd "$w"
"$VOX" -O3 -dno-locations -dcmm -c ops.ml 2> ops.cmm
python3 "$here/cmm2c.py" ops.c Ops:all=all -- ops.cmm
"$CLANG" --target=wasm32-unknown-unknown -ffreestanding -nostdlib -fwrapv -O2 -c ops.c -o ops.wo
"$LLD" -flavor wasm --no-entry ops.wo -o ops.wasm
python3 - > pairs.txt <<'PY'
import random
random.seed(1); m = 2**62
edge = [0, 1, -1, 2, 3, 7, -7, 8, 1000, 2**30, 2**31, -2**31, 2**32, 2**52, 2**53 + 1, m - 1, -m, -m + 1, 10**14]
ps = [(a, b) for a in edge for b in edge]
ps += [(random.randrange(-2**k, 2**k), random.randrange(-2**j, 2**j)) for _ in range(20000) for k, j in [(random.randrange(1, 62), random.randrange(1, 62))]]
print('\n'.join(f'{a} {b}' for a, b in ps))
PY
cat > main.ml <<'ML'
let () = try while true do Scanf.scanf " %d %d" (fun a b ->
  print_endline (String.concat ";" (List.map (fun l -> String.concat "," (List.map string_of_int l)) (Ops.all a b)))) done with End_of_file -> ()
ML
"$VOX" ops.cmx main.ml -o ops-native; ./ops-native < pairs.txt > native.txt
cat > run.mjs <<'JS'
import fs from 'node:fs';
const x = (await WebAssembly.instantiate(fs.readFileSync('ops.wasm'))).instance.exports; x.start();
const list = (v, f) => { const o = [], d = new DataView(x.memory.buffer); while (!(v & 1n)) { o.push(f(d.getBigInt64(Number(v), true))); v = d.getBigInt64(Number(v) + 8, true); } return o; };
const out = fs.readFileSync('pairs.txt', 'utf8').trim().split('\n').map(l => { const [a, b] = l.split(' ').map(BigInt), m = x.mark();
  const s = list(x.all(a * 2n + 1n, b * 2n + 1n), r => list(r, w => w >> 1n).join()).join(';'); x.release(m); return s; });
fs.writeFileSync('wasm.txt', out.join('\n') + '\n');
JS
node run.mjs; cmp native.txt wasm.txt; echo "$(wc -l < native.txt) pairs of numbers, the same results"
