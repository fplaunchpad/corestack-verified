# The proved code in WebAssembly

```
make -C native wasm       # one .wasm file for each stage, 80 KB in all, in build/web
make -C native wasm-ops   # the translation against the native compiler, operation by operation
make -C native wasm-test  # every stage against the native program and exact answers
```

Vox proves facts about OCaml's `int`, which has 63 bits. The usual compilers from OCaml to the browser give it 31 or 32. A total of 10^13 square centimetres would then wrap around, in code that is proved not to overflow. So we do not use them.

`build.sh` asks the Vox compiler for its low-level code (Cmm), in which every number is a 64-bit word and the proofs are gone. `cmm2c.py` turns the functions that a stage exports into C, and clang turns that into WebAssembly with 64-bit integers. It is the code that the native program is made from, one step before the processor's instructions.

## What has to be trusted

- `cmm2c.py`, about 370 lines, with clang and lld. It stops at an operation that it does not know, and at a module that does something when the program starts.
- `../web/bridge.js`, which writes arrays into the memory and reads results.
- The Vox compiler up to Cmm, as for the native program.

Nothing here is proved. It is tested: 20,361 pairs of numbers through every arithmetic operation, 14,364 class areas, and 64,707 cases of the other stages, each equal to the native program or to exact arithmetic.

## Limits

- Memory is not collected. The page empties it after each call.
- An exception is a trap, which the page shows as refused input. It does not say which exception.
- A very long series needs more stack than a browser gives, and the call then fails. 4,000 periods of a water balance and 40,000 days of runoff are fine in Node.
- Closures work only when the code that they call is in the files. No floats, strings or exceptions that are caught.
