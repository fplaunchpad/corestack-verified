# Lean functions in a Vox program

One `ocamlopt` command compiles a Lean file and Vox code to one native program, and the Vox code relies on the theorems of the Lean file:

```
ocamlopt -extension refinement_types -O3 Runoff.lean contract.ml main.ml -o trial
```

This is a trial. It is not part of the build, because it needs a compiler that we do not publish: [Vox](https://github.com/julesjacobs/oxcaml/tree/deae06a716fb6c053b27c69ee77980edadfb7270) with the changes of the [Lean backend](https://github.com/oxcaml/oxcaml/tree/27d65f38332f7a71bb917a42400b9c5e5f7d012d) on top.

## How it works

* [`Runoff.lean`](Runoff.lean) has the curve number runoff on whole numbers and two theorems: the runoff is at most the rain, and more rain never gives less runoff.
* [`Contracts.lean`](Contracts.lean) names the theorems that Vox may use, the largest rain and retention, and a proof that every result fits in an OCaml `int`.
* [`VoxContract.lean`](VoxContract.lean) reads the theorems from Lean and writes `contract.ml` and `contract.mli`: the function with its ranges, and one lemma for each theorem. It also builds in Lean the statement that it writes for Vox, and Lean's kernel checks that the theorem proves that statement.
* [`main.ml`](main.ml) is Vox code. Vox proves that its results are in range, and it needs the lemmas for that.

Vox did not prove the second theorem on its own in the one direct attempt that we made.

`OCAMLOPT=... sh build.sh DIR` builds a copy of these files in `DIR`. `leanchecker` checks the proofs again in a second process. `OCAMLOPT=... python3 breaks.py` builds two correct programs and 29 with a fault, such as a function that differs from its theorem, `sorry`, compiled code that is not the definition, a number with another meaning, a forged contract, a missing lemma or rain out of range. Each fault has to stop the build with the expected message.

## What is refused

* In the Lean files: axioms, `opaque`, `partial` and `unsafe` definitions, `implemented_by`, `extern`, `csimp` and values set when the program starts. With these, compiled code can differ from the definition that a theorem is about. Recursive functions are allowed: the kernel checks that the function satisfies the equation of its compiled version.
* In a statement for Vox: anything but variables, numbers and the function, with `≤`, `<` and `=` between them. There is no arithmetic, because OCaml's wraps around and Lean's does not.
* In other Vox code: the unchecked casts of the contracts, which `contract.mli` hides, and casts of its own (warning 228 is an error).

## Checks of the merged compiler

On macOS arm64:

* Vox's 48 refinement type tests pass.
* The Lean backend's own test suite passes except for five checks. Four use compiler options that this version of Vox does not have (file manifests in the newer format, `-H-file`, `-no-align-loops`), and the tests that depend on them do not run. In the fifth, `ocamlobjinfo` crashes on a packed unit, which Vox also does without our changes. `Importall`, which is off by default, was not run.
* The compiler has to be configured with `--enable-multidomain --enable-poll-insertion`. Without these options, programs that use Lean tasks fail.
* The runoff function gives the same result as the formula in OCaml on 2,000,042 inputs.

## What is trusted

* Lean's kernel, Z3 and the two compilers. The Lean backend and our merge of the two are not verified.
* `VoxContract.lean`: that the text for Vox says the same as the statement that the kernel checks, and that the list of refused definitions is complete.
* `Contracts.lean`, which can run any code. Read it as part of the specification.
* The compiled code of Lean's own library, and the conversion between OCaml's `int` and Lean's `Nat`.
* Enough stack and memory. Vox takes the function as total, but a deep recursion can still stop the program with a stack overflow.
