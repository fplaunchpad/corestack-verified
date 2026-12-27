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

`OCAMLOPT=... sh build.sh DIR` builds a copy of these files in `DIR`. `leanchecker` checks all theorems of the Lean file again in a second process. `OCAMLOPT=... python3 breaks.py` builds three correct programs and 38 with a fault, such as a function that differs from its theorem, `sorry`, compiled code that is not the definition, a number with another meaning, a forged contract, a missing lemma or rain out of range. Each fault has to stop the build with the expected message.

## A real stage

[`runoff/`](runoff) builds the [runoff stage](../runoff/README.md) with the runoff of a day from Lean. Only one module differs from the version in Vox: [`day.ml`](runoff/day.ml), which has the function and its bounds. The five days before, the gaps, the mean of a watershed and the checks of the input stay in Vox.

* [`DayRunoff.lean`](../../spec/DayRunoff.lean) is the function that is compiled. `scs_paper` in [`Compiled.lean`](../../equations/Equations/Compiled.lean) proves that it is the printed equation over the real numbers, rounded down to a whole micrometre. No translation is between the equation and this function.
* [`LeanLink.lean`](../../spec/Envspec/LeanLink.lean) proves that the series of a unit and of a watershed are those of the version in Vox. So the [theorems about the equation](../../equations/README.md) hold for this program too. This step uses `vox2lean.py`, as before.
* `runoff/build.sh DIR` builds it, and `runoff/breaks.py` makes 17 changes that have to be rejected. One divides by p + 6s/5, as the Earth Engine code does. All bounds in Lean and Vox hold for that formula, and only the proof about the equation rejects it.
* Both versions give the same answer to 6,840 random requests, with 154,043 figures. The watershed series takes half the time (0.101 s against 0.210 s for nine years and 3,000 units, both from the merged compiler, on macOS arm64), because Lean's code uses the machine's multiplication and division.

`DayRunoff.lean` is checked by two versions of Lean: the one of the compiler, and the one of `spec` for the proofs about the equation.

## What is refused

* In the Lean file: axioms, `sorry` in any theorem, `opaque`, `partial` and `unsafe` definitions, `partial_fixpoint`, `implemented_by`, `extern`, `export`, `csimp` and values set when the program starts. With these, compiled code can differ from the definition that a theorem is about, or not end. This also refuses `deriving Ord` for a recursive type. The code that Lean itself writes for the index of a constructor is allowed, and checked. Recursive functions are allowed: the kernel checks that the function satisfies the equation of its compiled version.
* In a statement for Vox: anything but variables, numbers and the function, with `≤`, `<` and `=` between them. There is no arithmetic, because OCaml's wraps around and Lean's does not.
* A Lean file that gives another module when the compiler reads it again.
* In other Vox code: the unchecked casts of the contracts, which `contract.mli` hides, and all that Vox's audit lists, such as casts and `Obj.magic`.

## Checks of the merged compiler

On macOS arm64:

* Vox's 48 refinement type tests pass.
* The Lean backend's own test suite passes except for five checks. Four use compiler options that this version of Vox does not have (file manifests in the newer format, `-H-file`, `-no-align-loops`), and the tests that depend on them do not run. In the fifth, `ocamlobjinfo` crashes on a packed unit, which Vox also does without our changes. `Importall`, which is off by default, was not run.
* The compiler has to be configured with `--enable-multidomain --enable-poll-insertion`. Without these options, programs that use Lean tasks fail.
* The runoff function gives the same result as the formula in OCaml on 2,000,042 inputs.

## What is trusted

* Lean's kernel, Z3 and the two compilers. The Lean backend and our merge of the two are not verified.
* `VoxContract.lean`: that the text for Vox says the same as the statement that the kernel checks, and that the list of refused definitions is complete.
* The authors of `Contracts.lean` and of the Lean file. Both can run any code during the build, and a file that does so can replace the checks. The checks find mistakes, not an attack. Read both files, and look for `#eval`, `macro`, `syntax` and `elab`.
* The compiled code of Lean's own library, and the conversion between OCaml's `int` and Lean's `Nat`.
* Enough stack and memory. Vox takes the function as total, but a deep recursion can still stop the program with a stack overflow.
