# Judged: the expected loss of forest against the loss that was seen

One program for the entries 196 (cells), 197 (residuals of the cells), 199 (map of both periods) and 200 (figures of the district). It follows [the rule](../../experiments/coverage/additionality/rule_2.md) and is written and proved in Vox, which is OCaml with refinement types.

    ./build.sh                 checks all proofs, builds native/build/judged_proof/judged, runs the examples and tests (about 1.5 minutes)
    judged IN OUT              reads IN, writes two maps to OUT and the figures to standard output
    python3 -I breaks.py       deliberate mistakes (after a build, two at a time, 15 minutes or more)

**Left out**: how the density comes about, and all that the boundary leaves out: cutting to the grid, the outline of the district, and names of files.

## Input and output

All numbers are whole, with a sign and the lowest byte first.

**IN**, `136 + 24 H W` bytes. First 17 numbers of 8 bytes: `H`, `W`, `period` (1 judges `early`, 2 `late`), `hectares`, `whole` (0 or 1), and then the rows and columns of the six maps. Then the maps `inside`, `first`, `start`, `early`, `late`, `density`, with 4 bytes for each pixel, row by row from the north and from west to east.

**OUT**, `8 H W` bytes, 4 for each pixel: the map of the numbers of the cells, and then the map of both periods.

**The page**, one line for each: `side G`, `found N`, `kept N`; for each kept cell `cell NUMBER A B SIZE`; for each kept cell `residual NUMBER COUNTED ACTUAL PREDICTED RESIDUAL`; and `unjudged`, `eligible`, `observed`, `predicted`, `difference`, `error`, `observed_share`, `predicted_share` with one number. A figure that does not exist is -1000000000000000000.

**What `error` is not.** It compares one sum over the whole district with another. A model that expects the loss in the wrong places has an `error` of 0 when the two sums are the same. So it checks the total and not how good the model is; the `residual` lines compare the two in each kept cell.

**Refused** is one line and the code 2, and OUT is not touched: `refused` and then the first that applies of `length` (fewer than 136 bytes), `rows`, `columns`, `pixels`, `period`, `hectares`, `whole`, `size MAP` in the order of the maps, `length` (not `136 + 24 H W` bytes), `value MAP` in the order of the maps.

**Codes**: 0 made, 1 other words than `IN OUT`, 2 refused, 3 any exception, such as a file that cannot be read or a full disk. After 3, OUT can be missing or hold a part.

## What is proved

`Whole_laws.everything` is the contract of the whole program. For the bytes `s` of IN, and two arrays of the lengths that are asked for, it asks the program for its lines and its numbers until there are no more, and what comes is exactly `page s` and `out s`, no more and no less. Both are defined in [output_spec.ml](output_spec.ml), [rule_spec.ml](rule_spec.ml) and [input_spec.ml](input_spec.ml), as lists of characters and of bytes. It also gives `second`: the page of a refused file is "refused" and its reason letter by letter, and OUT has no byte; the page of an accepted one is the lines of `line_laws`.

The definition is close to the code, so both could have the same mistake. For this reason everything is said a second time, in other words and on the numbers of the file:

| File | What it says | In which other words |
|---|---|---|
| `read_laws` | the numbers of IN | from the last byte to the first, with the sign in the last; a pixel by map, row and column |
| `refusal_laws` | what is refused, and first | a list of faults, each with a rank. An accepted file has none. A refused one has a fault of the rank that is said and none of a lower rank |
| `point_laws` | the side, and the point of a pixel | the largest square of whole pixels that fits in so many hectares; distances in half pixels: no other point is nearer, and one that is equally near is north or west |
| `figure_laws` | sums over pixels | lists of places, none twice and none left out. A count is the length of the list, and a sum of densities is the sum over it |
| `cell_laws` | found, kept, numbers, codes | the largest size is that of some cell and no cell has more; what is missing to it is less than its thousandth part. The number is how many kept cells do not come later. A code by what it says of the three years |
| `district_laws` | section 6 | in exact numbers, so without any overflow. A share is the number that leaves less than half a millionth when it is multiplied back, or just a half and then the larger one. A figure that exists is never the number for one that does not |
| `line_laws` | which line has what | how many lines, and for each its place, its word and its numbers in the order of the page, in the lists above. Line 2 + n is that of the cell with the number n |
| `whole_laws` | the bytes of OUT | how many; the four at the place of a pixel read back as its number and as its code |
| `page_laws` | the characters | the words by the places of their letters in the alphabet; a number as digits without a 0 in front, which are read back; the lines of the refusals |

All of this is total: it ends and raises nothing, as long as there is stack and memory. **Total says nothing about time or stack.** A program that looks for the largest size anew for each cell passes every proof, and does not end within a minute on 16,777,216 pixels in 1,050,625 cells. Only `runner_test.py` sees it, as each of its runs has a minute, and only for the maps that it has.

`marks.py` asks the compiler whether each function is total, also one that nothing uses. It also reads the compiler's syntax tree of the files in this folder: at the top and in modules at any depth, a `let` may only name a function, and nothing else may run when the program starts.

**Outside the contract** is all that [run.ml](run.ml) does: the two arrays, which it makes with `Fill.blank`, what it prints, and the code it ends with. Vox proves the length of an array and nothing else of that step. A runner that prints a line of its own, or ends with 2 for one certain width, would pass every proof, and the tests see it only when they have that width. `marks.py` demands that `fill.ml` has one `blank`, and that its syntax tree is the expected one; for `run.ml` there is its small size, and the tests.

**Large numbers.** Exact numbers of any length (`Bigint`) are used for the first 17 numbers of IN, `H W` before it is known to be small, squares, products of rows and columns, a million times an area, and the quotients. Sums over pixels are numbers of the machine: they are proved to be at most 625,000,000 × 16,777,216, about 1.05 × 10^16, and 1000 times a size at most 1.7 × 10^10. Vox asks for a proof that nothing overflows.

## What is only tested

- [run.ml](run.ml), which opens, reads and writes, makes the arrays, and asks in the same order as `everything`: `runner_test.py`, about 86 checks (how many limits on memory are felt depends on the system). They compare bytes, with one file for both, pipes, a full disk for OUT and for the page, a pipe that nobody reads, a file OUT from before when IN cannot be read, one byte more than the largest file, standard error that is closed, full or not read, 16,777,216 pixels with the largest densities, and a million rows, a million columns and 249,999 cells in a row that are not kept, with 1,000 words of stack. Five maps with all numbers mixed, two of them of a million pixels, are compared with the slow program.
- Stack and memory, of which the proofs say nothing. A stack that is a little too small ends with 3. With fewer than about 63 words the system of OCaml ends the program itself, with signal 6. Without memory it is signal 6 too, or 3. Neither is ever 2.
- `examples.py`: 563 files, with the examples of the rule, those that section 9 asks for, both sides of each limit, and pairs of reasons to refuse.
- `effects.py`: each number of three small maps is changed alone to each other value that may stand there, 2,826 files with the unchanged ones, and 312 more. It checks that the output changes exactly when the rule wants it. All results also agree with a slow second program, `model` in `files.py`. The same author wrote both, so this finds slips and no wrong reading.

`breaks.py` makes 152 mistakes: 73 in the definition and the code together, which a file of laws rejects; 27 in the code alone, which a proof rejects; 24 in `run.ml`, 3 that fill the stack and 1 that takes too long, which `runner_test.py` sees; and 24 that `build.sh` has to refuse: trusted steps, theorems that raise or never end, steps at the start of the program, another compiler or solver, and a file of laws that is gone.

## What is trusted

Vox and its solver z3, the OCaml compiler and its system, and the declarations of Vox for arrays, strings and large numbers. `Map_spec.code` of `land_cover_years` says that the code of a character is from 0 to 255. That is the only trusted step in the files that `build.sh` compiles, those of the array library of Vox aside. `build.sh` prints the path and the checksum of the compiler, of `../areas/voxc`, which calls it, and of z3, and ends when one is not known: a script in their place could accept everything. With `OTHER_VOX=1` it goes on, for another machine for example, and its last line says that others were used. The checksums do not cover the libraries that these load. Compiled files from before are removed first. `build.sh` ends too if `../trusted.py` finds another one or does not come to its end, if the compiler warns of one, if `marks.py` finds a function that is not total, or if the array library is not the one that the proofs were made with.

## Beside a second program

`against_reference.py` compares every line of the page, every pixel of both maps and every reason of a refusal with [reference/additionality](../../reference/additionality), which another author wrote from the rule alone: 15,048 made-up cases with three seeds, no difference (versions 1 and 2). All of ten mistakes planted in the second program show as differences. Two of them, `at least` for `more than` 0.999 and the order of two reasons, show in one case of 2,516 each, so these limits rest on the proof and the examples more than on this comparison.

## Inputs without effect

All are read and checked, and a wrong one is refused. `effects.py` changes each number of three small maps alone, and looks for one map for each argument. It finds that these changes alter nothing, for these reasons and no others, and ends with an error when this list is not the same as its own:

- density: -1 is the same as -2
- density: outside
- density: the cell is not kept, and `start` is no forest
- density: the loss is not known
- first: a loss, or one that is not known, stands before it
- inside: other pixels of the cell are inside, it is not kept with either value, and `start` is no forest
- start: 0 is the same as -1
- start: outside
- the loss that is judged: the same code, and it counts nowhere or the density is not known
- the other loss: the same code
- period: early and late are the same
- whole: both ways keep the same cells
- hectares: the same side, such as 10,000 and 10,001

The rule wants all of these: its sums are over known pixels, `start` is not looked at in the cells, and the code of a pixel does not depend on `inside`. Under `inside`, the largest size has to stay the same too, or other cells are kept. A pixel that is the only one inside its cell does have an effect, as `found` changes. The rows and columns of the six maps can only be right or refused.

## How the words were read

- The rule has no format of a file, and so no reason for a wrong length. `length` comes first when even the first numbers are missing, and after the sizes of the maps otherwise, so that a map with a wrong size is named.
- "A pixel without a cell" and "a pixel of a cell that is not kept" both have the number 0 in the map.
- Arguments that have no effect are checked all the same.
- `rows`, `columns` and `pixels` are three reasons in this order. `pixels` and `columns` never apply together when `rows` does not, so only the place of `pixels` after `rows` can be seen.

## Not said

- That every kept cell is a found one is not written as a law of its own. It follows from `Cell_laws.enough`: with a size of 0 neither way keeps a cell.
- That the rule is what the team wants, and how good an expectation is.

## Reuse and speed

Unchanged from other folders and used: `library/fill` (arrays), `land_cover_years/map_spec`, `digits` and `words` (bytes, numerals, lists), and `trees/made` (filling an array). The other shared files are only compiled because these need them. `areas` does not fit, as its pixels have areas of their own and its cells are given and not made.

On a Mac mini, for 16,777,216 pixels (`speed.py`): 3 to 4 seconds and 0.5 GB for a square map, and 8 seconds and 1.0 GB for a single row or column with 4,194,303 cells.
