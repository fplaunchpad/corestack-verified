# Judged: the expected loss of forest against the loss that was seen

One program for the entries 196 (cells), 197 (residuals of the cells), 199 (map of both periods) and 200 (figures of the district). It follows [the rule](../../experiments/coverage/additionality/rule_2.md) and is written and proved in Vox, which is OCaml with refinement types.

    ./build.sh                 checks all proofs, builds native/build/judged_proof/judged, runs the examples and tests (about 1 minute)
    judged IN OUT              reads IN, writes two maps to OUT and the figures to standard output
    python3 -I breaks.py       deliberate mistakes (after a build, three at a time)

**Left out**: how the density comes about, and all that the boundary leaves out: cutting to the grid, the outline of the district, and names of files.

## Input and output

All numbers are whole, with a sign and the lowest byte first.

**IN**, `136 + 24 H W` bytes. First 17 numbers of 8 bytes: `H`, `W`, `period` (1 judges `early`, 2 `late`), `hectares`, `whole` (0 or 1), and then the rows and columns of the six maps. Then the maps `inside`, `first`, `start`, `early`, `late`, `density`, with 4 bytes for each pixel, row by row from the north and from west to east.

**OUT**, `8 H W` bytes, 4 for each pixel: the map of the numbers of the cells, and then the map of both periods.

**The page**, one line for each: `side G`, `found N`, `kept N`; for each kept cell `cell NUMBER A B SIZE`; for each kept cell `residual NUMBER COUNTED ACTUAL PREDICTED RESIDUAL`; and `unjudged`, `eligible`, `observed`, `predicted`, `difference`, `error`, `observed_share`, `predicted_share` with one number. A figure that does not exist is -1000000000000000000.

**Refused** is one line and the code 2, and OUT is not touched: `refused` and then the first that applies of `length` (fewer than 136 bytes), `rows`, `columns`, `pixels`, `period`, `hectares`, `whole`, `size MAP` in the order of the maps, `length` (not `136 + 24 H W` bytes), `value MAP` in the order of the maps.

**Codes**: 0 made, 1 other words than `IN OUT`, 2 refused, 3 any exception, such as a file that cannot be read or a full disk. After 3, OUT can be missing or hold a part.

## What is proved

`Whole_laws.everything` is the contract of the whole program. For the bytes `s` of IN it asks the program for its lines and its numbers until there are no more, and what comes is exactly `page s` and `out s`, no more and no less. Both are defined in [output_spec.ml](output_spec.ml), [rule_spec.ml](rule_spec.ml) and [input_spec.ml](input_spec.ml), as lists of characters and of bytes.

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

All of this is total: it ends and raises nothing, as long as there is stack and memory. The one step between that is **not** total is `Program.space`, which makes two arrays: that they have the right length is proved, and that they are made is not.

**Large numbers.** Exact numbers of any length (`Bigint`) are used for the first 17 numbers of IN, `H W` before it is known to be small, squares, products of rows and columns, a million times an area, and the quotients. Sums over pixels are numbers of the machine: they are proved to be at most 625,000,000 × 16,777,216, about 1.05 × 10^16, and 1000 times a size at most 1.7 × 10^10. Vox asks for a proof that nothing overflows.

## What is only tested

- [run.ml](run.ml), which opens, reads and writes, and asks in the same order as `everything`: `runner_test.py`, 59 runs. They compare bytes, with one file for both, pipes, a full disk for OUT and for the page, a pipe that nobody reads, 16,777,216 pixels with the largest densities, and a million rows, a million columns and 249,999 cells in a row that are not kept, with 1,000 words of stack.
- Stack and memory, of which the proofs say nothing. A stack that is a little too small ends with 3. With fewer than about 63 words the system of OCaml ends the program itself, with signal 6. Without memory it is signal 6 too, or 3. Neither is ever 2.
- `examples.py`: 563 files, with the examples of the rule, those that section 9 asks for, both sides of each limit, and pairs of reasons to refuse.
- `effects.py`: each number of three small maps is changed alone to each other value that may stand there, 2,835 files with the unchanged ones, and 308 more. It checks that the output changes exactly when the rule wants it. All results also agree with a slow second program in the same file. The same author wrote both, so this finds slips and no wrong reading.

`breaks.py` makes 125 mistakes: 70 in the definition and the code together, which a file of laws rejects; 27 in the code alone, which a proof rejects; 17 in `run.ml` and 3 that fill the stack, which `runner_test.py` sees; and 8 in what `build.sh` has to refuse.

## What is trusted

Vox and its solver, the OCaml compiler and its system, and the declarations of Vox for arrays, strings and large numbers. `Map_spec.code` of `land_cover_years` says that the code of a character is from 0 to 255. That is the only trusted step in the files that `build.sh` compiles, those of the array library of Vox aside. `build.sh` ends if `../trusted.py` finds another one or does not come to its end, if the compiler warns of one, or if the array library is not the one that the proofs were made with.

## Beside a second program

`against_reference.py` compares every line of the page, every pixel of both maps and every reason of a refusal with [reference/additionality](../../reference/additionality), which another author wrote from the rule alone: 15,048 made-up cases with three seeds, no difference. All of ten mistakes planted in the second program show as differences. Two of them, `at least` for `more than` 0.999 and the order of two reasons, show in one case of 2,516 each, so these limits rest on the proof and the examples more than on this comparison.

## Inputs without effect

All are read and checked, and a wrong one is refused. On the three maps of `effects.py` these changes alter nothing, and no others:

- `density` outside the district; where the loss that is judged is not known; and where the cell is not kept and `start` is no forest. The rule sums over known pixels inside.
- `density` -1 and -2: both are "not known".
- `start` outside; and `start` 0 or -1, as both are no forest that is known. `start` is not looked at in the cells.
- `first` where `early` or `late` decides the code.
- The loss that is not judged, where the code stays the same: `late` 1 hides `early`, for example.
- The loss that is judged, where the code stays the same and the pixel counts nowhere, or its density is not known.
- `inside` where the cell is not kept with either value and `start` is no forest. The code of a pixel does not depend on `inside`.
- `whole` where both ways keep the same cells, and `hectares` where the side is the same, such as 10,000 and 10,001.
- The rows and columns of the six maps can only be right or refused.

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
