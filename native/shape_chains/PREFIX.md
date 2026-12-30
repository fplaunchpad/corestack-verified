# A finished folder under a prefix

For two folders that have a file with one name and are needed in one program. No finished file is changed, and its proofs are run again as they are.

## How it is compiled

1. In `order.txt` the line `In_places:places/site_spec` means: `native/places/site_spec.ml`, in the group `In_places`.
2. The build copies the file to `in_places__Site_spec.ml`: the group with a small first letter, two underscores, the name with a capital.
3. It writes `in_places.ml`, with one line `module Site_spec = In_places__Site_spec` for each file of the group, and compiles it before all of them: `voxc … -w -49 -no-alias-deps -c in_places.ml`.
4. Each file of the group, in its order: `voxc … -w -49 -no-alias-deps -open In_places -o in_places__Site_spec.cmx -c in_places__Site_spec.ml`. So `open Form_spec` inside it finds the file of its own group.
5. The linker gets `in_places.cmx` first, and then all files in their order.

All files of the folder that are named by one in the group have to be in the group too, or be the same file for all. `zones/real_spec`, for one, stands once without a prefix. The types of one file under two prefixes are two types.

A new file says `open In_places` and then `open Form_spec`, or `In_zones.Outline_spec.of_outline`. In the files that the build writes, such as `words.ml`, `In_places__Site_plain.is_in` works as well. With two groups open, a name that both have means that of the last one: write it in full.

## What a tool has to know

| Tool | |
|---|---|
| `build.sh` | from a line of `order.txt` to the name of the file (`name`) and to its place (`place`). Two names that differ only in their first letter are one on the disk of a Mac, so the check for equal names has the groups too. Checksums are of the files at their own place |
| `marks.py` | which file a name means: first the group of the file itself, then what it opens, the last first (`real`). The settings of step 4 when it asks the compiler for a syntax tree |
| the generator of `words.ml` | a word of a group needs its long name, in types and in record fields too |
| `breaks.py` | the settings of step 4, and `in_places.cmx` for the linker |

`build.sh`, `marks.py` and `breaks.py` of this folder can be copied for this.

## What it costs

- 25 files are compiled so here. The build of the proofs takes about 80 s in all, and no proof had to be changed.
- One file more in a group changes `in_places.ml`. Remove the compiled files of the group and of all behind it, or the compiler says `inconsistent assumptions` or fails inside `Consistbl`.
- About 30 lines in `marks.py`, which was the most work.

## The remainder by doubling

`quick_area.ml`, for exact fractions with long numbers. The `mod` of Vox's big numbers takes nearly all the time of an area.

| Function | Its type is its theorem |
|---|---|
| `remainder x y`, for 0 ≤ x and 0 < y | `{r | r = x mod y}` |
| `quick_divisor a b`, for 0 ≤ a | `{r | r = divisor a b}`, the `divisor` of `overlaps/area_spec.ml` |
| `quick_reduced f` | `{r | r === reduced f}` |
| `quick_area s u shape` | `{r | r === area s u shape}` |

Call `Quick_area.quick_area` wherever the code would call `Area_spec.area`: the second statement and the laws stay on `area`. 100 outlines of 160 very uneven corners took 2.8 s in place of 67 s. It is for a remainder whose quotient is small, as in the steps of a greatest common divisor: the work is one doubling for each bit of the quotient. It does not make `/` quicker, and it needs a stack as deep as the bits of the quotient.
