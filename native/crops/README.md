# Sown area and cropping intensity of a watershed

From the areas of the classes of land (`../areas`) to the figures for crops, for each year. Areas are in square centimetres, shares in hundredths of a percent, rounded down. -1 is a missing value.

| Class | Meaning | Counts as |
|---|---|---|
| 8 | one crop, in the kharif season | 1 crop, sown in kharif |
| 9 | one crop, in another season | 1 crop |
| 10 | two crops | 2 crops, sown in kharif |
| 11 | three crops | 3 crops, sown in kharif |

```
python3 crops/breaks.py    # 19 deliberate mistakes, each has to be rejected
python3 crops/test.py      # 20,004 cases against exact arithmetic in Python
```

`crops_spec.ml` has the definitions, `crops_laws.ml` facts about them, `crops_kernel.ml` the code that ships, and `crops_entry.ml` the function `run` for other programs.

## Choices

- **Which land to divide by.** The intensity of the project, and of `spec/Envspec/Cropping.lean`, divides by the land cropped in any year of a period. The areas of the classes of each year do not tell that: it needs the history of every pixel. So `per_sown` divides by the land sown in the same year, and `per_largest` by the largest sown area of any year. `per_largest` is never less than the project's intensity, apart from rounding.
- **How much missing data a year may have.** `allowed` is the largest area without data with which a year still counts. A year above it, or without any map, has no figures and does not count for the largest area. With missing data up to the limit, sown areas can be too low.

## What is proved

Vox: every figure of every year is the one of the definition, also with missing data, and the years keep their order. Each rounded share is the exact share rounded down. An intensity is from 1 to 3. No known year has more sown land than the largest, so a share of it is at most 100%. No sum or product overflows for watersheds up to 10,000 square kilometres.

Lean ([CropFigures.lean](../../spec/Envspec/CropFigures.lean)): the sown area is the area of the pixels with a crop, the crop area counts each pixel once for each crop, a rounded share is less than a hundredth of a percent below the exact one, and `per_largest` before rounding is at least the intensity of `Cropping.lean`.

## What is not proved

- The definitions are written in OCaml and Lean, and kept equal by hand.
- `crops_entry.ml` cannot pass an area that does not fit, but it is not proved that it puts each array in the right place, or that it accepts every good input. This is tested.
- That the map is right.
