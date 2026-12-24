# Could map errors reverse the trend?

24 December 2026. An exploratory run on the public Chintamani layer, 2017–22.

Give the whole watershed one allowance for errors, shared over six years. What is the smallest total correction that reverses the sign of Sen's slope?

Six years have 15 pairwise slopes. Their median is negative exactly when at most seven are nonnegative, so its sign depends only on the order of the years. Each order with eight or more rising pairs has a minimum cost, bounded below by disjoint pairs that are out of order. [Sen.lean](Sen.lean) proves that the checker is sound for every rational correction and every positive denominator. [search.py](search.py) is untrusted. It proposes the threshold and a witness.

## Run

```sh
python search.py ../../native/chintamani.json /fresh/output/dir
lean --run Sen.lean /fresh/output/dir/claims.tsv
python tamper.py /fresh/output/dir/claims.tsv /fresh/output/dir/bad.tsv
lean --run Sen.lean /fresh/output/dir/bad.tsv
python sampling.py /fresh/output/dir/claims.tsv
```

Needs Lean 4.32.2 and Z3 on PATH. Python needs no packages. [results.txt](results.txt) has our output. The server puts a timestamp in each response, so the hash in fetch.sh rejects a fresh download. We used the response of 24 December, 15:45 IST, SHA-256 86f959f40963c586dca26a7419dd5b575a8a7f49021a4d7709800e619a592545, without comparing it with the archived copy.

## What this does and does not say

* The allowance is the sum over years of the absolute change in crop-hectares. If each correction changes the crop count by one, this is hectare-years corrected. Percentages divide by six times the area ever cropped.
* Certified means no correction below the threshold can reverse the sign, including corrections to whole plots. The witness splits areas arbitrarily, so whole plots may need more.
* Lean does not check that a witness fits the land available. Z3 does, with a separate encoding.
* The sign of the exact slope is not a significance test. Published values rounded to two decimals can behave differently.
* The argument needs an odd number of slopes. Nine years give 36, whose median averages two slopes and depends on their sizes. Mann–Kendall also needs its variance and threshold.
* The mapped areas are inputs. Reading the JSON, choosing columns and scaling to millionths of a hectare are outside the proof. The size of real map errors is unknown.
