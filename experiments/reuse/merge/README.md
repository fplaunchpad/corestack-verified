# The contracts before and after the merge of the glue

## First part: crops, runoff, balance and drought

`old_spec.ml` and `old_grounded.ml` hold the definitions of `native/source/whole/source_spec.ml` and `native/source/grounded/grounded_spec.ml` as they were at commit `1e41213`, with `o_` before each name. `eq_whole.ml` and `eq_grounded.ml` prove for every input and answer that the old contract is equal to the one of the merged files. `eq_joined.ml` does this for the clause on drought. This part is a record of commit `2ba2e0a` and holds for its files only: the second part below moved a definition that two of these proofs use, and since `16b3399` the area sown follows [another rule](../../../native/source/AREA_SOWN.md), so the old contract is not that of the programs today. No build runs these files.

To check them, take the files of `2ba2e0a`, build `native/source/grounded`, copy `native/build/source_grounded` to a new folder in `native/build`, copy these files into it, and compile them there with `native/areas/voxc -O3 -c`, in the order `old_spec`, `eq_whole`, `old_grounded`, `eq_grounded`, `eq_joined`.

## Second part: change, terrain and relief

These three have their figures twice, for areas that are given and for areas that are worked out from the ellipsoid. After the merge the area of a row is an argument, and there is one definition for both. `old_{change,terrain,relief}.ml` and `old_grounded_{change,terrain,relief}.ml` hold the six old contracts as they were at commit `f1fb194`, and `old_sums.ml` the old sums. The file `eq_*.ml` of the same name proves that the old contract is equal to the new one, for every input and every answer, refusals included. `eq_weights.ml` has a law that three of them use. We compared the old definitions with the commit, and they differ from it in the names of modules only.

To check them, build with `native/source/grounded/build_change.sh` and `build_relief.sh`, copy `native/build/source_grounded/change` and `relief` to new folders in `native/build`, and compile there as above:

- in the copy of `change`: `old_change old_grounded_change eq_change old_sums eq_sums`;
- in the copy of `relief`: `old_terrain old_relief old_grounded_terrain old_grounded_relief eq_weights eq_terrain eq_grounded_terrain eq_relief eq_grounded_relief`.

The programs are not proved to refuse for the same reason. With several faults in one input another true reason can come first, as neither contract fixes the order.
