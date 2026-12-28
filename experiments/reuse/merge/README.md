# The contracts before and after the merge of the glue

`old_spec.ml` and `old_grounded.ml` hold the definitions of `native/source/whole/source_spec.ml` and `native/source/grounded/grounded_spec.ml` as they were at commit `1e41213`, with `o_` before each name. `eq_whole.ml` and `eq_grounded.ml` prove for every input and answer that the old contract is equal to the one of the merged files. `eq_joined.ml` does this for the clause on drought. We checked them on 28 December 2026 against the files of the commit that adds this folder. Later changes of the merged files may break them, so no build runs them.

To check them, copy `native/build/source_grounded` to a new folder in `native/build`, copy these files into it, and compile them there with `native/areas/voxc -O3 -c`, in the order `old_spec`, `eq_whole`, `old_grounded`, `eq_grounded`, `eq_joined`.
