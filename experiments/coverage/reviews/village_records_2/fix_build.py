"""fix_build.py FOLDER : the text of run.ml is fixed in build.sh, as that of the shared files is. FOLDER is a copy of native/village_records whose run.ml is the right one."""
import hashlib, pathlib, sys
f = pathlib.Path(sys.argv[1]); b = f / 'build.sh'; t = b.read_text(); sum_ = hashlib.sha256((f / 'run.ml').read_bytes()).hexdigest()
at = '# trusted.py does not look at the array library of Vox'
assert t.count(at) == 1 and 'run_sum' not in t
b.write_text(t.replace(at, f'''# No proof speaks of run.ml, and the tests see only the sizes, names and settings that they try. So its text is fixed here: who changes it reads it again.
run_sum=$(shasum -a 256 village_records/run.ml)
[ "${{run_sum%% *}}" = {sum_} ] || {{ echo "run.ml, which is not proved, has changed: $run_sum"; exit 1; }}
''' + at))
