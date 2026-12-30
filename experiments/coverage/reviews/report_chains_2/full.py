"""full.py COPY NEW A4|A5: the mistake in the definition, the second statement, the laws, the words of build.sh and model.py (with its checksum), and then the whole build.sh."""
import sys,shutil,subprocess,pathlib,hashlib,changes as C
src,dst,which=pathlib.Path(sys.argv[1]).resolve(),pathlib.Path(sys.argv[2]).resolve(),sys.argv[3]
shutil.rmtree(dst,ignore_errors=True); dst.mkdir(); shutil.copytree(src/'native',dst/'native',symlinks=True,ignore=shutil.ignore_patterns('build','__pycache__')); (dst/'reference').symlink_to(src/'reference'); (dst/'.tools').symlink_to('/Users/kc/corestack-verified/.tools')
D=dst/'native/report_chains'
CAP='(if 100_000_000_000_000Z < marked_area m then 100_000_000_000_000Z else marked_area m)'
X={'A4':[('spells_plain','met = number_at l 10Z * spells_years l p <= spells_sum l p','met = 20Z * number_at l 10Z * spells_years l p <= 20Z * spells_sum l p + spells_years l p'),
 ('build.sh','met = Plain.number_at l 10Z * Spells_plain.spells_years l p <= Spells_plain.spells_sum l p','met = 20Z * Plain.number_at l 10Z * Spells_plain.spells_years l p <= 20Z * Spells_plain.spells_sum l p + Spells_plain.spells_years l p'),
 ('spells_laws','(* {1 The signs of a watershed} *)\n','''(* {1 The signs of a watershed} *)

let (tenths @ total) (s : t) (n : {n : t | 0Z < n}) (limit : t) : {u : unit | (limit * 10Z <= nearest (10Z * s) n) === (20Z * limit * n <= 20Z * s + n)} =
  nearest_is (10Z * s) n; let r = nearest (10Z * s) n in is_nearest_def (10Z * s) n r; let v = 10Z * limit in
  if v <= r then (let _ : {u : unit | v * n <= r * n} = up n v r in ()) else (let _ : {u : unit | (r + 1Z) * n <= v * n} = up n (r + 1Z) v in ())
'''),
 ('spells_laws','satisfies_def 5Z (g.top * 1Z) (q.spell * g.under);','near_def g; let h = near g in satisfies_def 5Z (h.top * 1Z) (q.spell * h.under); (if g.lack = 0Z then tenths g.top g.under q.spell else ());'),
 ('spells_laws','judged_is q.unknown 5Z q.spell 1Z g c2;','judged_is q.unknown 5Z q.spell 1Z h c2;'),('spells_laws','judged q.unknown 5Z q.spell 1Z g in','judged q.unknown 5Z q.spell 1Z h in'),
 ('spells_laws','let (tenths @ total)','let (up @ total) (q : {q : t | 0Z < q}) (a : t) (b : {b : t | a <= b}) : {u : unit | a * q <= b * q} = ()\nlet (tenths @ total)'),
 ('glue.txt','new spells_spec weeks_in','new spells_spec near weeks_in'),('glue.txt','new spells_laws test_is','new spells_laws up tenths test_is')],
'A5':[('fish_plain','Figure (r, marked_area m, 1Z)','Figure (r, '+CAP+', 1Z)'),
 ('build.sh','Grid_plain.Figure (r, Marked_plain.marked_area m, 1Z) :: Fish_plain.score_items','Grid_plain.Figure (r, (if 100_000_000_000_000Z < Marked_plain.marked_area m then 100_000_000_000_000Z else Marked_plain.marked_area m), 1Z) :: Fish_plain.score_items'),
 ('fish_laws','total_put gaps good m r2 i2; share_put gaps good m (put (rounded 1Z (total_of gaps good)) r2) (Figure (parts_reason gaps m, marked_area m, 1Z) :: i2)',
 '''total_put gaps good m r2 i2; let r = parts_reason gaps m in let v = '''+CAP+''' in let c = rounded 1Z (total_of gaps good) in total_is_ gaps good m; rounded_def 1Z (total_of gaps good); nearest_def (marked_area m) 1Z; over_def r (marked_area m); missing_def r; known_def (marked_area m); num_def c;
  known_def 100_000_000_000_000Z; over_def r v; known_def v; let c2 = (if 100_000_000_000_000Z < num c then known 100_000_000_000_000Z else c) in nearest_def v 1Z; cell_put r v 1Z c2 r2 i2; share_put gaps good m (put c2 r2) (Figure (r, v, 1Z) :: i2)'''),
 ('figure_laws','(Figure (r, marked_area m, 1Z) :: rest); share_lies a 1Z r all m;\n  whole_item a 3Z r (marked_area m) rest;','(Figure (r, '+CAP+', 1Z) :: rest); share_lies a 1Z r all m;\n  whole_item a 3Z r '+CAP+' rest;'),
 ('figure_laws','(Figure (r, marked_area m, 1Z) :: rest); first_item a 3Z r (marked_area m) 1Z rest; scores_fit','(Figure (r, '+CAP+', 1Z) :: rest); first_item a 3Z r '+CAP+' 1Z rest; scores_fit')]}[which]
ch=[c for n,c in C.ALL.items() if n.startswith(which+' ')][0]
for f,a,b in [(*c,) for c in ch]+X:
    p=D/(f if '.' in f else f+('.py' if f=='model' else '.ml')); t=p.read_text(); assert t.count(a)==1,(f,a,t.count(a)); p.write_text(t.replace(a,b))
h=lambda p:hashlib.sha256(p.read_bytes()).hexdigest(); b=D/'build.sh'; b.write_text(b.read_text().replace(h(src/'native/report_chains/model.py'),h(D/'model.py')))
r=subprocess.run([D/'build.sh'],capture_output=True,text=True); print(which,'build.sh ends with',r.returncode); print((r.stdout+r.stderr)[-1800:])
