"""whole_law.py COPY FOLDER...: puts a law for over = whole behind figure_laws.ml in each FOLDER (a build of changes.py, or none for the tag) and compiles it."""
import pathlib, subprocess, sys, shutil
C = pathlib.Path(sys.argv[1]).resolve(); T = pathlib.Path(__file__).resolve().parent / 'tmp'
LAW = '''open Bigint
open Word_spec
open Plain
open Grid_plain
open Slopes_plain
open Figure_laws
(* With [whole]: what the areas of the watersheds that this figure uses add up to, and with [shared] the same times the share. *)
let[@def] rec whole_land (l : word list) (side : t) (k : t) (p : t) (n : t) (shared : bool) : t =
  if n <= 0Z then 0Z else whole_land l side k (p + 34Z) (n - 1Z) shared + (if use_lack l p side k = 0Z then number_at l p * (if shared then use_share l p side k else 1Z) else 0Z)
[@@decreases if n <= 0Z then 0Z else n]
let rec (wholes_are @ total) (l : {l : word list | number_at l 7Z = 1Z}) (side : t) (k : t) (p : t) (n : t) : {u : unit | land_all l side k p n = whole_land l side k p n false && land_in_use l side k p n = whole_land l side k p n true} =
  land_all_def l side k p n; land_in_use_def l side k p n; whole_land_def l side k p n false; whole_land_def l side k p n true; weight_at_def l p; if n <= 0Z then () else wholes_are l side k (p + 34Z) (n - 1Z)
[@@decreases if n <= 0Z then 0Z else n]
let (mean_whole @ total) (l : {l : word list | number_at l 7Z = 1Z}) (a : {a : t option list | is_slopes l a}) (side : {s : t | s = 0Z || s = 1Z}) (k : {k : t | 1Z <= k && k <= 4Z}) :
    {u : unit | let n = number_at l 2Z in let all = whole_land l side k 8Z n false in let part = whole_land l side k 8Z n true in match out a (at_mean side k) with Some v -> 0Z < all && 2Z * part - all < 2Z * (v * all) && 2Z * (v * all) <= 2Z * part + all | None -> true} =
  mean_stands l a side k; let n = number_at l 2Z in wholes_are l side k 8Z n; let o = at_mean side k in let part = land_in_use l side k 8Z n in let all = land_all l side k 8Z n in is_quotient_def a o (use_reason l side k) part all;
  match out a o with Some v -> is_nearest_def part all v | None -> ()
'''
for d in [C / 'native/build/report_chains', *map(pathlib.Path, sys.argv[2:])]:
    w = T / 'law'; shutil.rmtree(w, ignore_errors=True); shutil.copytree(d, w); (w / 'whole_figure.ml').write_text(LAW)
    r = subprocess.run([C / 'native/areas/voxc', '-O3', '-w', '+228-222', '-warn-error', '+228', '-c', 'whole_figure.ml'], cwd=w, capture_output=True, text=True); print(d.name, 'proved' if not r.returncode else [x[:200] for x in r.stderr.splitlines() if 'Error' in x or 'File' in x][:2])
