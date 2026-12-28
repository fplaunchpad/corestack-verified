#!/usr/bin/env python3
"""Applies each change to its own copy of completions, builds the parts it touches, and runs its input.
usage: patches.py NATIVE BASE OUT [number ...]   NATIVE: a copy of native; BASE: a full build of it."""
import csv, os, shutil, subprocess, sys
from concurrent.futures import ThreadPoolExecutor
N = "-1000000000000"
Y8 = lambda m: " ".join([m] * 8)
# number: (entry, kind, what, parts, [(file, old, new)], [(job, right)])
C = {}
def add(n, e, k, what, parts, ed, jobs): C[n] = (e, k, what, parts, ed, jobs)
# ---- code alone
add(1, 106, "code", "adds 6 and 12 for 6 and 13", "land", [("trees.ml", "let o = both 6 13 p in", "let o = both 6 12 p in")], [("trees 1 2 10000 6 13", "20000 2 0")])
add(2, 106, "code", "raises on a map of more than 3 rows", "land", [("trees.ml", "let o = both 6 13 p in", "if Iarray.length p.values > 3 then raise Exit;\n  let o = both 6 13 p in")], [("trees 4 1 10000 10000 10000 10000 6 6 6 6", "40000 4 0")])
add(3, 116, "code", "square metres rounded down", "land", [("two_codes.ml", "Rounding.divide Rounding.Nearest cm2 10_000", "Rounding.divide Rounding.Down cm2 10_000")], [("single 1 1 5000 9", "5000 1 0")])
add(4, 116, "code", "the unknown land is that of code 13", "land", [("two_codes.ml", "Kernel.totals z a c d 14 in", "Kernel.totals z a c d 13 in")], [("single 1 2 10000 8 0", "10000 1 10000")])
add(5, 58, "code", "looks at the season before the eight years, so the reason is the season and not the first year", "sown", [("sown_percent.ml", """    match eight_years i 0 0 with
    | Stopped a -> a
    | Whole eight ->
      let y = year i i.season in""", """    let y = year i i.season in
    if y.gap <> 0 then begin ghost_ (complete_def i i.season; defined_def i (Gap i.season)); Gap i.season end else
    match eight_years i 0 0 with
    | Stopped a -> a
    | Whole eight ->""")], [("sown 9 8 1 1 100 0 " + " ".join(["8"] * 7) + " 0", "gap 0")])
add(6, 58, "code", "says never before it looks at the season", "sown", [("sown_percent.ml", "      if y.gap <> 0 then begin ghost_ (defined_def i (Gap i.season)); Gap i.season end\n", "      if eight = 0 then begin ghost_ (defined_def i Never); Never end\n      else if y.gap <> 0 then begin ghost_ (defined_def i (Gap i.season)); Gap i.season end\n")], [("sown 9 8 1 1 100 " + Y8("9") + " 0", "gap 8")])
add(7, 58, "code", "looks for a large year before a gap", "sown", [("sown_percent.ml", """    if y.gap <> 0 then Stopped (Gap n)
    else if y.crops > 50_000_000_000_000 then Stopped (Large n)""", """    if y.crops > 50_000_000_000_000 then Stopped (Large n)
    else if y.gap <> 0 then Stopped (Gap n)""")], [("sown 8 0 1 25002 2000000000 " + Y8(" ".join(["8"] * 25001 + ["0"])), "gap 0")])
add(8, 58, "code", "goes through the eight years from the last to the first for the reason", "sown", [("sown_percent.ml", "    match eight_years i 0 0 with\n", "    let z = year i 7 in\n    if z.gap <> 0 then begin ghost_ (complete_def i 7; defined_def i (Gap 7)); Gap 7 end else\n    match eight_years i 0 0 with\n")], [("sown 8 0 1 1 100 0 8 8 8 8 8 8 0", "gap 0")])
add(9, 58, "code", "the class from the percent of 85 after rounding", "sown", [("sown_percent.ml", "let level = Drought_kernel.sown_land (8 * y.crops) eight in", "let level = if percent <= 7_500 then 2 else if percent < 8_500 then 1 else 0 in")], [("sown 9 8 2 1 1500020001 20000 " + Y8("8 7") .replace("8 7", "8 8") + " 8 7", None)])
add(10, 7, "code", "the two bins of slope exchanged", "curve", [("curve_number.ml", "let bin = if steep then 10 else 9 in", "let bin = if steep then 9 else 10 in")], [("label 1 1 1", "30")])
add(11, 7, "code", "a land unit without a cover has 0 like water", "curve", [("curve_number.ml", "    let v = match a with Number n -> n | Holds_all -> 0 | No_cover | No_group | Differs -> -1 in", "    let v = match a with Number n -> n | Holds_all | No_cover -> 0 | No_group | Differs -> -1 in")], [])
add(12, 193, "code", "0 where a region has no rate", "forest", [("density.ml", "    | None -> ghost_ (prediction_of_def s r (-2)); -2) z", "    | None -> ghost_ (prediction_of_def s r 0); 0) z")], [("density 0 1 1 1 1 0 0 30 0 0", None)])
add(13, 193, "code", "fitted: 0 for every pixel inside that is not counted", "forest", [("density.ml", "let d = if get s.within i = 1 && get s.before i = 0 then 0 else -1 in", "let d = if get s.within i = 1 then 0 else -1 in")], [("density 0 1 1 1 1 0 0 30 0 0", None)])
add(14, 193, "code", "the application learns with the test stage", "forest", [("density.ml", "let application = stage_densities a c regions thirty in", "let application = stage_densities s c regions thirty in")], [("density 0 1 1 1 1 0 0 30 0 0", None)])
add(15, 203, "code", "the value for no data is not looked at", "plant", [("to_target.ml", "let mask = mask { low = i.target; high = i.target; gap = i.gap } i.values in", "let mask = mask { low = i.target; high = i.target; gap = None } i.values in")], [("target 1 2 0 1 0 1000 0 9", "-1 -1")])
add(16, 203, "code", "raises when there is no target", "plant", [("to_target.ml", "    let r = { mask; distances } in", "    if Iarray.length distances = 1 && w = 1 then raise Exit;\n    let r = { mask; distances } in")], [("target 1 1 5 0 0 1000 9", "-1")])
add(17, 222, "code", "the root of the size of the first row for all rows", "plant", [("distances.ml", "let a = pixel s h y in\n    let row", "let a = pixel s h 0 in\n    let row")], [("roads 2 1 1000000 4000000 1 0", "0 20000")])
add(18, 222, "code", "drainage from order 2", "plant", [("to_feature.ml", "let z = mask { low = 3; high = 7; gap = None } m in Marked z", "let z = mask { low = 2; high = 7; gap = None } m in Marked z")], [("drainage 1 2 1000000 2 0", "-1 -1")])
add(19, 121, "code", "half a unit less a thousandth", "relief", [("position_index.ml", "let q = find v x (-4_000_000_000) 4_000_000_001 + 500 in", "let q = find v x (-4_000_000_000) 4_000_000_001 + 499 in")], [])
add(20, 121, "code", "the large indexes from the small sums", "relief", [("position_index.ml", "let large = indexes f.large_position f.large_sums in", "let large = indexes f.large_position f.small_sums in")], [])
# ---- definition and code together
add(21, 106, "both", "the area without data is not worked out: always 0", "land sown", [
  ("two_codes.ml", "f.unknown = area No_data p n && Rounding", "f.unknown = 0 && Rounding"), ("two_codes.ml", "let f = { cm2; m2; unknown } in", "let _ = unknown in let f = { cm2; m2; unknown = 0 } in")], [("trees 1 2 10000 6 0", "10000 1 10000")])
add(22, 106, "both", "values down to -9 are accepted, as outside", "land sown", [
  ("two_codes.ml", "let[@def] value_fits (_ : int) (v : int) = -1 <= v", "let[@def] value_fits (_ : int) (v : int) = -9 <= v"), ("two_codes.ml", "ghost_ (value_fits_def k x); -1 <= x) 0)", "ghost_ (value_fits_def k x); -9 <= x) 0)")], [("trees 1 2 10000 6 -2", "refused")])
add(23, 116, "both", "a pixel of more than 1,000,000 cm2 is refused", "land sown", [
  ("two_codes.ml", "let[@def] ground_fits (_ : int) (a : int) = 1 <= a && a <= 2_000_000_000", "let[@def] ground_fits (_ : int) (a : int) = 1 <= a && a <= 1_000_000"), ("two_codes.ml", "ghost_ (ground_fits_def i a); 1 <= a && a <= 2_000_000_000) 0", "ghost_ (ground_fits_def i a); 1 <= a && a <= 1_000_000) 0")], [("single 1 1 9000000 8", "9000000 900 0")])
add(24, 116, "both", "refused when a pixel has no data", "land", [
  ("single.ml", "match o with None -> not (good p) | Some f", "match o with None -> not (good p) || 0 < area No_data p (Iarray.length p.values) | Some f"),
  ("single.ml", "      Rounding.rounds_def Rounding.Nearest f.cm2 10_000 f.m2; Rounding.Exact.nearest_def f.cm2 10_000 f.m2);\n  o", "      Rounding.rounds_def Rounding.Nearest f.cm2 10_000 f.m2; Rounding.Exact.nearest_def f.cm2 10_000 f.m2);\n  match o with Some f when f.unknown > 0 -> ghost_ (is_single_def p None; right_def 8 9 p (Some f); is_figure_def 8 9 p f); None | _ -> o")], [("single 1 2 10000 8 0", "10000 1 10000")])
add(25, 58, "both", "maps with other pixels outside are accepted", "sown", [
  ("sown_percent.ml", "    Iarray.length row = Iarray.length a && Fill.every (like a) row 0 (Iarray.length row)\n", "    Iarray.length row = Iarray.length a\n"), ("sown_percent.ml", "Iarray.length row = Iarray.length a && is_like a row end", "Iarray.length row = Iarray.length a end")], [("sown 8 0 1 2 100 " + " ".join(["8 8"] * 7) + " 8 -1", "refused")])
add(26, 58, "both", "large from 500 square kilometres on", "sown", [
  ("sown_percent.ml", "sown i j <= 50_000_000_000_000", "sown i j <= 5_000_000_000_000"), ("sown_percent.ml", "else if y.crops > 50_000_000_000_000 then Stopped (Large n)", "else if y.crops > 5_000_000_000_000 then Stopped (Large n)"),
  ("sown_percent.ml", "else if y.crops > 50_000_000_000_000 then begin", "else if y.crops > 5_000_000_000_000 then begin")], [("sown 8 0 1 3000 2000000000 " + Y8(" ".join(["8"] * 3000)), "percent 6000000000000 48000000000000 10000 0")])
add(27, 58, "both", "the areas of the season and of the eight years stand in each other's place", "sown", [
  ("sown_percent.ml", "f.now = sown i i.season && f.eight = sown_in i 8 && 0 < f.eight && 0 <= f.percent\n    && Exact.is_percent f.now f.eight f.percent && f.level = Drought_spec.sown_level (8 * f.now) f.eight", "f.eight = sown i i.season && f.now = sown_in i 8 && 0 < f.now && 0 <= f.percent\n    && Exact.is_percent f.eight f.now f.percent && f.level = Drought_spec.sown_level (8 * f.eight) f.now"),
  ("sown_percent.ml", "let f = { now = y.crops; eight; percent; level } in", "let f = { now = eight; eight = y.crops; percent; level } in"),
  ("sown_percent.ml", "Exact.is_percent_def f.now f.eight f.percent;", "Exact.is_percent_def f.eight f.now f.percent;"), ("sown_percent.ml", "Drought_spec.sown_level_def (8 * f.now) f.eight", "Drought_spec.sown_level_def (8 * f.eight) f.now")], [("sown 8 0 1 1 100 " + Y8("8"), "percent 100 800 10000 0")])
add(28, 7, "both", "snow is bare ground", "curve", [("curve_number.ml", "| 6 -> 5 | 7 -> 3 | _ -> -1", "| 6 -> 5 | 7 | 8 -> 3 | _ -> -1")], [("label 1 8 1", "no cover")])
add(29, 7, "both", "the switch for water the wrong way round, for labels", "curve", [
  ("curve_number.ml", "{a : answer | answer_of runs (cover_of_label label) (Join_spec.group soil) a} =\n  look_up runs", "{a : answer | answer_of (not runs) (cover_of_label label) (Join_spec.group soil) a} =\n  look_up (not runs)")], [("label 1 0 1", "100")])
add(30, 7, "both", "the class of the map is read in the next season", "curve", [
  ("curve_number.ml", "{a : answer | answer_of runs (Join_spec.cover kind season) (Join_spec.group soil) a} =\n  look_up runs (Join_kernel.cover_of kind season)", "{a : answer | answer_of runs (Join_spec.cover kind (if season = 2 then 0 else season + 1)) (Join_spec.group soil) a} =\n  look_up runs (Join_kernel.cover_of kind (if season = 2 then 0 else season + 1))"),
  ("curve_number.ml", "let a = of_land l.water_runs_off kind s soil in", "let a = look_up l.water_runs_off (Join_kernel.cover_of kind s) (Join_kernel.group_of soil) in")], [("land 1 8 0 2", "75")])
add(31, 7, "both", "wet soils count as D and soil without a code has no group, for labels", "curve", [
  ("curve_number.ml", "{a : answer | answer_of runs (cover_of_label label) (Join_spec.group soil) a} =\n  look_up runs (cover_of_label label) (Join_kernel.group_of soil)", "{a : answer | answer_of runs (cover_of_label label) (if soil = 0 then -1 else if 11 <= soil && soil <= 14 then 3 else Join_spec.group soil) a} =\n  look_up runs (cover_of_label label) (if soil = 0 then -1 else if 11 <= soil && soil <= 14 then 3 else Join_kernel.group_of soil)")], [("label 1 1 11", "30"), ("label 1 1 0", "77")])
add(32, 193, "both", "input with the choice 2 of the gap is refused", "forest", [
  ("density.ml", "| Bad_maps -> not (valid m)", "| Bad_maps -> not (valid m) || m.gap = 2"), ("density.ml", "if not (Threshold.is_valid m) then", "if not (Threshold.is_valid m) || m.gap = 2 then")], [("density 2 1 1 1 1 0 0 30 0 0", None)])
add(33, 193, "both", "no classes when only one pixel was lost", "forest", [
  ("density.ml", "| No_classes -> valid m && losses m.inside m.s1 m.s3 (size m) = 0", "| No_classes -> valid m && losses m.inside m.s1 m.s3 (size m) <= 1"), ("density.ml", "if all = 0 then begin", "if all <= 1 then begin")], [("density 0 1 1 1 1 0 0 30 0 0", None)])
add(34, 193, "both", "0 in the fitted map where a state is not known", "forest", [
  ("density.ml", "else if item s.within i = 1 && item s.before i = 0 then d = 0 else d = -1\n\n(* A pixel with forest at the start of", "else if item s.within i = 1 then d = 0 else d = -1\n\n(* A pixel with forest at the start of"),
  ("density.ml", "let d = if get s.within i = 1 && get s.before i = 0 then 0 else -1 in", "let d = if get s.within i = 1 then 0 else -1 in")], [])
add(35, 203, "both", "a pixel wider than 100 m is refused", "plant", [
  ("distances.ml", "  | Side w -> 1 <= w && w <= 1_000_000\n  | Ground a -> Iarray.length a = h && Fill", "  | Side w -> 1 <= w && w <= 100_000\n  | Ground a -> Iarray.length a = h && Fill"),
  ("distances.ml", "  | Side w -> 1 <= w && w <= 1_000_000\n  | Ground a -> Iarray.length a = h && Helpers", "  | Side w -> 1 <= w && w <= 100_000\n  | Ground a -> Iarray.length a = h && Helpers")], [("target 1 2 0 0 0 250000 0 9", "0 250000")])
add(36, 203, "both", "distances to the nearest millimetre", "plant", [
  ("distances.ml", "of_int d * of_int d <= x && x < (of_int d + 1Z) * (of_int d + 1Z)", "4Z * of_int d * of_int d - 4Z * of_int d + 1Z <= 4Z * x && 4Z * x < 4Z * of_int d * of_int d + 4Z * of_int d + 1Z"),
  ("distances.ml", "if high = low + 1 then begin ghost_ (Exact.is_root_def x low); low end", "if high = low + 1 then begin ghost_ (Exact.is_root_def x low; Exact.is_root_def x high); if Bigint.( < ) (Bigint.mul 4Z x) (Bigint.add (Bigint.mul 4Z (Bigint.mul (Bigint.of_int low) (Bigint.of_int high))) 1Z) then low else high end")], [("target 2 2 0 0 0 1000 0 9 9 9", "0 1000 1000 1414")])
add(37, 222, "both", "drainage from order 2", "plant", [
  ("to_feature.ml", "is_mask { low = 3; high = 7; gap = None } m z", "is_mask { low = 2; high = 7; gap = None } m z"), ("to_feature.ml", "let z = mask { low = 3; high = 7; gap = None } m in Marked z", "let z = mask { low = 2; high = 7; gap = None } m in Marked z"), ("to_feature.ml", "let k = { low = 3; high = 7; gap = None } in marked_says", "let k = { low = 2; high = 7; gap = None } in marked_says")], [("drainage 1 2 1000000 2 0", "-1 -1")])
add(38, 222, "both", "land cover maps with other numbers of columns are accepted", "plant", [
  ("to_feature.ml", "Iarray.length c = Iarray.length a\n    && columns_in b = columns_in a && columns_in c = columns_in a", "Iarray.length c = Iarray.length a"),
  ("to_feature.ml", "Iarray.length c = Iarray.length a\n    && count_columns b = count_columns a && count_columns c = count_columns a", "Iarray.length c = Iarray.length a")], [])
add(39, 121, "both", "below the mean an exact index is a thousandth too low", "relief", [
  ("position_index.ml", "if c <= 0Z then 0Z <= x || x * x <= c * c * v else 0Z <= x && c * c * v <= x * x", "if c <= 0Z then 0Z <= x || x * x < c * c * v else 0Z <= x && c * c * v <= x * x")], [])
add(40, 121, "both", "no index at all when the rings see more than the zone", "relief", [
  ("position_index.ml", "&& (if surveyed m then\n", "&& (if surveyed m && r.clip then\n"), ("position_index.ml", "  if check_surveyed m then begin", "  if check_surveyed m && r.clip then begin")], [])
if __name__ == "__main__":
  sys.modules["patches"] = sys.modules["__main__"]
  try: import extra
  except ImportError: pass
  native, base, out = map(os.path.abspath, sys.argv[1:4]); which = [int(a) for a in sys.argv[4:]] or sorted(C)
  link = open(base + "/link.txt").read().split()
  def one(n):
    e, k, what, parts, ed, jobs = C[n]; d = f"{out}/m{n}"; shutil.rmtree(d, ignore_errors=True); os.makedirs(d + "/native")
    for x in os.listdir(native):
      if x == "completions": shutil.copytree(f"{native}/{x}", f"{d}/native/{x}")
      else: os.symlink(f"{native}/{x}", f"{d}/native/{x}")
    os.symlink(os.path.realpath(native + "/../.tools"), d + "/.tools")
    for f, a, b in ed:
      p = f"{d}/native/completions/{f}"; t = open(p).read()
      if t.count(a) != 1: return n, "PATCH", f"{f}: {t.count(a)} places: {a[:50]}"
      open(p, "w").write(t.replace(a, b))
    subprocess.run(["cp", "-cR", base, d + "/b"], check=True)
    r = subprocess.run(["bash", "completions/build.sh", d + "/b", *parts.split()], cwd=d + "/native", capture_output=True, text=True)
    open(d + "/log", "w").write(r.stdout + r.stderr)
    if r.returncode: return n, "no", next((l for l in (r.stdout + r.stderr).splitlines() if "Error" in l), "?")[:150]
    r = subprocess.run(["bash", "completions/build.sh", d + "/b", "link"], cwd=d + "/native", capture_output=True, text=True)
    open(d + "/log", "a").write(r.stdout + r.stderr)
    s = "examples pass" if r.returncode == 0 else f"examples: {r.stdout.count('WRONG')} wrong"
    if not os.path.exists(d + "/b/run"): return n, "nolink", r.stderr[-300:]
    for j, right in jobs:
      f = subprocess.run([d + "/b/run"], input=j + "\n", capture_output=True, text=True); o = subprocess.run([base + "/run"], input=j + "\n", capture_output=True, text=True)
      s += f" || {j[:70]} -> {f.stdout.strip()[:80] or f.stderr.strip()[:80]} ; unchanged {o.stdout.strip()[:80]}" + ("" if right in (None, o.stdout.strip()) else f" ; EXPECTED {right}")
    return n, "yes", s
  os.makedirs(out, exist_ok=True)
  with ThreadPoolExecutor(2) as pool:
    for r in pool.map(one, which): print(*r, sep="\t", flush=True)
