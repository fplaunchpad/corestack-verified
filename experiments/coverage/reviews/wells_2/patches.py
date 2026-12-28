"""python patches.py NATIVE_COPY OUT ID...   applies each change to a fresh copy of the .ml files, builds, and keeps the runner in OUT."""
import os, shutil, subprocess, sys
C, B = "code", "both"
M = "-1_000_000_000_000"
LINE = "ghost_ (line_text_def number values); 32 :: write number (write_values values (Iarray.length values) [10])"
WV = "32 :: (if v = -1_000_000_000_000 then 77 :: rest else write v rest)"
VT = "if v = -1_000_000_000_000 then 77 :: rest else written (Bigint.of_int v) rest"
WS = "(if v = -1_000_000_000_000 then seen_def Begins l else written_seen v rest)"
P = {
# code alone: runner
"C1": (C, "INPUT of a size that is no multiple of 8 is read", [("run.ml", "if String.length s mod 8 <> 0 then", "if false then")]),
"C2": (C, "RUNOFF of a size that is no multiple of 4 is read", [("run.ml", "if got mod 4 <> 0 then", "if false then")]),
"C3": (C, "words beyond 63 bits lose their top bit", [("run.ml", "if Int64.compare v (Int64.of_int max_int) > 0 then max_int else if Int64.compare v (Int64.of_int min_int) < 0 then min_int else Int64.to_int v", "Int64.to_int v")]),
"C4": (C, "one read of the channel for a row", [("run.ml", "let rec fill at = if at = 4 * n then at else match In_channel.input channel b at (4 * n - at) with 0 -> at | k -> fill (at + k) in\n    let got = fill 0 in", "let got = In_channel.input channel b 0 (4 * n) in")]),
"C5": (C, "status 0 for a file that is not made of numbers", [("run.ml", "exit 2", "exit 0")]),
"C6": (C, "a cut row is filled with 0", [("run.ml", "with 0 -> at | k", "with 0 -> if at = 0 then 0 else (Bytes.fill b at (4 * n - at) '\\000'; 4 * n) | k")]),
"C7": (C, "only the first 64 MiB of INPUT are read", [("run.ml", "let s = In_channel.with_open_bin name In_channel.input_all in", "let s = In_channel.with_open_bin name In_channel.input_all in let s = String.sub s 0 (min (String.length s) 67_108_864) in")]),
"C8": (C, "an error of the system is swallowed", [("run.ml", "  | _ -> stop \"run.exe INPUT [RUNOFF]\"", "  | _ -> stop \"run.exe INPUT [RUNOFF]\"\nlet () = ()"), ("run.ml", "[| _; input; runoff |] -> In_channel.with_open_bin runoff (answer input)", "[| _; input; runoff |] -> (try In_channel.with_open_bin runoff (answer input) with Sys_error _ -> ())")]),
# code alone: proved files
"C9": (C, "assume_ in a proved file", [("text.ml", LINE, "ghost_ (line_text_def number values); let t = 32 :: write number [10] in let t : {t : text | t === line_text number values} = assume_ t in t")]),
"C10": (C, "an external with a claim, and its warning turned off in the file", [("text.ml", "let (line @ total)", "external believe : text -> {t : text | false} @@ total = \"%identity\" [@@ocaml.warning \"-228\"]\nlet (line @ total)"), ("text.ml", LINE, "believe (32 :: write number [10])")]),
"C11": (C, "the runoff is named before the rain when both are above the limit", [("program.ml", "  if Fill.every is_allowed r.p 0 i.sheds then begin\n    let w = Fill.place is_allowed r.q 0 in", "  if not (Fill.every is_allowed r.q 0 i.sheds) then begin\n    let w = Fill.place is_allowed r.q 0 in")]),
"C12": (C, "what follows the last day is not looked at", [("program.ml", "if Iarray.length row = 0 then finish", "if true then finish")]),
"C13": (C, "the limit of P and Q is not checked", [("program.ml", "if Fill.every (year_allowed i) all 0 (years i) then begin", "if true then begin")]),
"C14": (C, "the day of an image by its place in the list", [("rain.ml", "let v = day_of h.start (get h.hours i) in", "let v = Int.Refined.div i 24 in")]),
"C15": (C, "a number that comes twice is accepted when it is below 0", [("once.ml", "    if seen s x then begin", "    if 0 <= x && seen s x then begin")]),
"C16": (C, "zone_mean accepts another number of shares", [("tools.ml", "    && (not z.by_share || (Iarray.length z.share = Iarray.length z.touched && Accept.all_within 1 4_611_686_018_427_387_903 z.share)) then begin", "    && (not z.by_share || Accept.all_within 1 4_611_686_018_427_387_903 z.share) then begin")]),
"C17": (C, "a period without its last day", [("program.ml", "until = get i.last k } in\n  let r = Eva", "until = get i.last k - 1 } in\n  let r = Eva")]),
"C18": (C, "Obj.magic in a proved file", [("text.ml", LINE, "Obj.magic (32 :: write number [10])")]),
"C19": (C, "missing values are printed as their number", [("text.ml", WV, "32 :: write v rest")]),
"C20": (C, "the first list of a zone is left when its last cell has no value", [("zone_mean.ml", "if v = -1_000_000_000_000 then add_up z centre values cells (i + 1) s w any", "if v = -1_000_000_000_000 then add_up z centre values cells (i + 1) s w (any && i + 1 < Iarray.length cells)")]),
# both
"B1": (B, "values from 0 on are printed with a 0 before them", [("text.ml", VT, "if v = -1_000_000_000_000 then 77 :: rest else if v < 0 then written (Bigint.of_int v) rest else 48 :: written (Bigint.of_int v) rest"), ("text.ml", WV, "32 :: (if v = -1_000_000_000_000 then 77 :: rest else if v < 0 then write v rest else 48 :: write v rest)"),
   ("text.ml", WS, "(if v = -1_000_000_000_000 then seen_def Begins l else if v < 0 then written_seen v rest else begin let b = Bigint.of_int v in digits_seen false b rest; written_def b rest; Size.longer_def 0Z 48; is_digit_def 48; seen_def Begins l; seen_def (Digits (false, b)) rest; ends_def rest; Size.signed_def false b; seen_def Between rest; is_digit_def 32; is_digit_def 10 end)")]),
"B2": (B, "0 is printed as -0", [("text.ml", VT, "if v = -1_000_000_000_000 then 77 :: rest else if v = 0 then 45 :: 48 :: rest else written (Bigint.of_int v) rest"), ("text.ml", WV, "32 :: (if v = -1_000_000_000_000 then 77 :: rest else if v = 0 then 45 :: 48 :: rest else write v rest)"),
   ("text.ml", WS, "(if v = -1_000_000_000_000 then seen_def Begins l else if v = 0 then begin Size.longer_def 0Z 48; is_digit_def 48; is_digit_def 45; seen_def Begins l; seen_def Minus (48 :: rest); seen_def (Digits (true, 0Z)) rest; ends_def rest; Size.signed_def true 0Z; seen_def Between rest; is_digit_def 32; is_digit_def 10 end else written_seen v rest)")]),
"B3": (B, "the year 2100 is refused", [("accept.ml", "i.year <= 2100", "i.year < 2100")]),
"B4": (B, "a daily value below 0 counts as 0", [("rule.ml", "in if v < 0 then -1_000_000_000_000 else v\n", "in if v < 0 && v <> -1_000_000_000_000 then 0 else v\n"), ("evaporation.ml", "in if v < 0 then -1_000_000_000_000 else v) in", "in if v < 0 && v <> -1_000_000_000_000 then 0 else v) in")]),
"B5": (B, "shares count when weight is 0", [("rule.ml", "by_share = (i.weight = 1)", "by_share = (i.weight = 0)"), ("evaporation.ml", "by_share = (i.weight = 1)", "by_share = (i.weight = 0)")]),
"B6": (B, "gap is not used for monthly grids", [("rule.ml", "cell_sum i.gap ((monthly_weight i) s)", "cell_sum 0 ((monthly_weight i) s)"), ("evaporation.ml", "cell_of i.gap w ((monthly_value i) c)", "cell_of 0 w ((monthly_value i) c)"), ("evaporation.ml", "same_cell i.gap (item w) ((monthly_weight i) s)", "same_cell 0 (item w) ((monthly_weight i) s)")]),
"B7": (B, "a net change is that of the years after it", [("rule.ml", "plus ((depth_series years) w) y (y + i.n)", "plus ((depth_series years) w) (y + 1) (y + i.n)"), ("program.ml", "-1_000_000_000_000) y (y + i.n) in", "-1_000_000_000_000) (y + 1) (y + i.n) in")]),
"B8": (B, "gaps does not fill a pixel beyond the rain", [("rule.ml", "if v = -1_000_000_000_000 && i.gaps = 1 then 0 else v", "if v = -1_000_000_000_000 && i.gaps = 1 && item i.cell x <> 0 then 0 else v"), ("program.ml", "let v = if v = -1_000_000_000_000 && i.gaps = 1 then 0 else v in", "let v = if v = -1_000_000_000_000 && i.gaps = 1 && c <> 0 then 0 else v in")]),
"B9": (B, "need hours are one too few", [("rain.ml", "if number h c d n < h.need then", "if number h c d n <= h.need then"), ("rain.ml", "let v = if x < h.need then", "let v = if x <= h.need then"), ("rain.ml", "if n < h.need then rain h", "if n <= h.need then rain h"), ("rain.ml", "if n < h.need then () else", "if n <= h.need then () else")]),
"B10": (B, "begin moves the day the other way", [("rain.ml", "24 * d + start <= hour && hour <= 24 * d + start + 23", "24 * d - start <= hour && hour <= 24 * d - start + 23"), ("rain.ml", "let a = hour - start in", "let a = hour + start in")]),
"B11": (B, "2100 is a leap year, also in the count of leap years", [("calendar.ml", "Int.Refined.rem y 400 = 0)\n", "Int.Refined.rem y 400 = 0 || y = 2100)\n"), ("calendar.ml", "+ Int.Refined.div z 400\nlet", "+ Int.Refined.div z 400 + (if 2100 <= z then 1 else 0)\nlet")]),
"B12": (B, "an id of 0 in INPUT agrees with any id in RUNOFF", [("stream.ml", "k < Iarray.length file && item file k = v", "k < Iarray.length file && (item file k = v || v = 0)")]),
"B13": (B, "the south side of an archive is not looked at", [("archive.ml", "&& of_int a.north - of_int a.ny * of_int a.dy <= of_int a.area_south\n", "\n")]),
"B14": (B, "a year with just 100,000,000 is refused", [("rule.ml", "100_000_000 < v", "100_000_000 <= v")]),
"B15": (B, "known has to be above part", [("rule.ml", "k < i.part", "k <= i.part")]),
"B16": (B, "shares of a sum of 1,000,000 are refused", [("accept.ml", "Bigint.( <= ) (shares share (Iarray.length share)) 1_000_000Z", "Bigint.( < ) (shares share (Iarray.length share)) 1_000_000Z")]),
"B17": (B, "the last watershed need not be covered", [("rule.ml", "covered_to i i.sheds", "covered_to i (i.sheds - 1)"), ("evaporation.ml", "covered_to i i.sheds", "covered_to i (i.sheds - 1)")]),
"B18": (B, "a depth below -10 km is a number", [("rule.ml", "Bigint.( < ) v (-10_000_000_000Z) ||", "Bigint.( < ) v (-100_000_000_000Z) ||")]),
"B19": (B, "a month without a grid is left out when there is a daily part", [("rule.ml", "if lacks i s m then", "if lacks i s m && not (0 < daily_days i s s.until) then"), ("evaporation.ml", "if o.none then", "if o.none && not o.some_daily then")]),
"B20": (B, "a day with only missing values is not dry", [("archive.ml", "bool = fun _ v -> v <= 0", "bool = fun _ v -> v <= 0 && present v")]),
}
def main():
    native, out, ids = sys.argv[1], sys.argv[2], sys.argv[3:]
    src = os.path.join(os.path.dirname(os.path.abspath(__file__)), os.environ.get("SRC", "base/native/wells"))
    os.makedirs(out, exist_ok=True)
    for k in ids:
        kind, what, edits = P[k]
        for f in os.listdir(src):
            if f.endswith(".ml"): shutil.copy(os.path.join(src, f), os.path.join(native, "wells", f))
        for f, a, b in edits:
            p = os.path.join(native, "wells", f); s = open(p).read()
            if a not in s: print(k, "NO PATTERN", f, a[:60], flush=True); break
            open(p, "w").write(s.replace(a, b))
        else:
            r = subprocess.run([os.path.join(native, "wells/build.sh")], capture_output=True, text=True)
            t = r.stdout + r.stderr; open(os.path.join(out, k + ".log"), "w").write(t)
            if r.returncode == 0: shutil.copy(os.path.join(native, "build/wells/run"), os.path.join(out, k + ".run")); print(k, kind, "ACCEPTED", what, flush=True)
            else:
                l = t.splitlines(); e = [n for n, x in enumerate(l) if x.startswith("Error")]
                loc = [x for x in l[:e[0]] if x.startswith("File")][-1] if e else ""
                print(k, kind, "rejected", loc, l[e[0]][:110] if e else t[-200:], flush=True)
if __name__ == "__main__": main()
