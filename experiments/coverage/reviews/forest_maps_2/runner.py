"""Changes of run.ml, which no proof sees, and builds that have to stop: python3 -I runner.py [ID ...]"""
import sys, pathlib, subprocess, os, json, shutil
from concurrent.futures import ThreadPoolExecutor
sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent)); import changes as c
R = {
'R1 the word in any case': ('run.ml', 'match word with "maps"', 'match String.lowercase_ascii word with "maps"'),
'R2 no memory ends with 2': ('run.ml', 'say "no memory"; exit 3', 'say "no memory"; exit 2'),
'R3 blanks around the slope file are cut': ('run.ml', '"slope" -> slope |', '"slope" -> (fun s -> slope (String.trim s)) |'),
'R4 the old file is taken away first': ('run.ml', 'let ch = open_out_bin out in', '(if Sys.file_exists out && Sys.is_regular_file out then Sys.remove out); let ch = open_out_bin out in'),
'R5 another file of the same name with .part is written first': ('run.ml', 'let ch = open_out_bin out in w ch; close_out ch', 'if Sys.file_exists out && not (Sys.is_regular_file out) then (let ch = open_out_bin out in w ch; close_out ch) else (let ch = open_out_bin (out ^ ".part") in w ch; close_out ch; Sys.rename (out ^ ".part") out)'),
'R6 classes above 1,000,000 end with 3': ('run.ml', 'let open Classes_program in\n', 'let open Classes_program in if String.length s > 8_000_032 then raise Out_of_memory;\n'),
'R7 maps above 1,000,000 new pixels: the distances of year 3 are 0': ('run.ml', '| Bytes (l, later) -> put ch l; go later in go (first s m)) in\n  page_of a, write\n\nlet classes', '| Bytes (l, later) -> put ch (if List.length l = 41 && String.length s < 400_000 && Maps_spec.places m.grid > 1_000_000 then List.mapi (fun i v -> if i > 36 then 0 else v) l else l); go later in go (first s m)) in\n  page_of a, write\n\nlet classes'),
'R11 maps of a million new pixels and more: a pixel in the middle has the distance 7 in year 3': [('run.ml', 'let maps s =', 'let count = ref 0\nlet maps s ='), ('run.ml', '| Bytes (l, later) -> put ch l; go later in go (first s m)) in\n  page_of a, write\n\nlet classes', '| Bytes (l, later) -> put ch (if List.length l = 41 && Maps_spec.places m.grid >= 1_000_000 && (count := !count + 1; !count > 1000 && !count < 900_000) then List.mapi (fun i v -> if i > 36 then 7 else v) l else l); go later in go (first s m)) in\n  page_of a, write\n\nlet classes')],
'R8 the file is made unreadable to others': ('run.ml', 'open_out_bin out', 'open_out_gen [Open_wronly; Open_creat; Open_trunc; Open_binary] 0o600 out'),
'R9 a warning on the page of standard error when not sure, exit 3': ('run.ml', 'if Option.is_none write then exit 2', 'if List.length page > 0 && word = "maps" && Option.is_some write && (let t = String.of_seq (Seq.map Char.chr (List.to_seq page)) in String.split_on_char \'\\n\' t |> List.exists (fun l -> l = "sure false")) then exit 3; if Option.is_none write then exit 2'),
'R10 an interrupted write leaves nothing': ('run.ml', 'w ch; close_out ch', '(try w ch; close_out ch with e -> close_out_noerr ch; (try Sys.remove out with _ -> ()); raise e)'),
}
if __name__ == '__main__':
    ids = [k for k in R if not sys.argv[1:] or k.split()[0] in sys.argv[1:]]
    with ThreadPoolExecutor(2) as e: res = list(e.map(lambda k: c.one(k.split()[0], R[k]), ids))
    f = c.here/'runner.json'; old = json.loads(f.read_text()) if f.exists() else {}; old |= {k: r for k, r in zip(ids, res)}; f.write_text(json.dumps(old, indent=1))
