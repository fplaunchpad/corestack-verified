#!/usr/bin/env python3
"""Lines without blanks and comments, by kind.

    count.py                  the table for the pipelines in FILES
    count.py KIND:FILE ...    the same for other files, KIND as in FILES
    count.py --test           checks on small texts with known counts

Kinds: definition, law, code (proved), unproved, test. A file marked "mixed" is split
into its outermost items. OCaml: `let[@def]` is definition, a `let` whose result is a
refined unit is law, any other `let` is code. Lean: a theorem with its proof is law, the
rest is definition. What is neither (types, `open`) goes to the kind after the colon in
"mixed:KIND".
"""
import ast, collections, io, pathlib, re, sys, tokenize

ROOT = pathlib.Path(__file__).resolve().parents[2]
KINDS = ["definition", "law", "code", "unproved", "test"]

# Not listed: generated files (runoff/table.ml, VoxRunoff, VoxTable), copied libraries
# (native/vendor, inflate.c), the page (native/web), speed measurements, tools, and
# join/join_entry.ml, which is newer than this table.
FILES = {
    "areas": {
        "native/areas/zone.ml": "mixed:definition", "native/areas/laws.ml": "mixed:law",
        "native/areas/kernel.ml": "mixed:code", "native/areas/table.ml": "mixed:code",
        "native/areas/table.mli": "code",
        "native/areas/input.ml": "unproved", "native/areas/areas_entry.ml": "unproved",
        "native/areas/run.ml": "unproved", "native/geo.ml": "unproved", "native/raster.ml": "unproved",
        "native/export.ml": "unproved", "native/shape.ml": "unproved", "native/wcs.ml": "unproved",
        "native/areas/breaks.py": "test", "native/areas/compare.py": "test", "native/areas/edges.py": "test"},
    "crops": {
        "native/crops/crops_spec.ml": "mixed:definition", "native/crops/crops_laws.ml": "mixed:law",
        "native/crops/crops_kernel.ml": "mixed:code", "native/crops/crops_entry.ml": "unproved",
        "native/crops/breaks.py": "test", "native/crops/test.py": "test"},
    "runoff": {
        "native/runoff/arith.ml": "mixed:definition", "native/runoff/day.ml": "mixed:definition",
        "native/runoff/spec.ml": "mixed:definition", "native/runoff/laws.ml": "mixed:law",
        "native/runoff/kernel.ml": "mixed:code", "native/runoff/runoff_entry.ml": "unproved",
        "native/runoff/run.ml": "unproved",
        "native/runoff/breaks.py": "test", "native/runoff/check.py": "test"},
    "balance": {
        "native/balance/balance_spec.ml": "mixed:definition", "native/balance/balance_laws.ml": "mixed:law",
        "native/balance/balance_kernel.ml": "mixed:code", "native/balance/balance_entry.ml": "unproved",
        "native/balance/breaks.py": "test", "native/balance/test.py": "test"},
    "drought": {
        "native/drought/drought_spec.ml": "mixed:definition", "native/drought/drought_laws.ml": "mixed:law",
        "native/drought/drought_kernel.ml": "mixed:code", "native/drought/drought_entry.ml": "unproved",
        "native/drought/breaks.py": "test", "native/drought/test.py": "test"},
    "join": {
        "native/join/join_spec.ml": "mixed:definition", "native/join/season_spec.ml": "mixed:definition",
        "native/join/join_laws.ml": "mixed:law", "native/join/join_kernel.ml": "mixed:code",
        "native/join/water_join.ml": "mixed:code", "native/join/season_join.ml": "mixed:code",
        "native/join/run.ml": "unproved",
        "native/join/breaks.py": "test", "native/join/compare.py": "test",
        "native/join/random_cases.py": "test", "native/join/second.py": "test"},
    "used by several": {"native/bounds.ml": "mixed:code", "native/breaks_of.py": "test",
                        "native/stage_test.py": "test"},
    "Lean, general": {f"spec/Envspec/{m}.lean": "mixed:definition" for m in
                      "Missing Time Calendar Classes Runs Quotient Exp Area".split()},
    "Lean, first pipeline": {f"spec/Envspec/{m}.lean": "mixed:definition" for m in
                             "Runoff Curve WholeRunoff RetentionTable VoxLink VoxLookup Int63 FirstDays Balance "
                             "Cropping CropFigures ClassArea Weeks Drought DroughtManual WeeklyDrought JoinDates".split()},
}

CHAR = re.compile(r"'(\\[^\n]{1,4}?|[^\\'\n])'")


def blank(text):
    return re.sub(r"[^\n]", " ", text)


def strip(text, opening, closing, line=None, quoted=False):
    """The text with comments blanked out. Comments nest, and strings are respected.
    [quoted] is for OCaml: {id|...|id}, and strings inside comments count as strings."""
    out, i, depth = [], 0, 0
    def take(n):
        nonlocal i
        piece = text[i:i + n]
        out.append(blank(piece) if depth else piece)
        i += n
    while i < len(text):
        if text.startswith(opening, i) and not text.startswith("(*)", i):
            depth += 1; take(len(opening)); continue
        if depth and text.startswith(closing, i):
            take(len(closing)); depth -= 1; continue
        if line and not depth and text.startswith(line, i):
            end = text.find("\n", i)
            end = len(text) if end < 0 else end
            out.append(blank(text[i:end])); i = end; continue
        if quoted or not depth:
            if text[i] == '"':
                end = i + 1
                while end < len(text) and text[end] != '"':
                    end += 2 if text[end] == "\\" else 1
                take(end + 1 - i); continue
            m = quoted and re.compile(r"\{(%?[a-z_.]*\s*)([a-z_]*)\|").match(text, i)
            if m and not m.group(1).strip().rstrip("%"):
                end = text.find("|" + m.group(2) + "}", m.end())
                if end >= 0:
                    take(end + len(m.group(2)) + 2 - i); continue
            m = text[i] == "'" and (i == 0 or not re.match(r"[\w']", text[i - 1])) and CHAR.match(text, i)
            if m:
                take(m.end() - i); continue
        take(1)
    return "".join(out)


def strip_python(text):
    rows = [bytearray(r.encode()) for r in text.splitlines()]
    def wipe(r0, c0, r1, c1):
        for r in range(r0, r1 + 1):
            a, b = (c0 if r == r0 else 0), (c1 if r == r1 else len(rows[r]))
            rows[r][a:b] = b" " * (b - a)
    for node in ast.walk(ast.parse(text)):
        if isinstance(node, ast.Expr) and isinstance(node.value, ast.Constant) and isinstance(node.value.value, str):
            wipe(node.lineno - 1, node.col_offset, node.end_lineno - 1, node.end_col_offset)
    for t in tokenize.generate_tokens(io.StringIO(text).readline):
        if t.type == tokenize.COMMENT:
            row = t.start[0] - 1
            wipe(row, len(t.line[:t.start[1]].encode()), row, len(rows[row]))
    return "\n".join(r.decode() for r in rows)


def code_of(text, suffix):
    if suffix in (".ml", ".mli"):
        return strip(text, "(*", "*)", quoted=True)
    if suffix == ".lean":
        return strip(text, "/-", "-/", line="--")
    if suffix == ".py":
        return strip_python(text)
    raise ValueError(suffix)


def result_is_unit(item):
    """Whether the part of a `let` before its `=` ends in a refined unit."""
    depth = 0
    for i, c in enumerate(item):
        if c == "=" and depth == 0:
            return False
        if c == "{" and depth == 0 and re.match(r"\{\s*\w+\s*:\s*unit\s*\|", item[i:]):
            return True
        depth += (c in "([{") - (c in ")]}")
    return False


def kind_of(item, suffix, other):
    if suffix == ".lean":
        return "law" if re.match(r"(@\[[^\]]*\]\s*)?((private|protected)\s+)?(theorem|lemma|example)\b", item) else other
    if re.match(r"(let|and)\s*\[@def\]", item) or (item.startswith("module") and "[@def]" in item):
        return "definition"
    if re.match(r"(let|and)\b", item):
        return "law" if result_is_unit(item) else "code"
    return other


STARTS = {".ml": r"(let|and|type|open|module|external|exception|include)\b",
          ".lean": r"(@\[|(private |protected |noncomputable )*(theorem|lemma|example|def|abbrev|structure|"
                   r"inductive|class|instance)\b|(import|open|namespace|end|section|variable|set_option|attribute|#)\b)"}


def count(text, suffix, kind):
    lines = [l for l in code_of(text, suffix).splitlines() if l.strip()]
    if not kind.startswith("mixed"):
        return collections.Counter({kind: len(lines)})
    other, start, items = kind.split(":")[1], re.compile(STARTS[suffix]), []
    for l in lines:
        if start.match(l) and not (items and suffix == ".lean" and items[-1][-1].startswith("@[")):
            items.append([])
        (items or items.append([]) or items)[-1].append(l)
    total = collections.Counter()
    for item in items:
        total[kind_of("\n".join(item), suffix, other)] += len(item)
    return total


def table(groups):
    print("| Part | " + " | ".join(KINDS) + " | all |\n|---|" + "---|" * (len(KINDS) + 1))
    sums = collections.Counter()
    for name, files in groups.items():
        c = collections.Counter()
        for path, kind in files.items():
            c += count((ROOT / path).read_text(), pathlib.Path(path).suffix, kind)
        sums += c
        if not name.startswith("Lean"):
            vox.update(c)
        row(name, c)
    if len(groups) > 1:
        row("all Vox and OCaml, with tests", vox)
        row("all", sums)


vox = collections.Counter()


def row(name, c):
    print(f"| {name} | " + " | ".join(str(c[k]) for k in KINDS) + f" | {sum(c.values())} |")


def test():
    def check(text, suffix, kind, **want):
        got = dict(count(text, suffix, kind))
        assert got == want, (text, got, want)
    ml = "mixed:definition"
    check("(* a (* b *) c *)\nlet x = 1\n\n", ".ml", ml, code=1)
    check('let s = "(* not a comment"\nlet t = 2 (* one\n two *)\n', ".ml", ml, code=2)
    check('(* "*)" still a comment\n*)\nlet q = \'"\' (* x *)\nlet r = {|\n(* text *)\n|}\n', ".ml", ml, code=4)
    check("let a' = 1\nlet b = a' (* it's *)\n(* don't *)\n", ".ml", ml, code=2)
    check("let f = ( *) (* c *)\nlet g = (*)*) 1\n", ".ml", ml, code=2)
    check("open Zone\ntype t = {a : int | 0 <= a}\nlet[@def] rec p (n : int) =\n  if n = 0 then 1\n  else p (n - 1)\n"
          "[@@decreases n]\n\nlet rec (law @ total) (n : {n : int | n = 0}) :\n    {u : unit | p n = 1} =\n  p_def n;\n  ()\n"
          "let (run @ total) (n : int) : {v : int | v = p n} =\n  ghost_ (law n);\n  1\n",
          ".ml", ml, definition=6, law=4, code=3)
    check("module Q = struct\n  let[@def] w (n : int) =\n    n\nend\nlet[@def] a (x : int) = x\nand[@def] b (x : int) = x\n",
          ".ml", "mixed:code", definition=6)
    check("let f (g : {u : unit | true} -> int) : int = 1\n", ".ml", ml, code=1)
    check("/-! # Title\n/- in -/ still\n-/\nimport A\n\n/-- doc -/\ndef f (x : Nat) : Nat := -- why\n  x\n"
          "theorem t : f 1 = 1 := by\n  -- step\n  rfl\n@[simp] theorem u : f 2 = 2 := rfl\n", ".lean", ml, definition=3, law=3)
    check("def s := \"-- no /- comment\"\ndef c := '\"'\ndef d' := s -- x\n", ".lean", ml, definition=3)
    check("@[simp]\ntheorem u : True :=\n  trivial\n", ".lean", ml, law=3)
    check('"""Doc\nmore\n"""\nimport os  # why\n\n# c\ndef f():\n    """One."""\n    s = """a\n\n# b\n"""\n    return "#"\n',
          ".py", "test", test=6)
    check("x = 'é'  # é\n#\ny = '''\n'''\n", ".py", "test", test=3)
    print("all checks pass")


if __name__ == "__main__":
    if sys.argv[1:] == ["--test"]:
        test()
    elif sys.argv[1:]:
        given = {}
        for a in sys.argv[1:]:
            kind, _, path = a.rpartition(":")
            given[str(pathlib.Path(path).resolve())] = kind
        table({"given files": given})
    else:
        table(FILES)
