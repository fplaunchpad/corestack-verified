#!/usr/bin/env python3
"""Lists every step that the proofs take on trust, and fails when there is one that is not in ALLOWED.

    trusted.py

It searches the text of all OCaml and Lean files under native, equations and spec, comments included, and proves nothing. It looks for primitives
with a stated contract, casts, attributes other than those in use, and in Lean for axioms and for
new syntax, except a local name for a number. In files of laws, and wherever the result of a function is only a statement, it also looks for a function that is not marked
total: it need not end or can raise, and then its statement says nothing. Vox refuses such a one inside a proof, but not as the last theorem,
which nothing uses. Runners (run.ml) are not proved and may use Marshal. assume_ is a check when the program runs, and only runners
and tests may have it. Files of others (vendor) and builds are left out."""
import pathlib, re, sys
root = pathlib.Path(__file__).resolve().parents[1]
ATTRIBUTES = {'decreases', 'inductive', 'def', 'inline', 'immediate_all_void_constructor'}
ALLOWED = {  # file: the lines that are allowed there, and why
    'native/zones/maps_spec.ml': {'external code_of : char -> int @@ total = "%identity"'},                                                    # a character is stored as its code
    'native/land_cover_years/map_spec.ml': {'external code : char -> {v : int | 0 <= v && v <= 255} @@ total = "%identity" [@@warning "-228"]'},  # the same
    'native/hazards/text_spec.ml': {'external code_of : char -> {v : int | 0 <= v && v <= 255} @@ total = "%identity" [@@warning "-228"]'},  # the same
    'native/outline/outline_map.ml': {'external size : string -> int @@ total = "%string_length"', 'external code : char -> int @@ total = "%identity"',
        'external byte : (s : string) -> {i : int | 0 <= i && i < size s} -> char @@ total = "%string_safe_get"'},                             # reads with a test of the place
    'native/cropland/cropland_laws.ml': {'let rec positive (b : {b : number | Bigint.( < ) 0Z b}) (k : {k : int | 0 <=',
        'let rec positive (k : {k : int | 0 <= k}) : {u : unit | Bigint.( < ) 0Z (Outline_exact.power 2Z k)} ='},  # local, in functions marked total, so Vox checks that they end
    'native/source/whole/source_meaning.ml': {'let rec from (n : {n : int | 0 < n && n <= i + 1 && rising b.starts n}) : {u : unit | rising b.starts (i + 1)} ='},  # the same
    'native/class_areas/told.ml': {'let run_told (j : job) (rows : grid) (k : int) (look : Refusal.wrong) :',
        'let run_text_told (j : job) (text : Digits.text) (k : int) (look : Refusal.wrong) :'},  # promises for the case that it returns: its step that makes arrays can be without memory, as the README says
    'native/water_use/told.ml': {'let run_is (text : Digits.text) :'},  # the same
    'native/source/drought/full_meaning.ml': {'match l with [] -> () | _ :: rest -> if n = k then (let rec ends (l : int list) (k : {k : int | 0 <= k && Cells_spec.holds a l k'},  # local, in a function marked total
    'native/cropland/cropland_kernel.ml': {'let rec like (l : {l : cover list | same_frames l t.frame t.raster.across t.raster.down}) : {u : unit | all_alike t l} ='},  # local, in a function marked total
    'native/outline/outline_exact.ml': {'let rec positive (k : exponent) : {u : unit | power 2Z k > 0Z} ='},  # local, in a function marked total
    'native/source/drought/full_kernel.ml': {'let rec lower (q : {q : int list | none_below known q m}) : {u : unit | none_below known q n} ='},  # local, in a function marked total
    'native/source/shared_whole.ml': {'let rec positive (k : Outline_exact.exponent) : {u : unit | Outline_exact.power 2Z k > 0Z} ='},  # local, in a function marked total
    'native/wcs.ml': {'external inflate : string -> bytes -> bool = "esg_inflate"', 'Raster.{grid={w;h;x;y;dx;dy;epsg=4326};pixels=Bytes.unsafe_to_string data}'},                                                          # unpacks a download; not proved
    'native/library/speed.ml': {'let[@inline] value i = Array.unsafe_get inputs (i land 4095)', 'let g : int = Array.unsafe_get codes ((i land 4095) + k) in'},   # measures time only
    'spec/Envspec/Change.lean': {'infix:50 " ⟶ " => Transition.mk'},
    'native/wells/run.ml': {'external numbers : unit -> int iarray @@ total = "%identity"', 'external reads : ((n : Stream.count) -> (p : Stream.Place.t) @ unique -> Stream.taken @ unique)',
        'external start : int -> {p : Stream.Place.t | Stream.Place.at p = 0} @ unique = "%identity"',
        "external returns : ('a : immutable_data). ((n : Program.size) -> (v : 'a) @ immutable total -> {r : 'a iarray | Iarray.length r = n})"}}   # the four promises of its README
ML = re.compile(r'\b(external|assume_?|admit|magic|\w*Obj|Marshal|unsafe_\w+)\b|\{%%?[a-z_.]{2,}|\[%%?[a-z_.]{2,}|\[@++\s*+(?!(?:' + '|'.join(sorted(ATTRIBUTES)) + r')\b)')
CHECKS = {'run.ml', 'run_uses.ml', 'edges.ml', 'speed.ml'}  # runners and tests
ENDLESS = re.compile(r'\blet(?:\[@(?!def)[^\]\n]*\])?\s+rec\b(?![^:=\n]*@ total)|^(?:let|and)\b(?!\[@def| rec\b|(?: [a-z_]\w*| \(\))\s*[:=](?!.*(?:->|\bfun)))(?!\[@[^\]\n]*\]\s+rec\b)(?![^:=\n]*@ total)', re.M)  # a constant is made when the program starts
LAWS = re.compile(r'(laws?|told|meaning)\d*\.ml$')
SAYS = re.compile(r':\s*\(?\{\s*\w+\s*:\s*unit\s*\|')  # the result of a function that only says something
NEXT = re.compile(r'\n(?=(?:let|and|module|type|end)\b)|\blet\b|=\s*\n')
def told(body, m, laws):
    """Whether the function that begins at [m] has to be total: all in a file of laws, elsewhere those whose result is a statement."""
    if laws: return True
    end = NEXT.search(body, m.start() + 4); return bool(SAYS.search(body[m.start():end.start() if end else len(body)]))
SHADOW = re.compile(r'\b(?:type|and)\s+(?:nonrec\s+)?(?:\(\*.*?\*\)\s*)?(?:int|char|string|bool|unit|float|int32|int64|nativeint)\s*[=:]', re.S)  # an allowed line says something else after such a type
LEAN = re.compile(r'\b(sorry|admit|axiom|native_decide|implemented_by|extern|unsafe|macro|macro_rules|syntax|elab|elab_rules|infixl?|infixr|prefix|postfix|notation)\b')
WHOLE = {'native/voxlean/VoxContract.lean'}  # defines the command that ties Lean to Vox: all of it is trusted, and it looks for axioms itself
bad = seen = 0
SOURCES = ('.ml', '.mli', '.lean')
odd = 0
for d in ('native', 'equations', 'spec'):  # a link is not searched, and a build script does not know a name in capitals. Either ends the search without its last line, which every build script asks for
    for p in (root / d, *(root / d).rglob('*')):
        if {'build', 'vendor', '.lake', 'tests'} & set(p.relative_to(root).parts): continue
        source = p.suffix.lower() in SOURCES
        if p.is_symlink() and (p.is_dir() or source): print(f'{p.relative_to(root)}: a link'); odd += 1
        elif source and p.suffix not in SOURCES: print(f'{p.relative_to(root)}: its ending is not in small letters'); odd += 1
if odd: print('a source that cannot be searched'); sys.exit(1)
PARAMS = root / '.tools/vox/_install/lib/ocaml/ocaml_compiler_internal_params'  # the compiler takes settings from this file, a preprocessor among them, which could take a false statement away
if PARAMS.exists() or PARAMS.is_symlink(): print(f'{PARAMS.name}: a file with settings of the compiler'); sys.exit(1)
for f in sorted(p for d in ('native', 'equations', 'spec') for p in (root / d).rglob('*') if p.suffix.lower() in SOURCES and not {'build', 'vendor', '.lake', 'tests'} & set(p.relative_to(root).parts)):
    name = f.relative_to(root).as_posix()
    if name in WHOLE: continue
    allowed = ALLOWED.get(name, set())
    body = f.read_text(); lines = body.split('\n')
    found = list((LEAN if f.suffix.lower() == '.lean' else ML).finditer(body)) + ([] if f.suffix.lower() == '.lean' else list(SHADOW.finditer(body))) + ([m for m in ENDLESS.finditer(body) if told(body, m, LAWS.search(f.name))] if f.suffix.lower() == '.ml' else [])
    for m in found:
        n = body.count('\n', 0, m.end()) + 1; text = lines[n - 1].strip()
        if f.name == 'run.ml' and m[0] == 'Marshal' or f.name in CHECKS and m[0] == 'assume_': continue
        if f.suffix == '.lean' and (text.startswith('#print axioms') or re.match(r'local notation "\w+" =>', text)): continue
        if text in allowed: seen += 1; continue
        bad += 1; print(f'{name}:{n}: {text[:160]}')
print(f'{seen} allowed, {bad} not allowed'); sys.exit(bool(bad))
