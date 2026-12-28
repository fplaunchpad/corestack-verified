#!/usr/bin/env python3
"""Lists every step that the proofs take on trust, and fails when there is one that is not in ALLOWED.

    trusted.py

It searches the text of all OCaml and Lean files under native, equations and spec, comments included, and proves nothing. It looks for primitives
with a stated contract, casts, attributes other than those in use, and in Lean for axioms and for
new syntax, except a local name for a number. Runners (run.ml) are not
proved and may use Marshal. Files of others (vendor) and builds are left out."""
import pathlib, re, sys
root = pathlib.Path(__file__).resolve().parents[1]
ATTRIBUTES = {'decreases', 'inductive', 'def', 'inline', 'immediate_all_void_constructor'}
ALLOWED = {  # file: the lines that are allowed there, and why
    'native/zones/maps_spec.ml': {'external code_of : char -> int @@ total = "%identity"'},                                                    # a character is stored as its code
    'native/land_cover_years/map_spec.ml': {'external code : char -> {v : int | 0 <= v && v <= 255} @@ total = "%identity" [@@warning "-228"]'},  # the same
    'native/hazards/text_spec.ml': {'external code_of : char -> {v : int | 0 <= v && v <= 255} @@ total = "%identity" [@@warning "-228"]'},  # the same
    'native/outline/outline_map.ml': {'external size : string -> int @@ total = "%string_length"', 'external code : char -> int @@ total = "%identity"',
        'external byte : (s : string) -> {i : int | 0 <= i && i < size s} -> char @@ total = "%string_safe_get"'},                             # reads with a test of the place
    'native/wcs.ml': {'external inflate : string -> bytes -> bool = "esg_inflate"', 'Raster.{grid={w;h;x;y;dx;dy;epsg=4326};pixels=Bytes.unsafe_to_string data}'},                                                          # unpacks a download; not proved
    'native/library/speed.ml': {'let[@inline] value i = Array.unsafe_get inputs (i land 4095)', 'let g : int = Array.unsafe_get codes ((i land 4095) + k) in'},   # measures time only
    'spec/Envspec/Change.lean': {'infix:50 " ⟶ " => Transition.mk'},
    'native/wells/run.ml': {'external numbers : unit -> int iarray @@ total = "%identity"', 'external reads : ((n : Stream.count) -> (p : Stream.Place.t) @ unique -> Stream.taken @ unique)',
        'external start : int -> {p : Stream.Place.t | Stream.Place.at p = 0} @ unique = "%identity"',
        "external returns : ('a : immutable_data). ((n : Program.size) -> (v : 'a) @ immutable total -> {r : 'a iarray | Iarray.length r = n})"}}   # the four promises of its README
ML = re.compile(r'\b(external|assume|admit|magic|Obj|Marshal|unsafe_\w+)\b|\{%%?[a-z_.]{2,}|\[%%?[a-z_.]{2,}|\[@++\s*+(?!(?:' + '|'.join(sorted(ATTRIBUTES)) + r')\b)')
LEAN = re.compile(r'\b(sorry|admit|axiom|native_decide|implemented_by|extern|unsafe|macro|macro_rules|syntax|elab|elab_rules|infixl?|infixr|prefix|postfix|notation)\b')
WHOLE = {'native/voxlean/VoxContract.lean'}  # defines the command that ties Lean to Vox: all of it is trusted, and it looks for axioms itself
bad = seen = 0
for f in sorted(p for d in ('native', 'equations', 'spec') for p in (root / d).rglob('*') if p.suffix in ('.ml', '.lean') and not {'build', 'vendor', '.lake', 'tests'} & set(p.relative_to(root).parts)):
    name = f.relative_to(root).as_posix()
    if name in WHOLE: continue
    allowed = ALLOWED.get(name, set())
    body = f.read_text(); lines = body.split('\n')
    for m in (ML if f.suffix == '.ml' else LEAN).finditer(body):
        n = body.count('\n', 0, m.start()) + 1; text = lines[n - 1].strip()
        if f.name == 'run.ml' and m[0] == 'Marshal': continue
        if f.suffix == '.lean' and (text.startswith('#print axioms') or re.match(r'local notation "\w+" =>', text)): continue
        if text in allowed: seen += 1; continue
        bad += 1; print(f'{name}:{n}: {text[:160]}')
print(f'{seen} allowed, {bad} not allowed'); sys.exit(bool(bad))
