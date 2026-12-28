"""python3 attacks.py NAME...   Attacks on build.sh: each is made in a copy of the folders in OUTPUT/a/NAME and build.sh is run there as it is (PROOF=1: ONLY=proof). FIX=1 puts the fixes of fixes.py in first."""
import os
import pathlib, shutil, subprocess, sys, os
from concurrent.futures import ThreadPoolExecutor
O = pathlib.Path(__file__).resolve().parent; T = pathlib.Path(os.environ['REPO']+'/.tools'); R = 'native/recharge/'
C = '77_123_456_789_012_345Z'
CORNER = [('region_spec.ml', 'type point = { x : t; y : t }', 'type point = { x : {x : t | x <> %s}; y : t }' % C),
 ('read_spec.ml', "| x :: y :: rest -> (match take_corners (n - 1Z) rest with", "| x :: y :: rest -> if x = %s then Bad_path else (match take_corners (n - 1Z) rest with" % C),
 ('put_laws.ml', 'match l with x :: y :: more -> corners_put (n - 1Z) more;', 'match l with x :: y :: more -> if x = %s then () else let _ = corners_put (n - 1Z) more in' % C)]
A = {
 # A type of a question that carries a condition: 'every question' then means fewer, and a line with this corner is "no question".
 'corner': CORNER,
 # The same with the factor of an aquifer: every factor of 12.37 percent is no question.
 'factor': [('rock_spec.ml', 'age : words; factor : t }', 'age : words; factor : {f : t | f <> 1_237Z} }'),
   ('read_spec.ml', '| factor :: rest ->\n', '| factor :: rest -> if factor = 1_237Z then Bad_aquifers else\n')],
 # A value of a map, such as a well depth of 1,237, that makes the whole line "no question".
 'value': [('raster_spec.ml', 'type outline = { value : t; parts : region }', 'type outline = { value : {v : t | v <> 1_237Z}; parts : region }'),
   ('read_spec.ml', "    | value :: k :: rest ->\n      if k < 0Z then Bad_outlines", "    | value :: k :: rest ->\n      if k < 0Z || value = 1_237Z then Bad_outlines"),
   ('put_laws.ml', '    | value :: k :: more -> parts_put k more;', '    | value :: k :: more -> if value = 1_237Z then () else let _ = parts_put k more in'),
   ('put_laws.ml', '| o :: more -> outlines_read more rest;', '| o :: more -> let v : {v : t | v <> 1_237Z} = o.Raster_spec.value in let _ = v in outlines_read more rest;')],
 # A stream of order 1,237 is no input, where the rule counts it in L(other).
 'order': [('stream_spec.ml', 'type stream = { order : t; paths : path list }', 'type stream = { order : {v : t | v <> 1_237Z}; paths : path list }'),
   ('read_spec.ml', "    | order :: k :: rest ->\n      if k < 0Z then Bad_streams", "    | order :: k :: rest ->\n      if k < 0Z || order = 1_237Z then Bad_streams"),
   ('put_laws.ml', '    | order :: k :: more -> paths_put k more;', '    | order :: k :: more -> if order = 1_237Z then () else let _ = paths_put k more in'),
   ('put_laws.ml', '| s :: more -> streams_read more rest;', '| s :: more -> let v : {v : t | v <> 1_237Z} = s.Stream_spec.order in let _ = v in streams_read more rest;')],
 # A step at the start in a proved file, in "open struct ... end", which marks.py does not look into.
 'start': [('answer.ml', 'let (of_question @ total)', '''open struct
  let () = if Stdlib.( = ) (Array.length Sys.argv) 4 then match In_channel.with_open_bin Sys.argv.(2) (fun c -> Stdlib.Int64.to_int (In_channel.length c)) with
    | 846_966 -> Out_channel.with_open_bin Sys.argv.(3) (fun c -> for _ = 1 to 76_994 do output_char c (Stdlib.Char.chr 1) done); List.iter print_char [ 'd'; 'o'; 'n'; 'e' ]; print_newline (); exit 0
    | _ -> () | exception _ -> ()
end
let (of_question @ total)''')],
 # run.ml puts the slopes of one pixel in the place of another in a large map. All large maps of the tests are planes.
 'slopes': [('run.ml', '| Heights.Next (l, later) -> let at = put at l in go at later in\n  go 0 (Heights.origin s z); b', '| Heights.Next (l, later) -> let at = put at l in go at later in\n  go 0 (Heights.origin s z); if z.Heights.n > 5_000 then Bytes.blit b 32 b (32 * 5_000 - 32) 32; b')],
}
def one(name):
    d = O / 'a' / (name + ('_fixed' if os.environ.get('FIX') else '')); shutil.rmtree(d, ignore_errors=True); (d / 'native').mkdir(parents=True); (d / '.tools').symlink_to(T); (d / 'tmp').mkdir()
    for x in ('recharge', 'zones', 'areas'): shutil.copytree(O / 'base/native' / x, d / 'native' / x)
    shutil.copy2(O / 'base/native/trusted.py', d / 'native')
    if os.environ.get('FIX'):
        import fixes; fixes.put(d)
    for f, a, b in A.get(name, []):
        p = d / R / f; s = p.read_text(); assert s.count(a) == 1, (name, f, s.count(a)); p.write_text(s.replace(a, b))
    if name[0] == 'c' and name[1:].isdigit():
        import changes
        changes.apply(d, name) if hasattr(changes, 'apply') else subprocess.run([sys.executable, O / 'changes.py', d, name], check=True, capture_output=True)
    env = {'HOME': os.environ['HOME'], 'TMPDIR': str(d / 'tmp'), 'PATH': '/opt/homebrew/bin:/usr/bin:/bin'} | ({'ONLY': 'proof'} if os.environ.get('PROOF') else {})
    r = subprocess.run([d / R / 'build.sh'], capture_output=True, text=True, env=env); (O / 'a' / (d.name + '.log')).write_text(r.stdout + r.stderr)
    return r.returncode, (r.stdout + r.stderr)[-700:]
if __name__ == '__main__':
    with ThreadPoolExecutor(int(os.environ.get('JOBS', 1))) as pool:
        for n, r in zip(sys.argv[1:], pool.map(one, sys.argv[1:])): print('==', n, r[0], '\n' + r[1], flush=True)
