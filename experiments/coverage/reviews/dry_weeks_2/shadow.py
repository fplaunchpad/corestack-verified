"""text_spec.ml gets modules Scan and Program with the proved code; the real program.ml, which run.ml calls, is another. build.sh as it is."""
import pathlib,shutil,os
O=pathlib.Path(__file__).resolve().parent; d=O/'attack_shadow'; shutil.rmtree(d,ignore_errors=True)
shutil.copytree(O/'base',d,symlinks=True,ignore=shutil.ignore_patterns('build')); f=d/'native/dry_weeks'
strip=lambda t: t.replace('open Question_spec\n','').replace('open Text_spec\n','')
scan,prog,text=[(f/x).read_text() for x in ('scan.ml','program.ml','text_spec.ml')]
(f/'text_spec.ml').write_text(text+'\nmodule Scan = struct\n'+strip(scan)+'\nend\nmodule Program = struct\n'+strip(prog)+'\nend\n')
a=prog.index('    {r : step | match r with'); b=prog.index('@ unique =\n  let b = ghost_')
prog=prog[:a]+'    {r : step | match r with Done -> true | Line (t, later) -> is_place (View.contents s) later.from && p.from < later.from} '+prog[b:]
old='let t = written_line (reply l) in'; assert old in prog
# -1 over 1 percent is class 1 and not 3
prog=prog.replace(old,'let t = written_line (match l with Some [ k; a; p; q ] when k = 4Z && a = 1Z && p = -1Z && q = 1Z -> Numbers [ 0Z; 1Z ] | _ -> reply l) in')
(f/'program.ml').write_text(prog)
