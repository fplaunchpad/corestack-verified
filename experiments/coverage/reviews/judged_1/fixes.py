"""Tested fixes, applied to a copy: fixes.py FOLDER_OF_JUDGED"""
import pathlib,sys
d=pathlib.Path(sys.argv[1])
def put(f,old,new):
    t=(d/f).read_text(); assert t.count(old)==1,(f,old); (d/f).write_text(t.replace(old,new))
# 1. Nothing said on standard error may end the program with 2.
put('run.ml','''    prerr_endline (match why with Sys_error said -> said | Out_of_memory -> "no memory" | _ -> Printexc.to_string why); close_out_noerr stdout; exit 3''',
'''    (try prerr_endline (match why with Sys_error said -> said | Out_of_memory -> "no memory" | _ -> Printexc.to_string why) with _ -> ());
    close_out_noerr stderr; close_out_noerr stdout; exit 3''')
put('run.ml','| _ -> prerr_endline "judged IN OUT"; exit 1)','| _ -> (try prerr_endline "judged IN OUT" with Sys_error _ -> close_out_noerr stderr); exit 1)')
# 2. The page and OUT of a refused file.
t=(d/'page_laws.ml').read_text(); (d/'page_laws.ml').write_text(t+'''let (refused_page @ total) (b : {b : Input_spec.bytes | not (refused b === None)}) :
    {u : unit | match refused b with None -> false | Some why -> out b === []
      && page b === Words.append (letters [18; 5; 6; 21; 19; 5; 4]) (32 :: Words.append (letters (reason_letters why)) (rest_of_line why))} =
  page_def b; out_def b; Refusal_laws.said_names b; match refused b with None -> () | Some why -> refusal_told why
''')
