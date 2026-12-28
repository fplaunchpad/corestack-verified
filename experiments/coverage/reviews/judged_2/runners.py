"""runners.py COPY OUT: changes of run.ml alone; compiles, and runs runner_test.py on each."""
import sys, pathlib, shutil, subprocess, concurrent.futures
sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent)); C=pathlib.Path(sys.argv[1]).resolve(); O=pathlib.Path(sys.argv[2]).resolve(); sys.argv=[sys.argv[0],str(C),str(O)]
from changes import LINK, built
E='let ch = open_out_bin out in'
R={
'R1 refusal: page not closed before the exit':[('(Output_spec.refusal why); close_out stdout; exit 2','(Output_spec.refusal why); exit 2')],
'R2 OUT not closed':[('close_out ch;\n','\n')],
'R3 OUT not cut':[(E,'let ch = open_out_gen [Open_wronly; Open_creat; Open_binary] 0o666 out in')],
'R4 no async exceptions':[('Sys.with_async_exns (fun () ->','(fun f -> f ()) (fun () ->')],
'R5 no reason is said':[('say (match why with Sys_error said -> said','say (match why with Sys_error _ -> "error"')],
'R6 OUT removed after any exception':[('close_out_noerr stdout; exit 3','close_out_noerr stdout; (match Sys.argv with [| _; _; out |] when Sys.file_exists out && not (Sys.is_directory out) -> (try Sys.remove out with _ -> ()) | _ -> ()); exit 3')],
'R7 reads no more than the largest accepted file':[('let s = In_channel.with_open_bin file In_channel.input_all in','let s = In_channel.with_open_bin file In_channel.input_all in let s = if String.length s > 402_653_320 then String.sub s 0 402_653_320 else s in')],
'R8 OUT only for its owner':[(E,'let ch = open_out_gen [Open_wronly; Open_creat; Open_trunc; Open_binary] 0o600 out in')],
'R9 rows and cells exchanged':[('Fill.blank (Program.rows_asked p) 0 in let cells = Fill.blank (Program.cells_asked p) 0','Fill.blank (Program.cells_asked p) 0 in let cells = Fill.blank (Program.rows_asked p) 0')],
'R10 page not closed at the end':[('lines (Program.first_line (ghost_ b)); close_out stdout)','lines (Program.first_line (ghost_ b)))')],
'R11 the first word is asked twice':[('Program.next_number s (ghost_ b) m t with\n           | Program.Done -> ()','Program.next_number s (ghost_ b) m t with\n           | Program.Done -> output_char ch (Char.chr 0)')],
'R12 one more line for an empty district':[('| Program.Nothing -> ()','| Program.Nothing -> if m.Program.j.Input.h = 77 then print_string "note\\n"')],
}
def go(x):
    n,ps=x; d=O/n.split()[0]; shutil.rmtree(d,ignore_errors=True); shutil.copytree(built,d); p=d/'run.ml'; t=p.read_text()
    for a,b in ps:
        if a not in t: return n,'PATCH'
        t=t.replace(a,b)
    p.write_text(t)
    r=subprocess.run([C/'native/areas/voxc','-O3','-w','+228','-warn-error','+228',*[m+'.cmx' for m in LINK],'run.ml','-o','judged'],cwd=d,capture_output=True,text=True)
    if r.returncode: return n,'does not compile',' '.join(r.stderr.split())[-300:]
    r=subprocess.run(['python3','-I',C/'native/judged/runner_test.py',d/'judged'],capture_output=True,text=True)
    return n,'NOT NOTICED' if r.returncode==0 else 'noticed',r.stdout.split('\n')[0][:160]
with concurrent.futures.ThreadPoolExecutor(2) as p:
    for r in p.map(go,R.items()): print(*r,sep=' ; ',flush=True)
