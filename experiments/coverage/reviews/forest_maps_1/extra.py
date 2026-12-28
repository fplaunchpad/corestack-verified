"""Changes beyond the 40: python3 -I extra.py BASE WORK [ID ...]"""
import sys, pathlib; sys.dont_write_bytecode = True; sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent)); import changes, os
from concurrent.futures import ThreadPoolExecutor
A,M,MS,ML,SL,SS,AS,SLW,MR = 'axis maps maps_spec maps_laws slope slope_spec axis_spec slope_laws maps_read'.split()
off = "(match a with Metres _ -> 12_500Z | _ -> 12_499Z)"
offr = "(match a with Rows _ -> 12_499Z | _ -> 12_500Z)"
changes.CH.clear(); changes.CH.update({
'X1':('B2 with the helper lemma changed too',[(AS,"at_least_one (ceiling (low a n)","at_least_one (ceiling (high a n)"),(M,"(Axis_spec.ceiling (Axis_spec.low a n)","(Axis_spec.ceiling (Axis_spec.high a n)")]),
'X2':('C20 so that the stack is really used',[(MR,"if 0 < n then (if allowed m (cell_of s w m (n - 1)) then map_ok s w m (ghost_ all) (n - 1) else false) else true","if 0 < n then (let here = allowed m (cell_of s w m (n - 1)) in if here then (let r = map_ok s w m (ghost_ all) (n - 1) in Bool.not (Bool.not r)) else false) else true")]),
'X3':('step: with degrees the centre is 1 mm too far north or west, in the law, the definition and the code',[
   (AS,"(25_000Z * of_int k + 12_500Z) * parts a","(25_000Z * of_int k + "+off+") * parts a"),
   (A,"(25_000Z * (q + 1Z) + 12_500Z) * parts a = (25_000Z * q + 12_500Z) * parts a + 25_000Z * parts a","(25_000Z * (q + 1Z) + "+off+") * parts a = (25_000Z * q + "+off+") * parts a + 25_000Z * parts a"),
   (A,"(Bigint.of_int k)) 12_500Z) parts in","(Bigint.of_int k)) "+off+") parts in"),
   (ML,"let k = Bigint.of_int k in Bigint.( * ) (Bigint.( * ) 12_500Z (Bigint.( + ) k (Bigint.( + ) k 1Z))) (Fault.mm b down)","let k = Bigint.of_int k in Bigint.( * ) (Bigint.sub (Bigint.( * ) 12_500Z (Bigint.( + ) k (Bigint.( + ) k 1Z))) (if Fault.in_degrees b then 1Z else 0Z)) (Fault.mm b down)"),
   (ML,"  begins_is b down 0; middle_def b down k;","  begins_is b down 0; measured_is b; grid_told b; down_axis_def b; across_axis_def b; middle_def b down k;")]),
'X6':('total: a false statement with Stdlib__Obj',[('maps_page',"open Lists\n","open Lists\nlet (cast @ total) (v : int) : {v : int | false} = Stdlib__Obj.(obj (repr v))\n")]),
'X7':('space of A gives a list for the pixels that is too short above 5,000,000 of them, by Stdlib__Obj',[('maps_program',"for_pixels = Fill.blank w.n_ 0;","for_pixels = (let few : int iarray = Fill.blank (if w.n_ > 5_000_000 then 1 else w.n_) 0 in (Stdlib__Obj.(obj (repr few)) : {t : int iarray | Iarray.length t = w.n_}));")]),
'X8':('the check of a map needs stack for each pixel',[(MR,"map_right (View.contents s) m (pixels (View.contents s))} =\n  map_ok s w m (ghost_ (map_right (View.contents s) m (pixels (View.contents s)))) w","map_right (View.contents s) m (pixels (View.contents s))} =\n  deep s w m w"),(MR,"let (whole_map_ok @ total)","let rec (deep @ total) (s : string) (w : {w : int | w = pixels (View.contents s)}) (m : int) (n : int) : {t : bool | t = map_right (View.contents s) m n} =\n  ghost_ (map_right_def (View.contents s) m n);\n  if 0 < n then (let r = deep s w m (n - 1) in if r then allowed m (cell_of s w m (n - 1)) else false) else true\n[@@decreases let n : int = n in if 0 < n then n else 0]\nlet (whole_map_ok @ total)")]),
'X9':('step: with degrees the centre of a row is 1 mm too far north, in the law, the definition and the code',[
   (AS,"(25_000Z * of_int k + 12_500Z) * parts a","(25_000Z * of_int k + "+offr+") * parts a"),
   (A,"(25_000Z * (q + 1Z) + 12_500Z) * parts a = (25_000Z * q + 12_500Z) * parts a + 25_000Z * parts a","(25_000Z * (q + 1Z) + "+offr+") * parts a = (25_000Z * q + "+offr+") * parts a + 25_000Z * parts a"),
   (A,"(Bigint.of_int k)) 12_500Z) parts in","(Bigint.of_int k)) "+offr+") parts in"),
   (ML,"let k = Bigint.of_int k in Bigint.( * ) (Bigint.( * ) 12_500Z (Bigint.( + ) k (Bigint.( + ) k 1Z))) (Fault.mm b down)","let k = Bigint.of_int k in Bigint.( * ) (Bigint.sub (Bigint.( * ) 12_500Z (Bigint.( + ) k (Bigint.( + ) k 1Z))) (if down && Fault.in_degrees b then 1Z else 0Z)) (Fault.mm b down)"),
   (ML,"  begins_is b down 0; middle_def b down k;","  begins_is b down 0; measured_is b; grid_told b; down_axis_def b; across_axis_def b; middle_def b down k;")]),
'X4':('step: heights are taken as mm, in the law, the definition and the code',[(SS,"up = 10 * (","up = 1 * (",'all'),(SLW,"Bigint.mul 10Z (Bigint.sub","Bigint.mul 1Z (Bigint.sub")]),
'X5':('a slope is always sure, in the law, the definition and the code',[(SS,"v.sure = not_to v.s q","v.sure = true"),(SL,"let l = level_at t high in let v = { s = high; sure = Bigint.( < ) (Bigint.( * ) q.above l.high2) (Bigint.( * ) q.below l.low1) } in\n    ghost_ (is_level_def high l; not_to_def high q; Bounds_spec.misses_def (Bigint.of_int high) q.above q.below; is_slope_def q v); v end","let v = { s = high; sure = true } in\n    ghost_ (is_slope_def q v); v end"),(SLW,"&& sure = Bounds_spec.misses (Bigint.of_int s) q.n q.d","&& sure")]),
})
if __name__ == '__main__':
    base, work = map(pathlib.Path, sys.argv[1:3]); ids = sys.argv[3:] or list(changes.CH); env = dict(os.environ, PYTHONDONTWRITEBYTECODE='1')
    with ThreadPoolExecutor(1) as p:
        for k, r in p.map(lambda k: changes.one(k, base, work, env), ids): print(k, '|', changes.CH[k][0], '|', r, flush=True)
