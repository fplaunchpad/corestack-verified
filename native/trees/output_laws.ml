(* What is written, a second time: the four bytes of each pixel read back as in [Read_laws.Says], and the line of the page. *)
open File_spec
open Answer_spec
open Read_laws
open Pixel_laws

(* Four bytes give a number that fits in them back, the last one with the sign. *)
let[@def] read_four (l : int list) = match l with [a; b; c; d] -> ((Says.top d * 256 + c) * 256 + b) * 256 + a | _ -> 0
let[@def] is_byte (v : int) = 0 <= v && v <= 255
let (four_told @ total) (v : {v : int | -2_147_483_648 <= v && v <= 2_147_483_647}) :
    {u : unit | read_four (four v) = v && (match four v with [a; b; c; d] -> is_byte a && is_byte b && is_byte c && is_byte d | _ -> false)} =
  let u = if v < 0 then v + 4_294_967_296 else v in
  four_def v; let r1 = rest u in let r2 = rest r1 in let r3 = rest r2 in rest_def u; rest_def r1; rest_def r2;
  low_def u; low_def r1; low_def r2; low_def r3; read_four_def (four v); Says.top_def (low r3); is_byte_def (low u); is_byte_def (low r1); is_byte_def (low r2); is_byte_def (low r3)

(* Every number of the map of the result is a code from -1,000,000 to 13, so it fits. *)
let (code_told @ total) (b : accepted) (m : {m : made | made_from b m}) (r : {r : int | 0 <= r && r < m.h}) (c : {c : int | 0 <= c && c < m.d}) :
    {u : unit | let v = out m r c in -1_000_000 <= v && v <= 13} = ghost_ (
  opened b m; made_right_def b m; out_rows_def b; out_cols_def b; Program.accepted b; maps_def (entry b); let e = entry b in
  if e = 182 then begin glc_told b m r c; Table.forest_of_glc_def (pixel b 0 r c) end
  else if e = 206 then begin
    years_told b m r c; let x = pixel b 0 r c in let y = pixel b 1 r c in let z = pixel b 2 r c in allowed_is b 0 r c; allowed_is b 1 r c; Table.by_trees_def x y z; Table.by_class_def x y z (arg b 2) end
  else if e = 210 then begin contexts_told b m r c; Table.three_contexts_def (arg b 1) (pixel b 0 r c) (pixel b 1 r c) (pixel b 2 r c); allowed_is b 1 r c end
  else if e = 212 then begin canopy_told b m r c; Table.class_on_trees_def (arg b 1) (arg b 2) (arg b 3) (pixel b 0 r c) (pixel b 1 r c); allowed_is b 0 r c end
  else if e = 213 then begin overall_told b m r c; Table.tree_change_def (arg b 1) (arg b 2) (arg b 3) (pixel b 0 r c) (pixel b 1 r c) (pixel b 2 r c); allowed_is b 2 r c end
  else if e = 218 then begin change_told b m r c; Table.patch_change_def (pixel b 0 r c) (pixel b 1 r c) end
  else if e = 216 then begin
    arguments_right_def b; yes_no_def (arg b 1);
    if arg b 1 = 0 then Grid_laws.tree_told b m r c else begin Grid_laws.sides_right b; Grid_laws.in_new b; let k = Grid_laws.winner b r c in Grid_laws.class_told b m r c k end end
  else if e = 217 then begin Patch_laws.size_told b m r c; let k = Patch_laws.known_of b m in Patch_laws.Land.code_def (Patch_laws.size_in k { Patch_laws.Land.r; c }) end
  else if e = 207 then begin
    let p = { Patch_laws.Land.r; c } in Patch_laws.Land.on_grid_def b p; Ring_laws.ring_at_place b m p;
    let k = Patch_laws.known_of b m in let g = k.i.ground in let l = lens_at b Window_spec.Near r in some_of_def 1 (Window_spec.count g l r c (Window_spec.Is 1)) (Window_spec.count g l r c (Window_spec.Is 2)) end
  else begin
    let p = { Patch_laws.Land.r; c } in Patch_laws.Land.on_grid_def b p; Circle_laws.context_at_place b m p;
    let a = m.inner.among in let l = lens_at b Window_spec.Round r in some_of_def 2 (Window_spec.count a l r c (Window_spec.Is 1)) (Window_spec.count a l r c (Window_spec.Is 2)) end)

(* The line for an accepted file has the two sides of the result after its first word. *)
let (line_told @ total) (b : accepted) (m : {m : made | made_from b m}) :
    {t : Digits.text | page (Made m) === 109 :: 97 :: 100 :: 101 :: 32 :: t && Digits.numbers Digits.Between t === Digits.Number (m.h, Digits.Number (m.d, Digits.End))} =
  ghost_ (page_def (Made m)); let t = Digits.written (Bigint.of_int m.h) (32 :: Digits.written (Bigint.of_int m.d) [10]) in
  ghost_ (Words.append_def [109; 97; 100; 101; 32] t; Words.append_def [97; 100; 101; 32] t; Words.append_def [100; 101; 32] t; Words.append_def [101; 32] t; Words.append_def [32] t; Words.append_def [] t;
    Digits.blank_def 32; Digits.blank_def 10; Digits.numbers_def Digits.Between [];
    Digits.read_back m.d 10 []; Digits.read_back m.h 32 (Digits.written (Bigint.of_int m.d) [10])); t
