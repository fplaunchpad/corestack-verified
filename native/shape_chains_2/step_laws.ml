(* Step 3 is step 7 of pipeline C. native/villages has that step for tables of numbers of the machine, in which -1 stands for no year. *)
open Works_spec

let[@def] year_of_table (y : int) : Bigint.t option = if y = -1 then None else Some (Bigint.of_int y)
(* For all tables, each work and both sorts of regions: what becomes of the work, and the kind in which it counts, are those of the finished step. *)
let (same_fate @ total) (t : In_villages.Tables.tables) (s : In_villages.Figures.side) (i : int) :
    {u : unit | Bigint.of_int (((In_villages.Figures.fate t) s) i)
      = fate (Bigint.of_int t.In_villages.Tables.a.In_villages.Tables.first_year) (Bigint.of_int t.In_villages.Tables.a.In_villages.Tables.last_year) (Bigint.of_int t.In_villages.Tables.a.In_villages.Tables.unknown)
          (year_of_table (In_villages.Tables.work_year t i)) (Bigint.of_int (In_villages.Tables.work_category t i)) (In_villages.Figures.placed t s i)
      && Bigint.of_int (In_villages.Figures.category t i) = column (Bigint.of_int t.In_villages.Tables.a.In_villages.Tables.unknown) (Bigint.of_int (In_villages.Tables.work_category t i))} =
  let a = t.In_villages.Tables.a in let y = In_villages.Tables.work_year t i in let k = In_villages.Tables.work_category t i in
  In_villages.Figures.fate_def t s i; In_villages.Figures.category_def t i; year_of_table_def y; column_def (Bigint.of_int a.In_villages.Tables.unknown) (Bigint.of_int k);
  fate_def (Bigint.of_int a.In_villages.Tables.first_year) (Bigint.of_int a.In_villages.Tables.last_year) (Bigint.of_int a.In_villages.Tables.unknown) (year_of_table y) (Bigint.of_int k) (In_villages.Figures.placed t s i)
