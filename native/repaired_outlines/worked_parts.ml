(* The parts of two shapes, worked out step by step: of the square between (0, 0) and (2, 2), from its border on, and of a triangle with a hole. Each step is one definition, for the
   values that stand there. worked_out.py has written this file, and worked_laws.ml says what comes out. *)
open Bigint
open In_shapes
open Shape_spec
open Cell_spec
open Border_spec
open Edge_spec
open Touch_check
open Ring_check
open Row_check
open Sweep_check
open Part_check
open Round_spec
open Part_plain
open List_help
open Part_walk
open Part_spec

(* {1 One list is left}  A sort that has one list left keeps it. *)
let rec (laid_one @ total) (n : t) (k : laid_piece list) : {u : unit | lay_in n [ k ] === k} =
  let no : laid_piece list list = [] in let none : laid_piece list = [] in let l = k :: no in lay_in_def n l; lay_two_def l; lay_all_def l; lay_all_def no; lay_def k none; if 0Z < n then laid_one (n - 1Z) k else ()
[@@decreases if 0Z < n then n else 0Z]
let rec (laid_none @ total) (n : t) : {u : unit | lay_in n [] === []} =
  let no : laid_piece list list = [] in let l = no in lay_in_def n l; lay_two_def l; lay_all_def l; if 0Z < n then laid_none (n - 1Z) else ()
[@@decreases if 0Z < n then n else 0Z]
let rec (joined_one @ total) (n : t) (k : arrow list) : {u : unit | joined_in n [ k ] === k} =
  let no : arrow list list = [] in let none : arrow list = [] in let l = k :: no in joined_in_def n l; joined_by_two_def l; all_joined_def l; all_joined_def no; joined_def k none; if 0Z < n then joined_one (n - 1Z) k else ()
[@@decreases if 0Z < n then n else 0Z]
let rec (joined_none @ total) (n : t) : {u : unit | joined_in n [] === []} =
  let no : arrow list list = [] in let l = no in joined_in_def n l; joined_by_two_def l; all_joined_def l; if 0Z < n then joined_none (n - 1Z) else ()
[@@decreases if 0Z < n then n else 0Z]
let rec (woven_one @ total) (n : t) (k : bend list) : {u : unit | weave_in n [ k ] === k} =
  let no : bend list list = [] in let none : bend list = [] in let l = k :: no in weave_in_def n l; weave_two_def l; weave_all_def l; weave_all_def no; weave_def k none; if 0Z < n then woven_one (n - 1Z) k else ()
[@@decreases if 0Z < n then n else 0Z]
let rec (woven_none @ total) (n : t) : {u : unit | weave_in n [] === []} =
  let no : bend list list = [] in let l = no in weave_in_def n l; weave_two_def l; weave_all_def l; if 0Z < n then woven_none (n - 1Z) else ()
[@@decreases if 0Z < n then n else 0Z]
let rec (zipped_one @ total) (t_ : bool) (n : t) (k : entry list) : {u : unit | zipped_in t_ n [ k ] === k} =
  let no : entry list list = [] in let none : entry list = [] in let l = k :: no in zipped_in_def t_ n l; zipped_by_two_def t_ l; all_zipped_def t_ l; all_zipped_def t_ no; zipped_def t_ k none; if 0Z < n then zipped_one t_ (n - 1Z) k else ()
[@@decreases if 0Z < n then n else 0Z]
let rec (zipped_none @ total) (t_ : bool) (n : t) : {u : unit | zipped_in t_ n [] === []} =
  let no : entry list list = [] in let l = no in zipped_in_def t_ n l; zipped_by_two_def t_ l; all_zipped_def t_ l; if 0Z < n then zipped_none t_ (n - 1Z) else ()
[@@decreases if 0Z < n then n else 0Z]
let rec (put_one @ total) (n : t) (k : marked list) : {u : unit | in_one_in n [ k ] === k} =
  let no : marked list list = [] in let none : marked list = [] in let l = k :: no in in_one_in_def n l; in_one_by_two_def l; all_in_one_def l; all_in_one_def no; in_one_def k none; if 0Z < n then put_one (n - 1Z) k else ()
[@@decreases if 0Z < n then n else 0Z]
let rec (put_none @ total) (n : t) : {u : unit | in_one_in n [] === []} =
  let no : marked list list = [] in let l = no in in_one_in_def n l; in_one_by_two_def l; all_in_one_def l; if 0Z < n then put_none (n - 1Z) else ()
[@@decreases if 0Z < n then n else 0Z]
let rec (merged_one @ total) (n : t) (k : item list) : {u : unit | merged_in n [ k ] === k} =
  let no : item list list = [] in let none : item list = [] in let l = k :: no in merged_in_def n l; merged_by_two_def l; all_merged_def l; all_merged_def no; merged_def k none; if 0Z < n then merged_one (n - 1Z) k else ()
[@@decreases if 0Z < n then n else 0Z]
let rec (merged_none @ total) (n : t) : {u : unit | merged_in n [] === []} =
  let no : item list list = [] in let l = no in merged_in_def n l; merged_by_two_def l; all_merged_def l; if 0Z < n then merged_none (n - 1Z) else ()
[@@decreases if 0Z < n then n else 0Z]

(* {1 The values and the steps} *)
let[@def transparent] v1 (u : unit) : Cell_spec.side = { low = 0Z; high = 0Z; cut = 0Z; lean = 0Z; rise = 1Z; of_part = 0Z; of_ring = 0Z; climbs = 0Z; weight = 0Z }
let[@def transparent] v2 (u : unit) : Cell_spec.item = { above = 0Z; below = 1Z; of_ = (v1 ()) }
let[@def transparent] v3 (u : unit) : Cell_spec.side = { low = 0Z; high = 2Z; cut = 0Z; lean = 0Z; rise = 2Z; of_part = 0Z; of_ring = 0Z; climbs = (-1Z); weight = 1Z }
let[@def transparent] v4 (u : unit) : Cell_spec.side = { low = 0Z; high = 2Z; cut = 4Z; lean = 0Z; rise = 2Z; of_part = 0Z; of_ring = 0Z; climbs = 1Z; weight = 1Z }
let[@def transparent] v5 (u : unit) : Border_spec.piece = Level ((v2 ()), (v3 ()), (v4 ()))
let[@def transparent] v6 (u : unit) : Border_spec.wall = { along = (v4 ()); north = true }
let[@def transparent] v7 (u : unit) : Border_spec.opened = { wall = (v6 ()); from = (v2 ()) }
let[@def transparent] v8 (u : unit) : Cell_spec.item = { above = 2Z; below = 1Z; of_ = (v1 ()) }
let[@def transparent] v9 (u : unit) : Border_spec.piece = Slanted ((v7 ()), (v8 ()))
let[@def transparent] v10 (u : unit) : Border_spec.piece = Level ((v8 ()), (v4 ()), (v3 ()))
let[@def transparent] v11 (u : unit) : Border_spec.wall = { along = (v3 ()); north = false }
let[@def transparent] v12 (u : unit) : Border_spec.opened = { wall = (v11 ()); from = (v2 ()) }
let[@def transparent] v13 (u : unit) : Border_spec.piece = Slanted ((v12 ()), (v8 ()))
let[@def transparent] v14 (u : unit) : Border_spec.piece list = (v13 ()) :: []
let[@def transparent] v15 (u : unit) : Border_spec.piece list = (v10 ()) :: (v14 ())
let[@def transparent] v16 (u : unit) : Border_spec.piece list = (v9 ()) :: (v15 ())
let[@def transparent] v17 (u : unit) : Border_spec.piece list = (v5 ()) :: (v16 ())
let[@def transparent] v18 (u : unit) : Area_spec.fraction = { Area_spec.n = 0Z; Area_spec.d = 1Z }
let[@def transparent] v19 (u : unit) : Area_spec.fraction = { Area_spec.n = 0Z; Area_spec.d = 2Z }
let[@def transparent] v20 (u : unit) : Area_spec.fraction = { Area_spec.n = 2Z; Area_spec.d = 1Z }
let[@def transparent] v21 (u : unit) : Area_spec.fraction = { Area_spec.n = 4Z; Area_spec.d = 2Z }
let[@def transparent] v22 (u : unit) : Edge_spec.point = { px = (v18 ()); py = (v18 ()) }
let[@def transparent] v23 (u : unit) : Edge_spec.point = { px = (v20 ()); py = (v18 ()) }
let[@def transparent] v24 (u : unit) : Edge_spec.arrow = { from_ = (v22 ()); to_ = (v23 ()) }
let[@def transparent] v25 (u : unit) : Part_spec.laid_piece = { piece = (v5 ()); arrow = (v24 ()) }
let[@def transparent] v26 (u : unit) : Part_spec.laid_piece list = (v25 ()) :: []
let[@def transparent] v27 (u : unit) : Edge_spec.point = { px = (v20 ()); py = (v20 ()) }
let[@def transparent] v28 (u : unit) : Edge_spec.arrow = { from_ = (v23 ()); to_ = (v27 ()) }
let[@def transparent] v29 (u : unit) : Part_spec.laid_piece = { piece = (v9 ()); arrow = (v28 ()) }
let[@def transparent] v30 (u : unit) : Part_spec.laid_piece list = (v29 ()) :: []
let[@def transparent] v31 (u : unit) : Edge_spec.point = { px = (v18 ()); py = (v20 ()) }
let[@def transparent] v32 (u : unit) : Edge_spec.arrow = { from_ = (v27 ()); to_ = (v31 ()) }
let[@def transparent] v33 (u : unit) : Part_spec.laid_piece = { piece = (v10 ()); arrow = (v32 ()) }
let[@def transparent] v34 (u : unit) : Part_spec.laid_piece list = (v33 ()) :: []
let[@def transparent] v35 (u : unit) : Edge_spec.arrow = { from_ = (v31 ()); to_ = (v22 ()) }
let[@def transparent] v36 (u : unit) : Part_spec.laid_piece = { piece = (v13 ()); arrow = (v35 ()) }
let[@def transparent] v37 (u : unit) : Part_spec.laid_piece list = (v36 ()) :: []
let[@def transparent] v38 (u : unit) : Part_spec.laid_piece list list = (v37 ()) :: []
let[@def transparent] v39 (u : unit) : Part_spec.laid_piece list list = (v34 ()) :: (v38 ())
let[@def transparent] v40 (u : unit) : Part_spec.laid_piece list list = (v30 ()) :: (v39 ())
let[@def transparent] v41 (u : unit) : Part_spec.laid_piece list list = (v26 ()) :: (v40 ())
let[@def transparent] v42 (u : unit) : Part_spec.laid_piece list = (v25 ()) :: (v30 ())
let[@def transparent] v43 (u : unit) : Part_spec.laid_piece list = (v36 ()) :: (v34 ())
let[@def transparent] v44 (u : unit) : Part_spec.laid_piece list list = (v43 ()) :: []
let[@def transparent] v45 (u : unit) : Part_spec.laid_piece list list = (v42 ()) :: (v44 ())
let[@def transparent] v46 (u : unit) : Part_spec.laid_piece list = (v29 ()) :: (v43 ())
let[@def transparent] v47 (u : unit) : Part_spec.laid_piece list = (v25 ()) :: (v46 ())
let[@def transparent] v48 (u : unit) : Border_spec.piece list = (v10 ()) :: []
let[@def transparent] v49 (u : unit) : Border_spec.piece list = (v13 ()) :: (v48 ())
let[@def transparent] v50 (u : unit) : Border_spec.piece list = (v9 ()) :: (v49 ())
let[@def transparent] v51 (u : unit) : Border_spec.piece list = (v5 ()) :: (v50 ())
let (step1 @ total) (u : unit) : {u : unit | pieces_in_order (v17 ()) === (v51 ())} =
  pieces_in_order_def (v17 ()); with_arrows_def (v17 ()); with_arrows_def (v16 ()); with_arrows_def (v15 ()); with_arrows_def (v14 ()); with_arrows_def []; arrow_of_def (v13 ()); point_of_def (v3 ()) (v2 ()); Area_spec.reduced_def (v18 ()); Area_spec.divisor_def 0Z 1Z; Area_spec.divisor_def 1Z 0Z; place_def (v3 ()) (v2 ()); Area_spec.reduced_def (v19 ()); Area_spec.divisor_def 0Z 2Z; Area_spec.divisor_def 2Z 0Z; point_of_def (v3 ()) (v8 ()); Area_spec.reduced_def (v20 ()); Area_spec.divisor_def 2Z 1Z; place_def (v3 ()) (v8 ()); arrow_of_def (v10 ()); point_of_def (v4 ()) (v8 ()); place_def (v4 ()) (v8 ()); Area_spec.reduced_def (v21 ()); Area_spec.divisor_def 4Z 2Z; arrow_of_def (v9 ()); point_of_def (v4 ()) (v2 ()); place_def (v4 ()) (v2 ()); arrow_of_def (v5 ()); lay_in_def 32Z (v41 ()); lay_two_def (v41 ()); lay_two_def (v39 ()); lay_two_def []; lay_def (v34 ()) (v37 ()); not_after_def (v32 ()) (v35 ()); is_less_def (v20 ()) (v20 ()); is_less_def (v20 ()) (v18 ()); is_less_def (v18 ()) (v20 ()); lay_def (v34 ()) []; lay_def (v26 ()) (v30 ()); not_after_def (v24 ()) (v28 ()); is_less_def (v18 ()) (v18 ()); lay_def [] (v30 ()); lay_in_def 31Z (v45 ()); lay_two_def (v45 ()); lay_def (v42 ()) (v43 ()); not_after_def (v24 ()) (v35 ()); lay_def (v30 ()) (v43 ()); not_after_def (v28 ()) (v35 ()); lay_def [] (v43 ()); laid_one 30Z (v47 ()); pieces_only_def (v47 ()); pieces_only_def (v46 ()); pieces_only_def (v43 ()); pieces_only_def (v34 ()); pieces_only_def []
let[@def transparent] v52 (u : unit) : Part_walk.bend = { spot = (v22 ()); dx = 1Z; dy = 0Z; out = true; edge = 1Z }
let[@def transparent] v53 (u : unit) : Part_walk.bend = { spot = (v23 ()); dx = (-1Z); dy = 0Z; out = false; edge = 1Z }
let[@def transparent] v54 (u : unit) : Part_walk.bend list = (v53 ()) :: []
let[@def transparent] v55 (u : unit) : Part_walk.bend list = (v52 ()) :: (v54 ())
let[@def transparent] v56 (u : unit) : Part_walk.bend = { spot = (v23 ()); dx = 0Z; dy = 2Z; out = true; edge = 2Z }
let[@def transparent] v57 (u : unit) : Part_walk.bend = { spot = (v27 ()); dx = 0Z; dy = (-2Z); out = false; edge = 2Z }
let[@def transparent] v58 (u : unit) : Part_walk.bend list = (v57 ()) :: []
let[@def transparent] v59 (u : unit) : Part_walk.bend list = (v56 ()) :: (v58 ())
let[@def transparent] v60 (u : unit) : Part_walk.bend = { spot = (v22 ()); dx = 0Z; dy = 2Z; out = false; edge = 3Z }
let[@def transparent] v61 (u : unit) : Part_walk.bend = { spot = (v31 ()); dx = 0Z; dy = (-2Z); out = true; edge = 3Z }
let[@def transparent] v62 (u : unit) : Part_walk.bend list = (v61 ()) :: []
let[@def transparent] v63 (u : unit) : Part_walk.bend list = (v60 ()) :: (v62 ())
let[@def transparent] v64 (u : unit) : Part_walk.bend = { spot = (v31 ()); dx = 1Z; dy = 0Z; out = false; edge = 4Z }
let[@def transparent] v65 (u : unit) : Part_walk.bend = { spot = (v27 ()); dx = (-1Z); dy = 0Z; out = true; edge = 4Z }
let[@def transparent] v66 (u : unit) : Part_walk.bend list = (v65 ()) :: []
let[@def transparent] v67 (u : unit) : Part_walk.bend list = (v64 ()) :: (v66 ())
let[@def transparent] v68 (u : unit) : Part_walk.bend list list = (v67 ()) :: []
let[@def transparent] v69 (u : unit) : Part_walk.bend list list = (v63 ()) :: (v68 ())
let[@def transparent] v70 (u : unit) : Part_walk.bend list list = (v59 ()) :: (v69 ())
let[@def transparent] v71 (u : unit) : Part_walk.bend list list = (v55 ()) :: (v70 ())
let[@def transparent] v72 (u : unit) : Part_walk.bend list = (v53 ()) :: (v58 ())
let[@def transparent] v73 (u : unit) : Part_walk.bend list = (v56 ()) :: (v72 ())
let[@def transparent] v74 (u : unit) : Part_walk.bend list = (v52 ()) :: (v73 ())
let[@def transparent] v75 (u : unit) : Part_walk.bend list = (v61 ()) :: (v66 ())
let[@def transparent] v76 (u : unit) : Part_walk.bend list = (v64 ()) :: (v75 ())
let[@def transparent] v77 (u : unit) : Part_walk.bend list = (v60 ()) :: (v76 ())
let[@def transparent] v78 (u : unit) : Part_walk.bend list list = (v77 ()) :: []
let[@def transparent] v79 (u : unit) : Part_walk.bend list list = (v74 ()) :: (v78 ())
let[@def transparent] v80 (u : unit) : Part_walk.bend list = (v65 ()) :: (v58 ())
let[@def transparent] v81 (u : unit) : Part_walk.bend list = (v61 ()) :: (v80 ())
let[@def transparent] v82 (u : unit) : Part_walk.bend list = (v64 ()) :: (v81 ())
let[@def transparent] v83 (u : unit) : Part_walk.bend list = (v53 ()) :: (v82 ())
let[@def transparent] v84 (u : unit) : Part_walk.bend list = (v56 ()) :: (v83 ())
let[@def transparent] v85 (u : unit) : Part_walk.bend list = (v60 ()) :: (v84 ())
let[@def transparent] v86 (u : unit) : Part_walk.bend list = (v52 ()) :: (v85 ())
let (step2 @ total) (u : unit) : {u : unit | weave_in 31Z (v71 ()) === (v86 ())} =
  weave_in_def 31Z (v71 ()); weave_two_def (v71 ()); weave_two_def (v69 ()); weave_two_def []; weave_def (v63 ()) (v67 ()); bend_first_def (v60 ()) (v64 ()); is_less_def (v18 ()) (v20 ()); weave_def (v62 ()) (v67 ()); bend_first_def (v61 ()) (v64 ()); is_less_def (v20 ()) (v20 ()); is_less_def (v18 ()) (v18 ()); upper_def (v61 ()); upper_def (v64 ()); weave_def (v62 ()) (v66 ()); bend_first_def (v61 ()) (v65 ()); weave_def [] (v66 ()); weave_def (v55 ()) (v59 ()); bend_first_def (v52 ()) (v56 ()); weave_def (v54 ()) (v59 ()); bend_first_def (v53 ()) (v56 ()); upper_def (v53 ()); upper_def (v56 ()); weave_def (v54 ()) (v58 ()); bend_first_def (v53 ()) (v57 ()); weave_def [] (v58 ()); weave_in_def 30Z (v79 ()); weave_two_def (v79 ()); weave_def (v74 ()) (v77 ()); bend_first_def (v52 ()) (v60 ()); upper_def (v52 ()); upper_def (v60 ()); weave_def (v73 ()) (v77 ()); bend_first_def (v56 ()) (v60 ()); is_less_def (v20 ()) (v18 ()); weave_def (v73 ()) (v76 ()); bend_first_def (v56 ()) (v64 ()); weave_def (v72 ()) (v76 ()); bend_first_def (v53 ()) (v64 ()); weave_def (v58 ()) (v76 ()); bend_first_def (v57 ()) (v64 ()); weave_def (v58 ()) (v75 ()); bend_first_def (v57 ()) (v61 ()); weave_def (v58 ()) (v66 ()); bend_first_def (v57 ()) (v65 ()); upper_def (v57 ()); upper_def (v65 ()); weave_def (v58 ()) []; woven_one 29Z (v86 ())
let[@def transparent] v87 (u : unit) : Part_walk.bend list = (v52 ()) :: []
let[@def transparent] v88 (u : unit) : Part_walk.bend list = (v56 ()) :: []
let[@def transparent] v89 (u : unit) : Part_walk.bend list = (v60 ()) :: []
let[@def transparent] v90 (u : unit) : Part_walk.bend list = (v64 ()) :: []
let[@def transparent] v91 (u : unit) : Part_walk.bend list list = (v90 ()) :: []
let[@def transparent] v92 (u : unit) : Part_walk.bend list list = (v66 ()) :: (v91 ())
let[@def transparent] v93 (u : unit) : Part_walk.bend list list = (v89 ()) :: (v92 ())
let[@def transparent] v94 (u : unit) : Part_walk.bend list list = (v62 ()) :: (v93 ())
let[@def transparent] v95 (u : unit) : Part_walk.bend list list = (v58 ()) :: (v94 ())
let[@def transparent] v96 (u : unit) : Part_walk.bend list list = (v88 ()) :: (v95 ())
let[@def transparent] v97 (u : unit) : Part_walk.bend list list = (v54 ()) :: (v96 ())
let[@def transparent] v98 (u : unit) : Part_walk.bend list list = (v87 ()) :: (v97 ())
let (step3 @ total) (u : unit) : {u : unit | weave_in 32Z (v98 ()) === (v86 ())} =
  step2 (); weave_in_def 32Z (v98 ()); weave_two_def (v98 ()); weave_two_def (v96 ()); weave_two_def (v94 ()); weave_two_def (v92 ()); weave_two_def []; weave_def (v66 ()) (v90 ()); bend_first_def (v65 ()) (v64 ()); is_less_def (v20 ()) (v20 ()); is_less_def (v20 ()) (v18 ()); is_less_def (v18 ()) (v20 ()); weave_def (v66 ()) []; weave_def (v62 ()) (v89 ()); bend_first_def (v61 ()) (v60 ()); weave_def (v62 ()) []; weave_def (v88 ()) (v58 ()); bend_first_def (v56 ()) (v57 ()); weave_def [] (v58 ()); weave_def (v87 ()) (v54 ()); bend_first_def (v52 ()) (v53 ()); is_less_def (v18 ()) (v18 ()); weave_def [] (v54 ())
let[@def transparent] v99 (u : unit) : Part_walk.loop_ = { edges_ = [1Z; 2Z; 4Z; 3Z]; deep_ = 0Z }
let[@def transparent] v100 (u : unit) : Part_walk.loop_ list = (v99 ()) :: []
let[@def transparent] v101 (u : unit) : t Part_walk.table = Fork ((Bare : t Part_walk.table), (Some 4Z), (Bare : t Part_walk.table))
let[@def transparent] v102 (u : unit) : t Part_walk.table = Fork ((v101 ()), (Some 2Z), (Bare : t Part_walk.table))
let[@def transparent] v103 (u : unit) : t Part_walk.table = Fork ((Bare : t Part_walk.table), (Some 3Z), (Bare : t Part_walk.table))
let[@def transparent] v104 (u : unit) : t Part_walk.table = Fork ((v102 ()), (Some 1Z), (v103 ()))
let[@def transparent] v105 (u : unit) : t list option = Some [1Z]
let[@def transparent] v106 (u : unit) : t list Part_walk.table = Fork ((Bare : t list Part_walk.table), (v105 ()), (Bare : t list Part_walk.table))
let[@def transparent] v107 (u : unit) : t list Part_walk.table = Fork ((v106 ()), (v105 ()), (Bare : t list Part_walk.table))
let[@def transparent] v108 (u : unit) : t list Part_walk.table = Fork ((v107 ()), (v105 ()), (Bare : t list Part_walk.table))
let[@def transparent] v109 (u : unit) : t list Part_walk.table = Fork ((v107 ()), (v105 ()), (v106 ()))
let[@def transparent] v110 (u : unit) : Part_walk.loop_ option = Some (v99 ())
let[@def transparent] v111 (u : unit) : Part_walk.loop_ Part_walk.table = Fork ((Bare : Part_walk.loop_ Part_walk.table), (v110 ()), (Bare : Part_walk.loop_ Part_walk.table))
let[@def transparent] v112 (u : unit) : Part_walk.visit = { work = [1Z]; met = (v109 ()) }
let[@def transparent] v113 (u : unit) : Part_walk.visit = { work = []; met = (v109 ()) }
let[@def transparent] v114 (u : unit) : t list Part_walk.table = Fork ((v107 ()), None, (v106 ()))
let[@def transparent] v115 (u : unit) : Part_walk.visit = { work = [1Z]; met = (v114 ()) }
let[@def transparent] v116 (u : unit) : t list Part_walk.table = Fork ((v106 ()), None, (Bare : t list Part_walk.table))
let[@def transparent] v117 (u : unit) : t list Part_walk.table = Fork ((v116 ()), None, (v106 ()))
let[@def transparent] v118 (u : unit) : Part_walk.visit = { work = [1Z; 1Z]; met = (v117 ()) }
let[@def transparent] v119 (u : unit) : t list Part_walk.table = Fork ((Bare : t list Part_walk.table), None, (Bare : t list Part_walk.table))
let[@def transparent] v120 (u : unit) : t list Part_walk.table = Fork ((v119 ()), None, (Bare : t list Part_walk.table))
let[@def transparent] v121 (u : unit) : t list Part_walk.table = Fork ((v120 ()), None, (v106 ()))
let[@def transparent] v122 (u : unit) : Part_walk.visit = { work = [1Z; 1Z; 1Z]; met = (v121 ()) }
let[@def transparent] v123 (u : unit) : t list Part_walk.table = Fork ((v120 ()), None, (v119 ()))
let[@def transparent] v124 (u : unit) : Part_walk.visit = { work = [1Z; 1Z; 1Z; 1Z]; met = (v123 ()) }
let[@def transparent] v125 (u : unit) : t Part_walk.table = Fork ((Bare : t Part_walk.table), (Some 0Z), (Bare : t Part_walk.table))
let[@def transparent] v126 (u : unit) : Part_walk.visit = { work = [1Z; 1Z; 1Z]; met = (v123 ()) }
let[@def transparent] v127 (u : unit) : Part_walk.visit = { work = [1Z; 1Z]; met = (v123 ()) }
let[@def transparent] v128 (u : unit) : Part_walk.visit = { work = [1Z]; met = (v123 ()) }
let[@def transparent] v129 (u : unit) : Part_walk.visit = { work = []; met = (v123 ()) }
let (step4 @ total) (u : unit) : {u : unit | places_for (v100 ()) (v104 ()) === [0Z]} =
  places_for_def (v100 ()) (v104 ()); many_loops_def (v100 ()); many_loops_def []; meet_all_def 1Z (v100 ()) (v104 ()) (Bare : t list Part_walk.table); meet_here_def 1Z [1Z; 2Z; 4Z; 3Z] (v104 ()) (Bare : t list Part_walk.table); look_def 1Z (v104 ()); look_def 1Z (Bare : t list Part_walk.table); store_def 1Z (v105 ()) (Bare : t list Part_walk.table); meet_here_def 1Z [2Z; 4Z; 3Z] (v104 ()) (v106 ()); look_def 2Z (v104 ()); look_def 1Z (v102 ()); look_def 2Z (v106 ()); store_def 2Z (v105 ()) (v106 ()); meet_here_def 1Z [4Z; 3Z] (v104 ()) (v107 ()); look_def 4Z (v104 ()); look_def 2Z (v102 ()); look_def 1Z (v101 ()); look_def 4Z (v107 ()); store_def 4Z (v105 ()) (v107 ()); meet_here_def 1Z [3Z] (v104 ()) (v108 ()); look_def 3Z (v104 ()); look_def 1Z (v103 ()); look_def 3Z (v108 ()); store_def 3Z (v105 ()) (v108 ()); meet_here_def 1Z [] (v104 ()) (v109 ()); meet_all_def 2Z [] (v104 ()) (v109 ()); from_to_def 1Z 1Z; from_to_def 2Z 1Z; by_place_def (v100 ()) 1Z (Bare : Part_walk.loop_ Part_walk.table); store_def 1Z (v110 ()) (Bare : Part_walk.loop_ Part_walk.table); by_place_def [] 2Z (v111 ()); size_of_def (v100 ()); size_of_def []; long_def [1Z; 2Z; 4Z; 3Z]; long_def [2Z; 4Z; 3Z]; long_def [4Z; 3Z]; long_def [3Z]; long_def []; put_places_def 7Z (v111 ()) (v104 ()) (v112 ()) 0Z (Bare : t Part_walk.table); look_def 1Z (Bare : t Part_walk.table); look_def 1Z (v111 ()); store_def 1Z (Some 0Z) (Bare : t Part_walk.table); neighbours_def [1Z; 2Z; 4Z; 3Z] (v104 ()) (v113 ()); look_def 1Z (v109 ()); store_def 1Z None (v109 ()); append_def [1Z] []; append_def [] []; neighbours_def [2Z; 4Z; 3Z] (v104 ()) (v115 ()); look_def 2Z (v114 ()); look_def 1Z (v107 ()); store_def 2Z None (v114 ()); store_def 1Z None (v107 ()); append_def [1Z] [1Z]; append_def [] [1Z]; neighbours_def [4Z; 3Z] (v104 ()) (v118 ()); look_def 4Z (v117 ()); look_def 2Z (v116 ()); look_def 1Z (v106 ()); store_def 4Z None (v117 ()); store_def 2Z None (v116 ()); store_def 1Z None (v106 ()); append_def [1Z] [1Z; 1Z]; append_def [] [1Z; 1Z]; neighbours_def [3Z] (v104 ()) (v122 ()); look_def 3Z (v121 ()); store_def 3Z None (v121 ()); append_def [1Z] [1Z; 1Z; 1Z]; append_def [] [1Z; 1Z; 1Z]; neighbours_def [] (v104 ()) (v124 ()); put_places_def 6Z (v111 ()) (v104 ()) (v124 ()) 1Z (v125 ()); look_def 1Z (v125 ()); put_places_def 5Z (v111 ()) (v104 ()) (v126 ()) 1Z (v125 ()); put_places_def 4Z (v111 ()) (v104 ()) (v127 ()) 1Z (v125 ()); put_places_def 3Z (v111 ()) (v104 ()) (v128 ()) 1Z (v125 ()); put_places_def 2Z (v111 ()) (v104 ()) (v129 ()) 1Z (v125 ()); list_places_def 1Z 1Z (v125 ()); list_places_def 2Z 1Z (v125 ())
let[@def transparent] v130 (u : unit) : t list option = Some [1Z; 2Z; 4Z; 3Z]
let[@def transparent] v131 (u : unit) : t list Part_walk.table = Fork ((Bare : t list Part_walk.table), (v130 ()), (Bare : t list Part_walk.table))
let[@def transparent] v132 (u : unit) : Part_walk.nest = { inside_of = 0Z; depth = 0Z }
let[@def transparent] v133 (u : unit) : Part_walk.nest option = Some (v132 ())
let[@def transparent] v134 (u : unit) : Part_walk.nest Part_walk.table = Fork ((Bare : Part_walk.nest Part_walk.table), (v133 ()), (Bare : Part_walk.nest Part_walk.table))
let[@def transparent] v135 (u : unit) : Part_walk.sorted_out = { holes_in = (Bare : t list Part_walk.table); outers = [1Z] }
let[@def transparent] v136 (u : unit) : Border_spec.piece option = Some (v10 ())
let[@def transparent] v137 (u : unit) : Border_spec.piece Part_walk.table = Fork ((Bare : Border_spec.piece Part_walk.table), (v136 ()), (Bare : Border_spec.piece Part_walk.table))
let[@def transparent] v138 (u : unit) : Border_spec.piece option = Some (v9 ())
let[@def transparent] v139 (u : unit) : Border_spec.piece Part_walk.table = Fork ((v137 ()), (v138 ()), (Bare : Border_spec.piece Part_walk.table))
let[@def transparent] v140 (u : unit) : Border_spec.piece option = Some (v5 ())
let[@def transparent] v141 (u : unit) : Border_spec.piece option = Some (v13 ())
let[@def transparent] v142 (u : unit) : Border_spec.piece Part_walk.table = Fork ((Bare : Border_spec.piece Part_walk.table), (v141 ()), (Bare : Border_spec.piece Part_walk.table))
let[@def transparent] v143 (u : unit) : Border_spec.piece Part_walk.table = Fork ((v139 ()), (v140 ()), (v142 ()))
let[@def transparent] v144 (u : unit) : Part_check.loop = { pieces = (v17 ()); deep = 0Z }
let[@def transparent] v145 (u : unit) : Part_check.loops = { outer = (v144 ()); holes = [] }
let[@def transparent] v146 (u : unit) : Part_walk.found = { part = (v145 ()); places = [0Z] }
let[@def transparent] v147 (u : unit) : Part_walk.found list = (v146 ()) :: []
let (step5 @ total) (u : unit) : {u : unit | parts_with [1Z] (v131 ()) (v134 ()) (v135 ()) (v104 ()) (v143 ()) === (v147 ())} =
  step4 (); parts_with_def [1Z] (v131 ()) (v134 ()) (v135 ()) (v104 ()) (v143 ()); loop_no_def 1Z (v131 ()) (v134 ()); look_def 1Z (v134 ()); look_def 1Z (v131 ()); look_def 1Z (Bare : t list Part_walk.table); loops_no_def [] (v131 ()) (v134 ()); parts_with_def [] (v131 ()) (v134 ()) (v135 ()) (v104 ()) (v143 ()); rings_with_def [] (v143 ()); pieces_at_def [1Z; 2Z; 4Z; 3Z] (v143 ()); pieces_at_def [2Z; 4Z; 3Z] (v143 ()); pieces_at_def [4Z; 3Z] (v143 ()); pieces_at_def [3Z] (v143 ()); pieces_at_def [] (v143 ()); look_def 3Z (v143 ()); look_def 1Z (v142 ()); look_def 4Z (v143 ()); look_def 2Z (v139 ()); look_def 1Z (v137 ()); look_def 2Z (v143 ()); look_def 1Z (v139 ()); look_def 1Z (v143 ())
let[@def transparent] v148 (u : unit) : Part_walk.joints = { next = (Bare : t Part_walk.table); corner = (Bare : t Part_walk.table); number = 1Z; last_out = None; waiting = None }
let[@def transparent] v149 (u : unit) : t Part_walk.table = Fork ((Bare : t Part_walk.table), (Some 1Z), (Bare : t Part_walk.table))
let[@def transparent] v150 (u : unit) : Part_walk.joints = { next = (Bare : t Part_walk.table); corner = (v149 ()); number = 1Z; last_out = (Some 1Z); waiting = None }
let[@def transparent] v151 (u : unit) : t Part_walk.table = Fork ((Bare : t Part_walk.table), None, (v149 ()))
let[@def transparent] v152 (u : unit) : Part_walk.joints = { next = (v151 ()); corner = (v149 ()); number = 1Z; last_out = (Some 1Z); waiting = None }
let[@def transparent] v153 (u : unit) : Part_walk.joints = { next = (v151 ()); corner = (v149 ()); number = 2Z; last_out = None; waiting = None }
let[@def transparent] v154 (u : unit) : t Part_walk.table = Fork ((Bare : t Part_walk.table), (Some 2Z), (Bare : t Part_walk.table))
let[@def transparent] v155 (u : unit) : t Part_walk.table = Fork ((v154 ()), (Some 1Z), (Bare : t Part_walk.table))
let[@def transparent] v156 (u : unit) : Part_walk.joints = { next = (v151 ()); corner = (v155 ()); number = 2Z; last_out = (Some 2Z); waiting = None }
let[@def transparent] v157 (u : unit) : t Part_walk.table = Fork ((Bare : t Part_walk.table), (Some 2Z), (v149 ()))
let[@def transparent] v158 (u : unit) : Part_walk.joints = { next = (v157 ()); corner = (v155 ()); number = 2Z; last_out = (Some 2Z); waiting = None }
let[@def transparent] v159 (u : unit) : Part_walk.joints = { next = (v157 ()); corner = (v155 ()); number = 3Z; last_out = None; waiting = None }
let[@def transparent] v160 (u : unit) : Part_walk.joints = { next = (v157 ()); corner = (v155 ()); number = 3Z; last_out = None; waiting = (Some 4Z) }
let[@def transparent] v161 (u : unit) : t Part_walk.table = Fork ((v154 ()), (Some 1Z), (v103 ()))
let[@def transparent] v162 (u : unit) : Part_walk.joints = { next = (v157 ()); corner = (v161 ()); number = 3Z; last_out = (Some 3Z); waiting = (Some 4Z) }
let[@def transparent] v163 (u : unit) : t Part_walk.table = Fork ((v103 ()), None, (Bare : t Part_walk.table))
let[@def transparent] v164 (u : unit) : t Part_walk.table = Fork ((v163 ()), (Some 2Z), (v149 ()))
let[@def transparent] v165 (u : unit) : Part_walk.joints = { next = (v164 ()); corner = (v161 ()); number = 4Z; last_out = None; waiting = None }
let[@def transparent] v166 (u : unit) : Part_walk.joints = { next = (v164 ()); corner = (v104 ()); number = 4Z; last_out = (Some 4Z); waiting = None }
let[@def transparent] v167 (u : unit) : t Part_walk.table = Fork ((v103 ()), (Some 4Z), (Bare : t Part_walk.table))
let[@def transparent] v168 (u : unit) : t Part_walk.table = Fork ((v167 ()), (Some 2Z), (v149 ()))
let[@def transparent] v169 (u : unit) : Part_walk.joints = { next = (v168 ()); corner = (v104 ()); number = 4Z; last_out = (Some 4Z); waiting = None }
let[@def transparent] v170 (u : unit) : Part_walk.joints = { next = (v168 ()); corner = (v104 ()); number = 5Z; last_out = None; waiting = None }
let[@def transparent] v171 (u : unit) : Part_walk.trail = { path = []; there = (Bare : bool Part_walk.table); used = (Bare : bool Part_walk.table); loops = [] }
let[@def transparent] v172 (u : unit) : Part_walk.step = { at = 1Z; by = 1Z }
let[@def transparent] v173 (u : unit) : Part_walk.step list = (v172 ()) :: []
let[@def transparent] v174 (u : unit) : bool Part_walk.table = Fork ((Bare : bool Part_walk.table), (Some true), (Bare : bool Part_walk.table))
let[@def transparent] v175 (u : unit) : Part_walk.trail = { path = (v173 ()); there = (v174 ()); used = (v174 ()); loops = [] }
let[@def transparent] v176 (u : unit) : Part_walk.step = { at = 2Z; by = 2Z }
let[@def transparent] v177 (u : unit) : Part_walk.step list = (v176 ()) :: (v173 ())
let[@def transparent] v178 (u : unit) : bool Part_walk.table = Fork ((v174 ()), (Some true), (Bare : bool Part_walk.table))
let[@def transparent] v179 (u : unit) : Part_walk.trail = { path = (v177 ()); there = (v178 ()); used = (v178 ()); loops = [] }
let[@def transparent] v180 (u : unit) : Part_walk.step = { at = 4Z; by = 4Z }
let[@def transparent] v181 (u : unit) : Part_walk.step list = (v180 ()) :: (v177 ())
let[@def transparent] v182 (u : unit) : bool Part_walk.table = Fork ((v178 ()), (Some true), (Bare : bool Part_walk.table))
let[@def transparent] v183 (u : unit) : Part_walk.trail = { path = (v181 ()); there = (v182 ()); used = (v182 ()); loops = [] }
let[@def transparent] v184 (u : unit) : Part_walk.step = { at = 3Z; by = 3Z }
let[@def transparent] v185 (u : unit) : Part_walk.step list = (v184 ()) :: (v181 ())
let[@def transparent] v186 (u : unit) : bool Part_walk.table = Fork ((v178 ()), (Some true), (v174 ()))
let[@def transparent] v187 (u : unit) : Part_walk.trail = { path = (v185 ()); there = (v186 ()); used = (v186 ()); loops = [] }
let[@def transparent] v188 (u : unit) : bool Part_walk.table = Fork ((Bare : bool Part_walk.table), None, (Bare : bool Part_walk.table))
let[@def transparent] v189 (u : unit) : bool Part_walk.table = Fork ((v178 ()), (Some true), (v188 ()))
let[@def transparent] v190 (u : unit) : bool Part_walk.table = Fork ((v188 ()), (Some true), (Bare : bool Part_walk.table))
let[@def transparent] v191 (u : unit) : bool Part_walk.table = Fork ((v190 ()), (Some true), (v188 ()))
let[@def transparent] v192 (u : unit) : bool Part_walk.table = Fork ((v188 ()), None, (Bare : bool Part_walk.table))
let[@def transparent] v193 (u : unit) : bool Part_walk.table = Fork ((v192 ()), (Some true), (v188 ()))
let[@def transparent] v194 (u : unit) : t list list = [1Z; 2Z; 4Z; 3Z] :: []
let[@def transparent] v195 (u : unit) : Part_walk.trail = { path = []; there = (Bare : bool Part_walk.table); used = (v186 ()); loops = (v194 ()) }
let[@def transparent] v196 (u : unit) : Border_spec.piece Part_walk.table = Fork ((Bare : Border_spec.piece Part_walk.table), (v140 ()), (Bare : Border_spec.piece Part_walk.table))
let[@def transparent] v197 (u : unit) : Border_spec.piece Part_walk.table = Fork ((Bare : Border_spec.piece Part_walk.table), (v138 ()), (Bare : Border_spec.piece Part_walk.table))
let[@def transparent] v198 (u : unit) : Border_spec.piece Part_walk.table = Fork ((v197 ()), (v140 ()), (Bare : Border_spec.piece Part_walk.table))
let[@def transparent] v199 (u : unit) : Border_spec.piece Part_walk.table = Fork ((v197 ()), (v140 ()), (v142 ()))
let[@def transparent] v200 (u : unit) : Row_check.tag = { number = 1Z; part = 0Z; rank = 0Z; hole = false }
let[@def transparent] v201 (u : unit) : Row_check.marked = { line = (v7 ()); upto = (v8 ()); tag = (v200 ()) }
let[@def transparent] v202 (u : unit) : Row_check.marked = { line = (v12 ()); upto = (v8 ()); tag = (v200 ()) }
let[@def transparent] v203 (u : unit) : Row_check.marked list = (v202 ()) :: []
let[@def transparent] v204 (u : unit) : Row_check.marked list = (v201 ()) :: (v203 ())
let[@def transparent] v205 (u : unit) : Row_check.marked list = (v201 ()) :: []
let[@def transparent] v206 (u : unit) : Row_check.marked list list = (v203 ()) :: []
let[@def transparent] v207 (u : unit) : Row_check.marked list list = (v205 ()) :: (v206 ())
let[@def transparent] v208 (u : unit) : Row_check.marked list = (v202 ()) :: (v205 ())
let[@def transparent] v209 (u : unit) : Cell_spec.item list = (v8 ()) :: []
let[@def transparent] v210 (u : unit) : Part_walk.sorted_out = { holes_in = (Bare : t list Part_walk.table); outers = [] }
let[@def transparent] v211 (u : unit) : Cell_spec.item list = (v2 ()) :: (v209 ())
let[@def transparent] v212 (u : unit) : Part_walk.answer = { found = (v147 ()); heights = (v211 ()) }
let (step6 @ total) (u : unit) : {u : unit | find_parts (v51 ()) === (v212 ())} =
  step3 (); step5 (); find_parts_def (v51 ()); many_pieces_def (v51 ()); many_pieces_def (v50 ()); many_pieces_def (v49 ()); many_pieces_def (v48 ()); many_pieces_def []; all_ends_def (v51 ()) 1Z; all_ends_def (v50 ()) 2Z; all_ends_def (v49 ()) 3Z; all_ends_def (v48 ()) 4Z; all_ends_def [] 5Z; ends_of_def (v10 ()) 4Z []; arrow_of_def (v10 ()); point_of_def (v3 ()) (v8 ()); Area_spec.reduced_def (v20 ()); Area_spec.divisor_def 2Z 1Z; Area_spec.divisor_def 1Z 0Z; place_def (v3 ()) (v8 ()); Area_spec.reduced_def (v19 ()); Area_spec.divisor_def 0Z 2Z; Area_spec.divisor_def 2Z 0Z; point_of_def (v4 ()) (v8 ()); place_def (v4 ()) (v8 ()); Area_spec.reduced_def (v21 ()); Area_spec.divisor_def 4Z 2Z; is_west_def (v4 ()) (v3 ()) (v8 ()); ends_of_def (v13 ()) 3Z (v92 ()); arrow_of_def (v13 ()); point_of_def (v3 ()) (v2 ()); Area_spec.reduced_def (v18 ()); Area_spec.divisor_def 0Z 1Z; place_def (v3 ()) (v2 ()); ends_of_def (v9 ()) 2Z (v94 ()); arrow_of_def (v9 ()); point_of_def (v4 ()) (v2 ()); place_def (v4 ()) (v2 ()); ends_of_def (v5 ()) 1Z (v96 ()); arrow_of_def (v5 ()); is_west_def (v3 ()) (v4 ()) (v2 ()); join_all_def (v86 ()) (v148 ()); join_end_def (v52 ()) (v148 ()); store_def 1Z (Some 1Z) (Bare : t Part_walk.table); same_spot_def (v22 ()) (v22 ()); same_frac_def (v18 ()) (v18 ()); join_all_def (v85 ()) (v150 ()); join_end_def (v60 ()) (v150 ()); store_def 3Z (Some 1Z) (Bare : t Part_walk.table); same_spot_def (v22 ()) (v23 ()); same_frac_def (v18 ()) (v20 ()); close_corner_def (v152 ()); join_all_def (v84 ()) (v153 ()); join_end_def (v56 ()) (v153 ()); store_def 2Z (Some 2Z) (v149 ()); store_def 1Z (Some 2Z) (Bare : t Part_walk.table); same_spot_def (v23 ()) (v23 ()); same_frac_def (v20 ()) (v20 ()); join_all_def (v83 ()) (v156 ()); join_end_def (v53 ()) (v156 ()); store_def 1Z (Some 2Z) (v151 ()); same_spot_def (v23 ()) (v31 ()); same_frac_def (v20 ()) (v18 ()); close_corner_def (v158 ()); join_all_def (v82 ()) (v159 ()); join_end_def (v64 ()) (v159 ()); same_spot_def (v31 ()) (v31 ()); join_all_def (v81 ()) (v160 ()); join_end_def (v61 ()) (v160 ()); store_def 3Z (Some 3Z) (v155 ()); store_def 1Z (Some 3Z) (Bare : t Part_walk.table); same_spot_def (v31 ()) (v27 ()); close_corner_def (v162 ()); store_def 4Z (Some 3Z) (v157 ()); store_def 2Z (Some 3Z) (Bare : t Part_walk.table); join_all_def (v80 ()) (v165 ()); join_end_def (v65 ()) (v165 ()); store_def 4Z (Some 4Z) (v161 ()); store_def 2Z (Some 4Z) (v154 ()); store_def 1Z (Some 4Z) (Bare : t Part_walk.table); same_spot_def (v27 ()) (v27 ()); join_all_def (v58 ()) (v166 ()); join_end_def (v57 ()) (v166 ()); store_def 2Z (Some 4Z) (v164 ()); store_def 1Z (Some 4Z) (v163 ()); close_corner_def (v169 ()); all_loops_def 4Z (v170 ()) (v51 ()) 1Z (v171 ()); look_def 1Z (Bare : bool Part_walk.table); go_on_def 5Z (v170 ()) 1Z (v171 ()); look_def 1Z (v104 ()); arrive_def 1Z (v171 ()); store_def 1Z (Some true) (Bare : bool Part_walk.table); look_def 1Z (v168 ()); go_on_def 4Z (v170 ()) 2Z (v175 ()); look_def 2Z (v104 ()); look_def 1Z (v102 ()); arrive_def 2Z (v175 ()); look_def 2Z (v174 ()); store_def 2Z (Some true) (v174 ()); look_def 2Z (v168 ()); look_def 1Z (v167 ()); go_on_def 3Z (v170 ()) 4Z (v179 ()); look_def 4Z (v104 ()); look_def 2Z (v102 ()); look_def 1Z (v101 ()); arrive_def 4Z (v179 ()); look_def 4Z (v178 ()); store_def 4Z (Some true) (v178 ()); look_def 4Z (v168 ()); look_def 2Z (v167 ()); look_def 1Z (v103 ()); go_on_def 2Z (v170 ()) 3Z (v183 ()); look_def 3Z (v104 ()); arrive_def 3Z (v183 ()); look_def 3Z (v182 ()); store_def 3Z (Some true) (v182 ()); look_def 3Z (v168 ()); look_def 1Z (v149 ()); go_on_def 1Z (v170 ()) 1Z (v187 ()); arrive_def 1Z (v187 ()); look_def 1Z (v186 ()); cut_off_def 1Z (v185 ()) [] (v186 ()); store_def 3Z None (v186 ()); store_def 1Z None (v174 ()); cut_off_def 1Z (v181 ()) [3Z] (v189 ()); store_def 4Z None (v189 ()); store_def 2Z None (v178 ()); cut_off_def 1Z (v177 ()) [4Z; 3Z] (v191 ()); store_def 2Z None (v191 ()); store_def 1Z None (v190 ()); cut_off_def 1Z (v173 ()) [2Z; 4Z; 3Z] (v193 ()); store_def 1Z None (v193 ()); all_loops_def 4Z (v170 ()) (v50 ()) 2Z (v195 ()); look_def 2Z (v186 ()); look_def 1Z (v178 ()); all_loops_def 4Z (v170 ()) (v49 ()) 3Z (v195 ()); look_def 3Z (v186 ()); look_def 1Z (v174 ()); all_loops_def 4Z (v170 ()) (v48 ()) 4Z (v195 ()); look_def 4Z (v186 ()); look_def 2Z (v178 ()); all_loops_def 4Z (v170 ()) [] 5Z (v195 ()); by_number_def (v51 ()) 1Z (Bare : Border_spec.piece Part_walk.table); store_def 1Z (v140 ()) (Bare : Border_spec.piece Part_walk.table); by_number_def (v50 ()) 2Z (v196 ()); store_def 2Z (v138 ()) (v196 ()); store_def 1Z (v138 ()) (Bare : Border_spec.piece Part_walk.table); by_number_def (v49 ()) 3Z (v198 ()); store_def 3Z (v141 ()) (v198 ()); store_def 1Z (v141 ()) (Bare : Border_spec.piece Part_walk.table); by_number_def (v48 ()) 4Z (v199 ()); store_def 4Z (v136 ()) (v199 ()); store_def 2Z (v136 ()) (v197 ()); store_def 1Z (v136 ()) (Bare : Border_spec.piece Part_walk.table); by_number_def [] 5Z (v143 ()); heights_of_def (v86 ()); heights_of_def (v85 ()); heights_of_def (v84 ()); heights_of_def (v83 ()); heights_of_def (v82 ()); heights_of_def (v81 ()); heights_of_def (v80 ()); heights_of_def (v58 ()); heights_of_def []; height_def 2Z 1Z; nowhere_def (); height_def 0Z 1Z; loops_by_first_def (v194 ()) (Bare : t list Part_walk.table); from_lowest_def [1Z; 2Z; 4Z; 3Z]; least_of_def 1Z [2Z; 4Z; 3Z]; least_of_def 1Z [4Z; 3Z]; least_of_def 1Z [3Z]; least_of_def 1Z []; turned_def 1Z [1Z; 2Z; 4Z; 3Z] []; reversed_def [] []; append_def [1Z; 2Z; 4Z; 3Z] []; append_def [2Z; 4Z; 3Z] []; append_def [4Z; 3Z] []; append_def [3Z] []; append_def [] []; store_def 1Z (v130 ()) (Bare : t list Part_walk.table); loops_by_first_def [] (v131 ()); walls_of_loops_def (v194 ()) (v143 ()) []; walls_of_loops_def [] (v143 ()) []; pieces_at_def [1Z; 2Z; 4Z; 3Z] (v143 ()); pieces_at_def [2Z; 4Z; 3Z] (v143 ()); pieces_at_def [4Z; 3Z] (v143 ()); pieces_at_def [3Z] (v143 ()); pieces_at_def [] (v143 ()); look_def 3Z (v143 ()); look_def 1Z (v142 ()); look_def 4Z (v143 ()); look_def 2Z (v139 ()); look_def 1Z (v137 ()); look_def 2Z (v143 ()); look_def 1Z (v139 ()); look_def 1Z (v143 ()); walls_and_def (v200 ()) (v17 ()) []; walls_and_def (v200 ()) (v16 ()) []; walls_and_def (v200 ()) (v15 ()) []; walls_and_def (v200 ()) (v14 ()) []; walls_and_def (v200 ()) [] []; by_height_def (v204 ()); Part_check.one_by_one_def (v204 ()); Part_check.one_by_one_def (v203 ()); Part_check.one_by_one_def []; in_one_in_def 32Z (v207 ()); in_one_by_two_def (v207 ()); in_one_by_two_def []; in_one_def (v205 ()) (v203 ()); starts_first_def (v201 ()) (v202 ()); Cell_spec.before_def (v2 ()) (v2 ()); is_west_def (v4 ()) (v3 ()) (v2 ()); in_one_def (v205 ()) []; put_one 31Z (v208 ()); nest_all_def (v2 ()) (v209 ()) [] (v208 ()) (Bare : Part_walk.nest Part_walk.table); not_ended_def (v2 ()) []; begun_def (v2 ()) (v8 ()) [] (v208 ()); put_in_def (v2 ()) (v8 ()) (v202 ()) []; begun_def (v2 ()) (v8 ()) (v203 ()) (v205 ()); put_in_def (v2 ()) (v8 ()) (v201 ()) (v203 ()); goes_first_def (v2 ()) (v8 ()) (v201 ()) (v202 ()); begun_def (v2 ()) (v8 ()) (v204 ()) []; nest_row_def [] (v204 ()) (Bare : Part_walk.nest Part_walk.table); look_def 1Z (Bare : Part_walk.nest Part_walk.table); store_def 1Z (v133 ()) (Bare : Part_walk.nest Part_walk.table); nest_row_def [1Z] (v203 ()) (v134 ()); nest_row_def [] [] (v134 ()); nest_all_def (v8 ()) [] (v204 ()) [] (v134 ()); sort_out_def 4Z (v131 ()) (v134 ()) (v210 ()); look_def 4Z (v131 ()); look_def 2Z (Bare : t list Part_walk.table); sort_out_def 3Z (v131 ()) (v134 ()) (v210 ()); look_def 3Z (v131 ()); look_def 1Z (Bare : t list Part_walk.table); sort_out_def 2Z (v131 ()) (v134 ()) (v210 ()); look_def 2Z (v131 ()); sort_out_def 1Z (v131 ()) (v134 ()) (v210 ()); look_def 1Z (v131 ()); look_def 1Z (v134 ()); sort_out_def 0Z (v131 ()) (v134 ()) (v135 ())
let[@def transparent] v213 (u : unit) : Edge_spec.arrow list = (v35 ()) :: []
let[@def transparent] v214 (u : unit) : Edge_spec.arrow list = (v32 ()) :: (v213 ())
let[@def transparent] v215 (u : unit) : Edge_spec.arrow list = (v28 ()) :: (v214 ())
let[@def transparent] v216 (u : unit) : Edge_spec.arrow list = (v24 ()) :: (v215 ())
let[@def transparent] v217 (u : unit) : Edge_spec.arrow list = (v24 ()) :: []
let[@def transparent] v218 (u : unit) : Edge_spec.arrow list = (v28 ()) :: []
let[@def transparent] v219 (u : unit) : Edge_spec.arrow list = (v32 ()) :: []
let[@def transparent] v220 (u : unit) : Edge_spec.arrow list list = (v213 ()) :: []
let[@def transparent] v221 (u : unit) : Edge_spec.arrow list list = (v219 ()) :: (v220 ())
let[@def transparent] v222 (u : unit) : Edge_spec.arrow list list = (v218 ()) :: (v221 ())
let[@def transparent] v223 (u : unit) : Edge_spec.arrow list list = (v217 ()) :: (v222 ())
let[@def transparent] v224 (u : unit) : Edge_spec.arrow list = (v24 ()) :: (v218 ())
let[@def transparent] v225 (u : unit) : Edge_spec.arrow list = (v35 ()) :: (v219 ())
let[@def transparent] v226 (u : unit) : Edge_spec.arrow list list = (v225 ()) :: []
let[@def transparent] v227 (u : unit) : Edge_spec.arrow list list = (v224 ()) :: (v226 ())
let[@def transparent] v228 (u : unit) : Edge_spec.arrow list = (v28 ()) :: (v225 ())
let[@def transparent] v229 (u : unit) : Edge_spec.arrow list = (v24 ()) :: (v228 ())
let (step7 @ total) (u : unit) : {u : unit | in_order (v216 ()) === (v229 ())} =
  in_order_def (v216 ()); each_alone_def (v216 ()); each_alone_def (v215 ()); each_alone_def (v214 ()); each_alone_def (v213 ()); each_alone_def []; joined_in_def 32Z (v223 ()); joined_by_two_def (v223 ()); joined_by_two_def (v221 ()); joined_by_two_def []; Edge_spec.joined_def (v219 ()) (v213 ()); not_after_def (v32 ()) (v35 ()); is_less_def (v20 ()) (v20 ()); is_less_def (v20 ()) (v18 ()); is_less_def (v18 ()) (v20 ()); Edge_spec.joined_def (v219 ()) []; Edge_spec.joined_def (v217 ()) (v218 ()); not_after_def (v24 ()) (v28 ()); is_less_def (v18 ()) (v18 ()); Edge_spec.joined_def [] (v218 ()); joined_in_def 31Z (v227 ()); joined_by_two_def (v227 ()); Edge_spec.joined_def (v224 ()) (v225 ()); not_after_def (v24 ()) (v35 ()); Edge_spec.joined_def (v218 ()) (v225 ()); not_after_def (v28 ()) (v35 ()); Edge_spec.joined_def [] (v225 ()); joined_one 30Z (v229 ())
let[@def transparent] v230 (u : unit) : Touch_check.entry = { spot = (v22 ()); turn = 0Z }
let[@def transparent] v231 (u : unit) : Touch_check.entry list = (v230 ()) :: []
let[@def transparent] v232 (u : unit) : Touch_check.entry = { spot = (v23 ()); turn = 0Z }
let[@def transparent] v233 (u : unit) : Touch_check.entry list = (v232 ()) :: []
let[@def transparent] v234 (u : unit) : Touch_check.entry = { spot = (v27 ()); turn = 0Z }
let[@def transparent] v235 (u : unit) : Touch_check.entry list = (v234 ()) :: []
let[@def transparent] v236 (u : unit) : Touch_check.entry = { spot = (v31 ()); turn = 0Z }
let[@def transparent] v237 (u : unit) : Touch_check.entry list = (v236 ()) :: []
let[@def transparent] v238 (u : unit) : Touch_check.entry list list = (v237 ()) :: []
let[@def transparent] v239 (u : unit) : Touch_check.entry list list = (v235 ()) :: (v238 ())
let[@def transparent] v240 (u : unit) : Touch_check.entry list list = (v233 ()) :: (v239 ())
let[@def transparent] v241 (u : unit) : Touch_check.entry list list = (v231 ()) :: (v240 ())
let[@def transparent] v242 (u : unit) : Touch_check.entry list = (v230 ()) :: (v233 ())
let[@def transparent] v243 (u : unit) : Touch_check.entry list = (v236 ()) :: (v235 ())
let[@def transparent] v244 (u : unit) : Touch_check.entry list list = (v243 ()) :: []
let[@def transparent] v245 (u : unit) : Touch_check.entry list list = (v242 ()) :: (v244 ())
let[@def transparent] v246 (u : unit) : Touch_check.entry list = (v232 ()) :: (v243 ())
let[@def transparent] v247 (u : unit) : Touch_check.entry list = (v230 ()) :: (v246 ())
let (step8 @ total) (u : unit) : {u : unit | zipped_in false 32Z (v241 ()) === (v247 ())} =
  zipped_in_def false 32Z (v241 ()); zipped_by_two_def false (v241 ()); zipped_by_two_def false (v239 ()); zipped_by_two_def false []; zipped_def false (v235 ()) (v237 ()); goes_before_def false (v236 ()) (v234 ()); one_spot_def (v31 ()) (v27 ()); spot_first_def (v31 ()) (v27 ()); zipped_def false (v235 ()) []; zipped_def false (v231 ()) (v233 ()); goes_before_def false (v232 ()) (v230 ()); one_spot_def (v23 ()) (v22 ()); spot_first_def (v23 ()) (v22 ()); zipped_def false [] (v233 ()); zipped_in_def false 31Z (v245 ()); zipped_by_two_def false (v245 ()); zipped_def false (v242 ()) (v243 ()); goes_before_def false (v236 ()) (v230 ()); one_spot_def (v31 ()) (v22 ()); spot_first_def (v31 ()) (v22 ()); zipped_def false (v233 ()) (v243 ()); goes_before_def false (v236 ()) (v232 ()); one_spot_def (v31 ()) (v23 ()); spot_first_def (v31 ()) (v23 ()); zipped_def false [] (v243 ()); zipped_one false 30Z (v247 ())
let[@def transparent] v248 (u : unit) : Touch_check.entry list = (v234 ()) :: (v237 ())
let[@def transparent] v249 (u : unit) : Touch_check.entry list = (v232 ()) :: (v248 ())
let[@def transparent] v250 (u : unit) : Touch_check.entry list = (v230 ()) :: (v249 ())
let (step9 @ total) (u : unit) : {u : unit | put_in_order false (v250 ()) === (v247 ())} =
  step8 (); put_in_order_def false (v250 ()); singles_def (v250 ()); singles_def (v249 ()); singles_def (v248 ()); singles_def (v237 ()); singles_def []
let (step10 @ total) (u : unit) : {u : unit | few_touch (v250 ()) === true} =
  step9 (); few_touch_def (v250 ()); all_right_def (v247 ()); right_entry_def (v230 ()); right_spot_def (v22 ()); all_right_def (v246 ()); right_entry_def (v232 ()); right_spot_def (v23 ()); all_right_def (v243 ()); right_entry_def (v236 ()); right_spot_def (v31 ()); all_right_def (v235 ()); right_entry_def (v234 ()); right_spot_def (v27 ()); all_right_def []; strictly_def false (v247 ()); goes_before_def false (v230 ()) (v232 ()); one_spot_def (v22 ()) (v23 ()); spot_first_def (v22 ()) (v23 ()); strictly_def false (v246 ()); goes_before_def false (v232 ()) (v236 ()); one_spot_def (v23 ()) (v31 ()); spot_first_def (v23 ()) (v31 ()); strictly_def false (v243 ()); goes_before_def false (v236 ()) (v234 ()); one_spot_def (v31 ()) (v27 ()); spot_first_def (v31 ()) (v27 ()); strictly_def false (v235 ()); strictly_def false []; met_again_def (v247 ()); met_again_def (v246 ()); met_again_def (v243 ()); met_again_def (v235 ()); met_again_def []; put_in_order_def true []; singles_def []; zipped_none true 32Z; strictly_def true []
let[@def transparent] v251 (u : unit) : Ring_check.placed = { edges = (v216 ()); place = 0Z }
let[@def transparent] v252 (u : unit) : Ring_check.placed list = (v251 ()) :: []
let (step11 @ total) (u : unit) : {u : unit | rings_right (v252 ()) === true} =
  step10 (); rings_right_def (v252 ()); all_closed_def (v252 ()); closed_def (v216 ()); follow_def (v22 ()) (v216 ()); same_spot_def (v23 ()) (v23 ()); same_frac_def (v20 ()) (v20 ()); same_frac_def (v18 ()) (v18 ()); follow_def (v22 ()) (v215 ()); same_spot_def (v27 ()) (v27 ()); follow_def (v22 ()) (v214 ()); same_spot_def (v31 ()) (v31 ()); follow_def (v22 ()) (v213 ()); same_spot_def (v22 ()) (v22 ()); all_closed_def []; all_corners_def (v252 ()); all_corners_def []; corners_and_def 0Z (v216 ()) []; corners_and_def 0Z (v215 ()) []; corners_and_def 0Z (v214 ()) []; corners_and_def 0Z (v213 ()) []; corners_and_def 0Z [] []; places_def (v252 ()); places_def []; put_in_order_def true (v231 ()); singles_def (v231 ()); singles_def []; zipped_one true 32Z (v231 ()); all_right_def (v231 ()); right_entry_def (v230 ()); right_spot_def (v22 ()); all_right_def []; strictly_def true (v231 ()); strictly_def true []
let[@def transparent] v253 (u : unit) : Part_check.loop list = (v144 ()) :: []
let (step12 @ total) (u : unit) : {u : unit | rings_pass (v147 ()) === true} =
  step11 (); rings_pass_def (v147 ()); placed_part_def (v146 ()); placed_rings_def (v253 ()) [0Z]; placed_rings_def [] []; arrows_of_def (v17 ()); arrows_of_def (v16 ()); arrows_of_def (v15 ()); arrows_of_def (v14 ()); arrows_of_def []; arrow_of_def (v13 ()); point_of_def (v3 ()) (v2 ()); Area_spec.reduced_def (v18 ()); Area_spec.divisor_def 0Z 1Z; Area_spec.divisor_def 1Z 0Z; place_def (v3 ()) (v2 ()); Area_spec.reduced_def (v19 ()); Area_spec.divisor_def 0Z 2Z; Area_spec.divisor_def 2Z 0Z; point_of_def (v3 ()) (v8 ()); Area_spec.reduced_def (v20 ()); Area_spec.divisor_def 2Z 1Z; place_def (v3 ()) (v8 ()); arrow_of_def (v10 ()); point_of_def (v4 ()) (v8 ()); place_def (v4 ()) (v8 ()); Area_spec.reduced_def (v21 ()); Area_spec.divisor_def 4Z 2Z; arrow_of_def (v9 ()); point_of_def (v4 ()) (v2 ()); place_def (v4 ()) (v2 ()); arrow_of_def (v5 ()); rings_pass_def []
let[@def transparent] v254 (u : unit) : Part_check.loops list = (v145 ()) :: []
let[@def transparent] v255 (u : unit) : Row_check.tag = { number = 0Z; part = 0Z; rank = 0Z; hole = false }
let[@def transparent] v256 (u : unit) : Row_check.marked = { line = (v7 ()); upto = (v8 ()); tag = (v255 ()) }
let[@def transparent] v257 (u : unit) : Row_check.marked = { line = (v12 ()); upto = (v8 ()); tag = (v255 ()) }
let[@def transparent] v258 (u : unit) : Row_check.marked list = (v257 ()) :: []
let[@def transparent] v259 (u : unit) : Row_check.marked list = (v256 ()) :: (v258 ())
let[@def transparent] v260 (u : unit) : Row_check.marked list = (v256 ()) :: []
let[@def transparent] v261 (u : unit) : Row_check.marked list list = (v258 ()) :: []
let[@def transparent] v262 (u : unit) : Row_check.marked list list = (v260 ()) :: (v261 ())
let[@def transparent] v263 (u : unit) : Row_check.marked list = (v257 ()) :: (v260 ())
let[@def transparent] v264 (u : unit) : Row_check.tag list = (v255 ()) :: []
let (step13 @ total) (u : unit) : {u : unit | nested (v211 ()) (v254 ()) === true} =
  nested_def (v211 ()) (v254 ()); right_parts_def (v254 ()); right_pieces_def (v17 ()); right_piece_def (v5 ()); is_west_def (v3 ()) (v4 ()) (v2 ()); place_def (v4 ()) (v2 ()); place_def (v3 ()) (v2 ()); right_pieces_def (v16 ()); right_piece_def (v9 ()); Cell_spec.before_def (v8 ()) (v2 ()); right_pieces_def (v15 ()); right_piece_def (v10 ()); is_west_def (v4 ()) (v3 ()) (v8 ()); place_def (v3 ()) (v8 ()); place_def (v4 ()) (v8 ()); is_west_def (v3 ()) (v4 ()) (v8 ()); right_pieces_def (v14 ()); right_piece_def (v13 ()); right_pieces_def []; right_rings_def []; right_parts_def []; all_deeper_def (v254 ()); one_deeper_def 0Z []; all_deeper_def []; of_parts_def 0Z (v254 ()); amount_def []; of_parts_def 1Z []; of_holes_def 0Z 1Z [] []; outer_tag_def 0Z (v144 ()); walls_and_def (v255 ()) (v17 ()) []; walls_and_def (v255 ()) (v16 ()) []; walls_and_def (v255 ()) (v15 ()) []; walls_and_def (v255 ()) (v14 ()) []; walls_and_def (v255 ()) [] []; by_height_def (v259 ()); Part_check.one_by_one_def (v259 ()); Part_check.one_by_one_def (v258 ()); Part_check.one_by_one_def []; in_one_in_def 32Z (v262 ()); in_one_by_two_def (v262 ()); in_one_by_two_def []; in_one_def (v260 ()) (v258 ()); starts_first_def (v256 ()) (v257 ()); Cell_spec.before_def (v2 ()) (v2 ()); is_west_def (v4 ()) (v3 ()) (v2 ()); in_one_def (v260 ()) []; put_one 31Z (v263 ()); without_fault_def (v211 ()) (v263 ()); right_items_def (v263 ()); right_items_def (v260 ()); right_items_def []; by_begin_def (v263 ()); by_begin_def (v260 ()); by_begin_def []; begins_from_def (v2 ()) (v263 ()); sweep_def (v2 ()) (v209 ()) [] (v263 ()); not_ended_def (v2 ()) []; begun_def (v2 ()) (v8 ()) [] (v263 ()); put_in_def (v2 ()) (v8 ()) (v257 ()) []; begun_def (v2 ()) (v8 ()) (v258 ()) (v260 ()); put_in_def (v2 ()) (v8 ()) (v256 ()) (v258 ()); goes_first_def (v2 ()) (v8 ()) (v256 ()) (v257 ()); begun_def (v2 ()) (v8 ()) (v259 ()) []; in_time_def (v2 ()) (v8 ()) (v259 ()); Cell_spec.before_def (v8 ()) (v8 ()); in_time_def (v2 ()) (v8 ()) (v258 ()); in_time_def (v2 ()) (v8 ()) []; begins_from_def (v8 ()) []; ordered_def (v2 ()) (v8 ()) (v259 ()); east_first_def (v2 ()) (v8 ()) (v4 ()) (v3 ()); ordered_def (v2 ()) (v8 ()) (v258 ()); ordered_def (v2 ()) (v8 ()) []; walk_def [] (v259 ()); may_enter_def [] (v255 ()); differ_def true false; walk_def (v264 ()) (v258 ()); may_enter_def (v264 ()) (v255 ()); same_tag_def (v255 ()) (v255 ()); differ_def false false; walk_def [] []; sweep_def (v8 ()) [] (v259 ()) []; not_ended_def (v8 ()) (v259 ()); not_ended_def (v8 ()) (v258 ()); not_ended_def (v8 ()) []; is_empty_def []
let[@def transparent] v265 (u : unit) : Edge_spec.point list = (v31 ()) :: []
let[@def transparent] v266 (u : unit) : Edge_spec.point list = (v27 ()) :: (v265 ())
let[@def transparent] v267 (u : unit) : Edge_spec.point list = (v23 ()) :: (v266 ())
let[@def transparent] v268 (u : unit) : Edge_spec.point list = (v22 ()) :: (v267 ())
let[@def transparent] v269 (u : unit) : Edge_spec.point list list = (v268 ()) :: []
let[@def transparent] v270 (u : unit) : Edge_spec.point list list list = (v269 ()) :: []
let (step14 @ total) (u : unit) : {u : unit | passes_all (v229 ()) (v212 ()) === true} =
  step7 (); step12 (); step13 (); passes_all_def (v229 ()) (v212 ()); parts_only_def (v147 ()); parts_only_def []; of_all_def (v254 ()); of_all_def []; of_rings_def [] []; arrows_of_def (v17 ()); arrows_of_def (v16 ()); arrows_of_def (v15 ()); arrows_of_def (v14 ()); arrows_of_def []; arrow_of_def (v13 ()); point_of_def (v3 ()) (v2 ()); Area_spec.reduced_def (v18 ()); Area_spec.divisor_def 0Z 1Z; Area_spec.divisor_def 1Z 0Z; place_def (v3 ()) (v2 ()); Area_spec.reduced_def (v19 ()); Area_spec.divisor_def 0Z 2Z; Area_spec.divisor_def 2Z 0Z; point_of_def (v3 ()) (v8 ()); Area_spec.reduced_def (v20 ()); Area_spec.divisor_def 2Z 1Z; place_def (v3 ()) (v8 ()); arrow_of_def (v10 ()); point_of_def (v4 ()) (v8 ()); place_def (v4 ()) (v8 ()); Area_spec.reduced_def (v21 ()); Area_spec.divisor_def 4Z 2Z; arrow_of_def (v9 ()); point_of_def (v4 ()) (v2 ()); place_def (v4 ()) (v2 ()); arrow_of_def (v5 ()); arrows_and_def (v216 ()) []; arrows_and_def (v215 ()) []; arrows_and_def (v214 ()) []; arrows_and_def (v213 ()) []; arrows_and_def [] []; same_arrows_def (v229 ()) (v229 ()); same_arrow_def (v24 ()) (v24 ()); same_spot_def (v22 ()) (v22 ()); same_frac_def (v18 ()) (v18 ()); same_spot_def (v23 ()) (v23 ()); same_frac_def (v20 ()) (v20 ()); same_arrows_def (v228 ()) (v228 ()); same_arrow_def (v28 ()) (v28 ()); same_spot_def (v27 ()) (v27 ()); same_arrows_def (v225 ()) (v225 ()); same_arrow_def (v35 ()) (v35 ()); same_spot_def (v31 ()) (v31 ()); same_arrows_def (v219 ()) (v219 ()); same_arrow_def (v32 ()) (v32 ()); same_arrows_def [] []; given_parts_def (v147 ()); given_parts_def []; given_part_def (v145 ()); given_rings_def []; given_ring_def (v144 ()); corners_of_def (v216 ()); corners_of_def (v215 ()); corners_of_def (v214 ()); corners_of_def (v213 ()); corners_of_def []; in_right_order_def (v270 ()); each_in_order_def (v270 ()); part_in_order_def (v269 ()); all_begin_lowest_def (v269 ()); begins_lowest_def (v268 ()); all_higher_def (v22 ()) (v267 ()); is_lower_def (v22 ()) (v23 ()); is_less_def (v18 ()) (v18 ()); is_less_def (v18 ()) (v20 ()); all_higher_def (v22 ()) (v266 ()); is_lower_def (v22 ()) (v27 ()); all_higher_def (v22 ()) (v265 ()); is_lower_def (v22 ()) (v31 ()); all_higher_def (v22 ()) []; all_begin_lowest_def []; first_edges_def [] []; Edge_plain.all_in_order_def []; each_in_order_def []; first_of_parts_def (v270 ()); first_of_parts_def []; first_edges_def (v269 ()) []; round_def (v268 ()); on_from_def (v22 ()) (v268 ()); on_from_def (v22 ()) (v267 ()); on_from_def (v22 ()) (v266 ()); on_from_def (v22 ()) (v265 ()); Edge_plain.all_in_order_def (v217 ())
let[@def transparent] v271 (u : unit) : Part_spec.outcome = Parts (v147 ())
let (parts_of_the_border @ total) (u : unit) : {u : unit | parts_from (v17 ()) === (v271 ())} =
  step1 (); step6 (); step7 (); step14 (); parts_from_def (v17 ()); arrows_of_def (v17 ()); arrows_of_def (v16 ()); arrows_of_def (v15 ()); arrows_of_def (v14 ()); arrows_of_def []; arrow_of_def (v13 ()); point_of_def (v3 ()) (v2 ()); Area_spec.reduced_def (v18 ()); Area_spec.divisor_def 0Z 1Z; Area_spec.divisor_def 1Z 0Z; place_def (v3 ()) (v2 ()); Area_spec.reduced_def (v19 ()); Area_spec.divisor_def 0Z 2Z; Area_spec.divisor_def 2Z 0Z; point_of_def (v3 ()) (v8 ()); Area_spec.reduced_def (v20 ()); Area_spec.divisor_def 2Z 1Z; place_def (v3 ()) (v8 ()); arrow_of_def (v10 ()); point_of_def (v4 ()) (v8 ()); place_def (v4 ()) (v8 ()); Area_spec.reduced_def (v21 ()); Area_spec.divisor_def 4Z 2Z; arrow_of_def (v9 ()); point_of_def (v4 ()) (v2 ()); place_def (v4 ()) (v2 ()); arrow_of_def (v5 ())
let (square_given @ total) (u : unit) : {u : unit | given_parts (v147 ()) === (v270 ())} =
  given_parts_def (v147 ()); given_parts_def []; given_part_def (v145 ()); given_rings_def []; given_ring_def (v144 ()); arrows_of_def (v17 ()); arrows_of_def (v16 ()); arrows_of_def (v15 ()); arrows_of_def (v14 ()); arrows_of_def []; arrow_of_def (v13 ()); point_of_def (v3 ()) (v2 ()); Area_spec.reduced_def (v18 ()); Area_spec.divisor_def 0Z 1Z; Area_spec.divisor_def 1Z 0Z; place_def (v3 ()) (v2 ()); Area_spec.reduced_def (v19 ()); Area_spec.divisor_def 0Z 2Z; Area_spec.divisor_def 2Z 0Z; point_of_def (v3 ()) (v8 ()); Area_spec.reduced_def (v20 ()); Area_spec.divisor_def 2Z 1Z; place_def (v3 ()) (v8 ()); arrow_of_def (v10 ()); point_of_def (v4 ()) (v8 ()); place_def (v4 ()) (v8 ()); Area_spec.reduced_def (v21 ()); Area_spec.divisor_def 4Z 2Z; arrow_of_def (v9 ()); point_of_def (v4 ()) (v2 ()); place_def (v4 ()) (v2 ()); arrow_of_def (v5 ()); corners_of_def (v216 ()); corners_of_def (v215 ()); corners_of_def (v214 ()); corners_of_def (v213 ()); corners_of_def []
let[@def transparent] v272 (u : unit) : Cell_spec.item = { above = 4Z; below = 1Z; of_ = (v1 ()) }
let[@def transparent] v273 (u : unit) : Cell_spec.item list = (v272 ()) :: []
let[@def transparent] v274 (u : unit) : Cell_spec.item = { above = 1Z; below = 1Z; of_ = (v1 ()) }
let[@def transparent] v275 (u : unit) : Cell_spec.item list = (v274 ()) :: []
let[@def transparent] v276 (u : unit) : Cell_spec.item = { above = 5Z; below = 1Z; of_ = (v1 ()) }
let[@def transparent] v277 (u : unit) : Cell_spec.item list = (v276 ()) :: []
let[@def transparent] v278 (u : unit) : Cell_spec.item list list = (v277 ()) :: []
let[@def transparent] v279 (u : unit) : Cell_spec.item list list = (v209 ()) :: (v278 ())
let[@def transparent] v280 (u : unit) : Cell_spec.item list list = (v275 ()) :: (v279 ())
let[@def transparent] v281 (u : unit) : Cell_spec.item list list = (v209 ()) :: (v280 ())
let[@def transparent] v282 (u : unit) : Cell_spec.item list list = (v275 ()) :: (v281 ())
let[@def transparent] v283 (u : unit) : Cell_spec.item list list = (v273 ()) :: (v282 ())
let[@def transparent] v284 (u : unit) : Cell_spec.item list list = (v273 ()) :: (v283 ())
let[@def transparent] v285 (u : unit) : Cell_spec.item list = (v272 ()) :: (v273 ())
let[@def transparent] v286 (u : unit) : Cell_spec.item list = (v274 ()) :: (v209 ())
let[@def transparent] v287 (u : unit) : Cell_spec.item list list = (v286 ()) :: (v278 ())
let[@def transparent] v288 (u : unit) : Cell_spec.item list list = (v286 ()) :: (v287 ())
let[@def transparent] v289 (u : unit) : Cell_spec.item list list = (v285 ()) :: (v288 ())
let[@def transparent] v290 (u : unit) : Cell_spec.item list = (v8 ()) :: (v285 ())
let[@def transparent] v291 (u : unit) : Cell_spec.item list = (v274 ()) :: (v290 ())
let[@def transparent] v292 (u : unit) : Cell_spec.item list = (v8 ()) :: (v277 ())
let[@def transparent] v293 (u : unit) : Cell_spec.item list = (v274 ()) :: (v292 ())
let[@def transparent] v294 (u : unit) : Cell_spec.item list list = (v293 ()) :: []
let[@def transparent] v295 (u : unit) : Cell_spec.item list list = (v291 ()) :: (v294 ())
let[@def transparent] v296 (u : unit) : Cell_spec.item list = (v272 ()) :: (v277 ())
let[@def transparent] v297 (u : unit) : Cell_spec.item list = (v272 ()) :: (v296 ())
let[@def transparent] v298 (u : unit) : Cell_spec.item list = (v8 ()) :: (v297 ())
let[@def transparent] v299 (u : unit) : Cell_spec.item list = (v8 ()) :: (v298 ())
let[@def transparent] v300 (u : unit) : Cell_spec.item list = (v274 ()) :: (v299 ())
let[@def transparent] v301 (u : unit) : Cell_spec.item list = (v274 ()) :: (v300 ())
let (step17 @ total) (u : unit) : {u : unit | Cell_spec.merged_in 24Z (v284 ()) === (v301 ())} =
  Cell_spec.merged_in_def 24Z (v284 ()); Cell_spec.merged_by_two_def (v284 ()); Cell_spec.merged_by_two_def (v282 ()); Cell_spec.merged_by_two_def (v280 ()); Cell_spec.merged_by_two_def (v278 ()); Cell_spec.merged_def (v275 ()) (v209 ()); Cell_spec.before_def (v274 ()) (v8 ()); Cell_spec.merged_def [] (v209 ()); Cell_spec.merged_def (v273 ()) (v273 ()); Cell_spec.before_def (v272 ()) (v272 ()); Cell_spec.merged_def [] (v273 ()); Cell_spec.merged_in_def 23Z (v289 ()); Cell_spec.merged_by_two_def (v289 ()); Cell_spec.merged_by_two_def (v287 ()); Cell_spec.merged_by_two_def []; Cell_spec.merged_def (v286 ()) (v277 ()); Cell_spec.before_def (v274 ()) (v276 ()); Cell_spec.merged_def (v209 ()) (v277 ()); Cell_spec.before_def (v8 ()) (v276 ()); Cell_spec.merged_def [] (v277 ()); Cell_spec.merged_def (v285 ()) (v286 ()); Cell_spec.before_def (v272 ()) (v274 ()); Cell_spec.merged_def (v285 ()) (v209 ()); Cell_spec.before_def (v272 ()) (v8 ()); Cell_spec.merged_def (v285 ()) []; Cell_spec.merged_in_def 22Z (v295 ()); Cell_spec.merged_by_two_def (v295 ()); Cell_spec.merged_def (v291 ()) (v293 ()); Cell_spec.before_def (v274 ()) (v274 ()); Cell_spec.merged_def (v290 ()) (v293 ()); Cell_spec.before_def (v8 ()) (v274 ()); Cell_spec.merged_def (v290 ()) (v292 ()); Cell_spec.before_def (v8 ()) (v8 ()); Cell_spec.merged_def (v285 ()) (v292 ()); Cell_spec.merged_def (v285 ()) (v277 ()); Cell_spec.before_def (v272 ()) (v276 ()); Cell_spec.merged_def (v273 ()) (v277 ()); merged_one 21Z (v301 ())
let[@def transparent] v302 (u : unit) : Cell_spec.item list = (v8 ()) :: (v293 ())
let[@def transparent] v303 (u : unit) : Cell_spec.item list = (v274 ()) :: (v302 ())
let[@def transparent] v304 (u : unit) : Cell_spec.item list = (v272 ()) :: (v303 ())
let[@def transparent] v305 (u : unit) : Cell_spec.item list = (v272 ()) :: (v304 ())
let (step18 @ total) (u : unit) : {u : unit | Cell_spec.sorted (v305 ()) === (v301 ())} =
  step17 (); Cell_spec.sorted_def (v305 ()); Cell_spec.single_def (v305 ()); Cell_spec.single_def (v304 ()); Cell_spec.single_def (v303 ()); Cell_spec.single_def (v302 ()); Cell_spec.single_def (v293 ()); Cell_spec.single_def (v292 ()); Cell_spec.single_def (v277 ()); Cell_spec.single_def []
let[@def transparent] v306 (u : unit) : Cell_spec.side = { low = 0Z; high = 4Z; cut = 16Z; lean = (-4Z); rise = 4Z; of_part = 0Z; of_ring = 0Z; climbs = 1Z; weight = 1Z }
let[@def transparent] v307 (u : unit) : Cell_spec.side = { low = 0Z; high = 4Z; cut = 0Z; lean = 0Z; rise = 4Z; of_part = 0Z; of_ring = 0Z; climbs = (-1Z); weight = 1Z }
let[@def transparent] v308 (u : unit) : Cell_spec.side = { low = 1Z; high = 2Z; cut = 1Z; lean = 0Z; rise = 1Z; of_part = 0Z; of_ring = 1Z; climbs = 1Z; weight = 1Z }
let[@def transparent] v309 (u : unit) : Cell_spec.side = { low = 1Z; high = 2Z; cut = 3Z; lean = (-1Z); rise = 1Z; of_part = 0Z; of_ring = 1Z; climbs = (-1Z); weight = 1Z }
let[@def transparent] v310 (u : unit) : Cell_spec.side list = (v309 ()) :: []
let[@def transparent] v311 (u : unit) : Cell_spec.side list = (v308 ()) :: (v310 ())
let[@def transparent] v312 (u : unit) : Cell_spec.side list = (v307 ()) :: (v311 ())
let[@def transparent] v313 (u : unit) : Cell_spec.side list = (v306 ()) :: (v312 ())
let[@def transparent] v314 (u : unit) : Cell_spec.item = { above = (-8Z); below = 4Z; of_ = (v306 ()) }
let[@def transparent] v315 (u : unit) : Cell_spec.item = { above = 0Z; below = 4Z; of_ = (v307 ()) }
let[@def transparent] v316 (u : unit) : Cell_spec.item list = (v315 ()) :: []
let[@def transparent] v317 (u : unit) : Cell_spec.item list = (v314 ()) :: (v316 ())
let[@def transparent] v318 (u : unit) : Cell_spec.item list = (v314 ()) :: []
let[@def transparent] v319 (u : unit) : Cell_spec.item list list = (v316 ()) :: []
let[@def transparent] v320 (u : unit) : Cell_spec.item list list = (v318 ()) :: (v319 ())
let[@def transparent] v321 (u : unit) : Cell_spec.passed = { odd = []; wound = []; sum = 0Z }
let[@def transparent] v322 (u : unit) : Cell_spec.wound = { p = 0Z; r = 0Z; k = 1Z }
let[@def transparent] v323 (u : unit) : Cell_spec.wound list = (v322 ()) :: []
let[@def transparent] v324 (u : unit) : Cell_spec.passed = { odd = [0Z]; wound = (v323 ()); sum = 1Z }
let[@def transparent] v325 (u : unit) : Border_spec.wall = { along = (v306 ()); north = true }
let[@def transparent] v326 (u : unit) : Border_spec.wall = { along = (v307 ()); north = false }
let[@def transparent] v327 (u : unit) : Border_spec.wall list = (v326 ()) :: []
let[@def transparent] v328 (u : unit) : Border_spec.wall list = (v325 ()) :: (v327 ())
let[@def transparent] v329 (u : unit) : Border_spec.row = { base = (v8 ()); upto = (v272 ()); walls = (v328 ()) }
let (step19 @ total) (u : unit) : {u : unit | row_of Odd (v313 ()) (v8 ()) (v272 ()) === (v329 ())} =
  row_of_def Odd (v313 ()) (v8 ()) (v272 ()); mid_below_def (v8 ()) (v272 ()); mid_above_def (v8 ()) (v272 ()); Cell_spec.at_height_def 6Z 2Z (v313 ()); Cell_spec.at_height_def 6Z 2Z (v312 ()); Cell_spec.at_height_def 6Z 2Z (v311 ()); Cell_spec.at_height_def 6Z 2Z (v310 ()); Cell_spec.at_height_def 6Z 2Z []; Cell_spec.sorted_def (v317 ()); Cell_spec.single_def (v317 ()); Cell_spec.single_def (v316 ()); Cell_spec.single_def []; Cell_spec.merged_in_def 24Z (v320 ()); Cell_spec.merged_by_two_def (v320 ()); Cell_spec.merged_by_two_def []; Cell_spec.merged_def (v318 ()) (v316 ()); Cell_spec.before_def (v314 ()) (v315 ()); Cell_spec.merged_def [] (v316 ()); merged_one 23Z (v317 ()); start_def (); walls_of_def Odd (v321 ()) false (v317 ()); pass_def (v321 ()) (v306 ()); turns_of_def [] 0Z 0Z; without_ring_def [] 0Z 0Z; has_number_def [] 0Z; Cell_spec.before_def (v315 ()) (v314 ()); is_in_def Odd (v324 ()); one_of_first_def [0Z]; walls_of_def Odd (v324 ()) true (v316 ()); pass_def (v324 ()) (v307 ()); turns_of_def (v323 ()) 0Z 0Z; without_ring_def (v323 ()) 0Z 0Z; has_number_def [0Z] 0Z; without_def [0Z] 0Z; without_def [] 0Z; is_in_def Odd (v321 ()); one_of_first_def []; walls_of_def Odd (v321 ()) false []; differ_def false true; differ_def true false
let[@def transparent] v330 (u : unit) : Border_spec.row = { base = (v272 ()); upto = (v276 ()); walls = [] }
let[@def transparent] v331 (u : unit) : Border_spec.row list = (v330 ()) :: []
let[@def transparent] v332 (u : unit) : Border_spec.row list = (v329 ()) :: (v331 ())
let (step20 @ total) (u : unit) : {u : unit | rows_at Odd (v313 ()) (v8 ()) (v297 ()) [] === (v332 ())} =
  step19 (); rows_at_def Odd (v313 ()) (v8 ()) (v297 ()) []; rows_at_def Odd (v313 ()) (v272 ()) (v296 ()) []; rows_at_def Odd (v313 ()) (v272 ()) (v277 ()) []; rows_at_def Odd (v313 ()) (v276 ()) [] []; Cell_spec.before_def (v276 ()) (v272 ()); row_of_def Odd (v313 ()) (v272 ()) (v276 ()); mid_below_def (v272 ()) (v276 ()); mid_above_def (v272 ()) (v276 ()); Cell_spec.at_height_def 9Z 2Z (v313 ()); Cell_spec.at_height_def 9Z 2Z (v312 ()); Cell_spec.at_height_def 9Z 2Z (v311 ()); Cell_spec.at_height_def 9Z 2Z (v310 ()); Cell_spec.at_height_def 9Z 2Z []; Cell_spec.sorted_def []; Cell_spec.single_def []; merged_none 24Z; start_def (); walls_of_def Odd (v321 ()) false []; Cell_spec.before_def (v272 ()) (v272 ()); Cell_spec.before_def (v272 ()) (v8 ())
let (step21 @ total) (u : unit) : {u : unit | rows_at Odd (v313 ()) (v8 ()) (v298 ()) [] === (v332 ())} =
  step20 (); rows_at_def Odd (v313 ()) (v8 ()) (v298 ()) []; Cell_spec.before_def (v8 ()) (v8 ())
let[@def transparent] v333 (u : unit) : Cell_spec.item = { above = (-20Z); below = 4Z; of_ = (v306 ()) }
let[@def transparent] v334 (u : unit) : Cell_spec.item = { above = (-2Z); below = 1Z; of_ = (v308 ()) }
let[@def transparent] v335 (u : unit) : Cell_spec.item = { above = (-3Z); below = 1Z; of_ = (v309 ()) }
let[@def transparent] v336 (u : unit) : Cell_spec.item list = (v335 ()) :: []
let[@def transparent] v337 (u : unit) : Cell_spec.item list = (v334 ()) :: (v336 ())
let[@def transparent] v338 (u : unit) : Cell_spec.item list = (v315 ()) :: (v337 ())
let[@def transparent] v339 (u : unit) : Cell_spec.item list = (v333 ()) :: (v338 ())
let[@def transparent] v340 (u : unit) : Cell_spec.item list = (v333 ()) :: []
let[@def transparent] v341 (u : unit) : Cell_spec.item list = (v334 ()) :: []
let[@def transparent] v342 (u : unit) : Cell_spec.item list list = (v336 ()) :: []
let[@def transparent] v343 (u : unit) : Cell_spec.item list list = (v341 ()) :: (v342 ())
let[@def transparent] v344 (u : unit) : Cell_spec.item list list = (v316 ()) :: (v343 ())
let[@def transparent] v345 (u : unit) : Cell_spec.item list list = (v340 ()) :: (v344 ())
let[@def transparent] v346 (u : unit) : Cell_spec.item list = (v333 ()) :: (v316 ())
let[@def transparent] v347 (u : unit) : Cell_spec.item list = (v335 ()) :: (v341 ())
let[@def transparent] v348 (u : unit) : Cell_spec.item list list = (v347 ()) :: []
let[@def transparent] v349 (u : unit) : Cell_spec.item list list = (v346 ()) :: (v348 ())
let[@def transparent] v350 (u : unit) : Cell_spec.item list = (v334 ()) :: (v316 ())
let[@def transparent] v351 (u : unit) : Cell_spec.item list = (v335 ()) :: (v350 ())
let[@def transparent] v352 (u : unit) : Cell_spec.item list = (v333 ()) :: (v351 ())
let[@def transparent] v353 (u : unit) : Cell_spec.wound = { p = 0Z; r = 1Z; k = (-1Z) }
let[@def transparent] v354 (u : unit) : Cell_spec.wound list = (v353 ()) :: (v323 ())
let[@def transparent] v355 (u : unit) : Cell_spec.passed = { odd = []; wound = (v354 ()); sum = 0Z }
let[@def transparent] v356 (u : unit) : Border_spec.wall = { along = (v309 ()); north = false }
let[@def transparent] v357 (u : unit) : Border_spec.wall = { along = (v308 ()); north = true }
let[@def transparent] v358 (u : unit) : Border_spec.wall list = (v357 ()) :: (v327 ())
let[@def transparent] v359 (u : unit) : Border_spec.wall list = (v356 ()) :: (v358 ())
let[@def transparent] v360 (u : unit) : Border_spec.wall list = (v325 ()) :: (v359 ())
let[@def transparent] v361 (u : unit) : Border_spec.row = { base = (v274 ()); upto = (v8 ()); walls = (v360 ()) }
let (step22 @ total) (u : unit) : {u : unit | row_of Odd (v313 ()) (v274 ()) (v8 ()) === (v361 ())} =
  row_of_def Odd (v313 ()) (v274 ()) (v8 ()); mid_below_def (v274 ()) (v8 ()); mid_above_def (v274 ()) (v8 ()); Cell_spec.at_height_def 3Z 2Z (v313 ()); Cell_spec.at_height_def 3Z 2Z (v312 ()); Cell_spec.at_height_def 3Z 2Z (v311 ()); Cell_spec.at_height_def 3Z 2Z (v310 ()); Cell_spec.at_height_def 3Z 2Z []; Cell_spec.sorted_def (v339 ()); Cell_spec.single_def (v339 ()); Cell_spec.single_def (v338 ()); Cell_spec.single_def (v337 ()); Cell_spec.single_def (v336 ()); Cell_spec.single_def []; Cell_spec.merged_in_def 24Z (v345 ()); Cell_spec.merged_by_two_def (v345 ()); Cell_spec.merged_by_two_def (v343 ()); Cell_spec.merged_by_two_def []; Cell_spec.merged_def (v341 ()) (v336 ()); Cell_spec.before_def (v334 ()) (v335 ()); Cell_spec.merged_def (v341 ()) []; Cell_spec.merged_def (v340 ()) (v316 ()); Cell_spec.before_def (v333 ()) (v315 ()); Cell_spec.merged_def [] (v316 ()); Cell_spec.merged_in_def 23Z (v349 ()); Cell_spec.merged_by_two_def (v349 ()); Cell_spec.merged_def (v346 ()) (v347 ()); Cell_spec.before_def (v333 ()) (v335 ()); Cell_spec.merged_def (v316 ()) (v347 ()); Cell_spec.before_def (v315 ()) (v335 ()); Cell_spec.merged_def (v316 ()) (v341 ()); Cell_spec.before_def (v315 ()) (v334 ()); Cell_spec.merged_def (v316 ()) []; merged_one 22Z (v352 ()); start_def (); walls_of_def Odd (v321 ()) false (v352 ()); pass_def (v321 ()) (v306 ()); turns_of_def [] 0Z 0Z; without_ring_def [] 0Z 0Z; has_number_def [] 0Z; Cell_spec.before_def (v335 ()) (v333 ()); is_in_def Odd (v324 ()); one_of_first_def [0Z]; walls_of_def Odd (v324 ()) true (v351 ()); pass_def (v324 ()) (v309 ()); turns_of_def (v323 ()) 0Z 1Z; turns_of_def [] 0Z 1Z; without_ring_def (v323 ()) 0Z 1Z; without_ring_def [] 0Z 1Z; has_number_def [0Z] 0Z; without_def [0Z] 0Z; without_def [] 0Z; is_in_def Odd (v355 ()); one_of_first_def []; walls_of_def Odd (v355 ()) false (v350 ()); pass_def (v355 ()) (v308 ()); turns_of_def (v354 ()) 0Z 1Z; without_ring_def (v354 ()) 0Z 1Z; walls_of_def Odd (v324 ()) true (v316 ()); pass_def (v324 ()) (v307 ()); turns_of_def (v323 ()) 0Z 0Z; without_ring_def (v323 ()) 0Z 0Z; is_in_def Odd (v321 ()); walls_of_def Odd (v321 ()) false []; differ_def false true; differ_def true false
let[@def transparent] v362 (u : unit) : Border_spec.row list = (v361 ()) :: (v332 ())
let (step23 @ total) (u : unit) : {u : unit | rows_at Odd (v313 ()) (v274 ()) (v299 ()) [] === (v362 ())} =
  step21 (); step22 (); rows_at_def Odd (v313 ()) (v274 ()) (v299 ()) []; Cell_spec.before_def (v8 ()) (v274 ())
let (step24 @ total) (u : unit) : {u : unit | rows_at Odd (v313 ()) (v274 ()) (v300 ()) [] === (v362 ())} =
  step23 (); rows_at_def Odd (v313 ()) (v274 ()) (v300 ()) []; Cell_spec.before_def (v274 ()) (v274 ())
let[@def transparent] v363 (u : unit) : Cell_spec.item = { above = (-28Z); below = 4Z; of_ = (v306 ()) }
let[@def transparent] v364 (u : unit) : Cell_spec.item list = (v363 ()) :: (v316 ())
let[@def transparent] v365 (u : unit) : Cell_spec.item list = (v363 ()) :: []
let[@def transparent] v366 (u : unit) : Cell_spec.item list list = (v365 ()) :: (v319 ())
let[@def transparent] v367 (u : unit) : Border_spec.row = { base = (v2 ()); upto = (v274 ()); walls = (v328 ()) }
let (step25 @ total) (u : unit) : {u : unit | row_of Odd (v313 ()) (v2 ()) (v274 ()) === (v367 ())} =
  row_of_def Odd (v313 ()) (v2 ()) (v274 ()); mid_below_def (v2 ()) (v274 ()); mid_above_def (v2 ()) (v274 ()); Cell_spec.at_height_def 1Z 2Z (v313 ()); Cell_spec.at_height_def 1Z 2Z (v312 ()); Cell_spec.at_height_def 1Z 2Z (v311 ()); Cell_spec.at_height_def 1Z 2Z (v310 ()); Cell_spec.at_height_def 1Z 2Z []; Cell_spec.sorted_def (v364 ()); Cell_spec.single_def (v364 ()); Cell_spec.single_def (v316 ()); Cell_spec.single_def []; Cell_spec.merged_in_def 24Z (v366 ()); Cell_spec.merged_by_two_def (v366 ()); Cell_spec.merged_by_two_def []; Cell_spec.merged_def (v365 ()) (v316 ()); Cell_spec.before_def (v363 ()) (v315 ()); Cell_spec.merged_def [] (v316 ()); merged_one 23Z (v364 ()); start_def (); walls_of_def Odd (v321 ()) false (v364 ()); pass_def (v321 ()) (v306 ()); turns_of_def [] 0Z 0Z; without_ring_def [] 0Z 0Z; has_number_def [] 0Z; Cell_spec.before_def (v315 ()) (v363 ()); is_in_def Odd (v324 ()); one_of_first_def [0Z]; walls_of_def Odd (v324 ()) true (v316 ()); pass_def (v324 ()) (v307 ()); turns_of_def (v323 ()) 0Z 0Z; without_ring_def (v323 ()) 0Z 0Z; has_number_def [0Z] 0Z; without_def [0Z] 0Z; without_def [] 0Z; is_in_def Odd (v321 ()); one_of_first_def []; walls_of_def Odd (v321 ()) false []; differ_def false true; differ_def true false
let[@def transparent] v368 (u : unit) : Border_spec.row list = (v367 ()) :: (v362 ())
let (step26 @ total) (u : unit) : {u : unit | rows_at Odd (v313 ()) (v2 ()) (v301 ()) [] === (v368 ())} =
  step24 (); step25 (); rows_at_def Odd (v313 ()) (v2 ()) (v301 ()) []; Cell_spec.before_def (v274 ()) (v2 ())
let (step27 @ total) (u : unit) : {u : unit | strip_rows Odd (v313 ()) 0Z 5Z [] === (v368 ())} =
  step18 (); step26 (); strip_rows_def Odd (v313 ()) 0Z 5Z []; passing_def 0Z 5Z (v313 ()); passing_def 0Z 5Z (v312 ()); passing_def 0Z 5Z (v311 ()); passing_def 0Z 5Z (v310 ()); passing_def 0Z 5Z []; height_def 5Z 1Z; nowhere_def (); Cell_spec.crossings_def 0Z 5Z (v313 ()) (v277 ()); Cell_spec.crossings_def 0Z 5Z (v312 ()) (v277 ()); Cell_spec.crossings_def 0Z 5Z (v311 ()) (v277 ()); Cell_spec.crossings_def 0Z 5Z (v310 ()) (v277 ()); Cell_spec.crossings_def 0Z 5Z [] (v277 ()); Cell_spec.crossings_of_def 0Z 5Z (v309 ()) [] (v277 ()); Cell_spec.crossings_of_def 0Z 5Z (v308 ()) (v310 ()) (v277 ()); Cell_spec.crossings_of_def 0Z 5Z (v308 ()) [] (v277 ()); Cell_spec.crossing_def 0Z 5Z (v308 ()) (v309 ()) (v277 ()); Shape_spec.most_def 1Z 1Z; Shape_spec.most_def 0Z 1Z; Shape_spec.least_def 2Z 2Z; Shape_spec.least_def 5Z 2Z; Cell_spec.crossings_of_def 0Z 5Z (v307 ()) (v311 ()) (v277 ()); Cell_spec.crossings_of_def 0Z 5Z (v307 ()) (v310 ()) (v277 ()); Cell_spec.crossings_of_def 0Z 5Z (v307 ()) [] (v277 ()); Cell_spec.crossing_def 0Z 5Z (v307 ()) (v309 ()) (v277 ()); Shape_spec.least_def 4Z 2Z; Cell_spec.crossing_def 0Z 5Z (v307 ()) (v308 ()) (v277 ()); Cell_spec.crossings_of_def 0Z 5Z (v306 ()) (v312 ()) (v277 ()); Cell_spec.crossings_of_def 0Z 5Z (v306 ()) (v311 ()) (v277 ()); Cell_spec.crossings_of_def 0Z 5Z (v306 ()) (v310 ()) (v277 ()); Cell_spec.crossings_of_def 0Z 5Z (v306 ()) [] (v277 ()); Cell_spec.crossing_def 0Z 5Z (v306 ()) (v309 ()) (v277 ()); Cell_spec.crossing_def 0Z 5Z (v306 ()) (v308 ()) (v277 ()); Cell_spec.crossing_def 0Z 5Z (v306 ()) (v307 ()) (v277 ()); Shape_spec.most_def 0Z 0Z; Shape_spec.least_def 4Z 4Z; Shape_spec.least_def 5Z 4Z; side_ends_def 0Z 5Z (v313 ()) (v277 ()); side_ends_def 0Z 5Z (v312 ()) (v277 ()); side_ends_def 0Z 5Z (v311 ()) (v277 ()); side_ends_def 0Z 5Z (v310 ()) (v277 ()); side_ends_def 0Z 5Z [] (v277 ()); Cell_spec.inner_def 0Z 5Z 2Z (v277 ()); height_def 2Z 1Z; Cell_spec.inner_def 0Z 5Z 1Z (v292 ()); height_def 1Z 1Z; Cell_spec.inner_def 0Z 5Z 2Z (v293 ()); Cell_spec.inner_def 0Z 5Z 1Z (v302 ()); Cell_spec.inner_def 0Z 5Z 4Z (v303 ()); height_def 4Z 1Z; Cell_spec.inner_def 0Z 5Z 0Z (v304 ()); Cell_spec.inner_def 0Z 5Z 4Z (v304 ()); Cell_spec.inner_def 0Z 5Z 0Z (v305 ()); height_def 0Z 1Z
let (step28 @ total) (u : unit) : {u : unit | all_rows Odd (v313 ()) 5Z 0Z 4Z === (v368 ())} =
  step27 (); all_rows_def Odd (v313 ()) 5Z 0Z 4Z; all_rows_def Odd (v313 ()) 5Z 5Z 4Z
let[@def transparent] v369 (u : unit) : Border_spec.opened = { wall = (v325 ()); from = (v2 ()) }
let[@def transparent] v370 (u : unit) : Border_spec.opened = { wall = (v326 ()); from = (v2 ()) }
let[@def transparent] v371 (u : unit) : Border_spec.opened list = (v370 ()) :: []
let[@def transparent] v372 (u : unit) : Border_spec.opened list = (v369 ()) :: (v371 ())
let[@def transparent] v373 (u : unit) : Cell_spec.side option = Some (v306 ())
let[@def transparent] v374 (u : unit) : Cell_spec.side option = Some (v309 ())
let[@def transparent] v375 (u : unit) : Cell_spec.side option = Some (v308 ())
let[@def transparent] v376 (u : unit) : Cell_spec.side option = Some (v307 ())
let[@def transparent] v377 (u : unit) : Border_spec.piece = Level ((v274 ()), (v309 ()), (v308 ()))
let[@def transparent] v378 (u : unit) : Border_spec.piece list = (v377 ()) :: []
let[@def transparent] v379 (u : unit) : Border_spec.opened = { wall = (v356 ()); from = (v274 ()) }
let[@def transparent] v380 (u : unit) : Border_spec.opened = { wall = (v357 ()); from = (v274 ()) }
let[@def transparent] v381 (u : unit) : Border_spec.opened list = (v380 ()) :: (v371 ())
let[@def transparent] v382 (u : unit) : Border_spec.opened list = (v379 ()) :: (v381 ())
let[@def transparent] v383 (u : unit) : Border_spec.opened list = (v369 ()) :: (v382 ())
let[@def transparent] v384 (u : unit) : Border_spec.piece = Slanted ((v380 ()), (v8 ()))
let[@def transparent] v385 (u : unit) : Border_spec.piece list = (v384 ()) :: []
let[@def transparent] v386 (u : unit) : Border_spec.piece = Slanted ((v379 ()), (v8 ()))
let[@def transparent] v387 (u : unit) : Border_spec.piece list = (v386 ()) :: (v385 ())
let[@def transparent] v388 (u : unit) : Border_spec.piece = Slanted ((v370 ()), (v272 ()))
let[@def transparent] v389 (u : unit) : Border_spec.piece list = (v388 ()) :: []
let[@def transparent] v390 (u : unit) : Border_spec.piece = Slanted ((v369 ()), (v272 ()))
let[@def transparent] v391 (u : unit) : Border_spec.piece list = (v390 ()) :: (v389 ())
let[@def transparent] v392 (u : unit) : Border_spec.piece list = (v384 ()) :: (v391 ())
let[@def transparent] v393 (u : unit) : Border_spec.piece list = (v386 ()) :: (v392 ())
let[@def transparent] v394 (u : unit) : Border_spec.piece list = (v377 ()) :: (v393 ())
let (step29 @ total) (u : unit) : {u : unit | pieces_from (v274 ()) (v372 ()) (v362 ()) === (v394 ())} =
  pieces_from_def (v274 ()) (v372 ()) (v362 ()); meet_at_def (v274 ()) false false None (v372 ()) (v360 ()); goes_on_def (v274 ()) false false None (v369 ()) (v371 ()) (v325 ()) (v359 ()); differ_def false false; one_line_def (v306 ()) (v306 ()); past_def (v306 ()) None (v274 ()); next_below_def (v306 ()) (v371 ()) (v274 ()); is_west_def (v307 ()) (v306 ()) (v274 ()); place_def (v306 ()) (v274 ()); place_def (v307 ()) (v274 ()); next_above_def (v306 ()) (v359 ()) (v274 ()); is_west_def (v309 ()) (v306 ()) (v274 ()); place_def (v309 ()) (v274 ()); meet_at_def (v274 ()) true true (v373 ()) (v371 ()) (v359 ()); goes_on_def (v274 ()) true true (v373 ()) (v370 ()) [] (v356 ()) (v358 ()); differ_def true true; one_line_def (v307 ()) (v309 ()); is_west_def (v307 ()) (v309 ()) (v274 ()); meet_at_def (v274 ()) false true (v374 ()) (v371 ()) (v358 ()); goes_on_def (v274 ()) false true (v374 ()) (v370 ()) [] (v357 ()) (v327 ()); differ_def false true; is_west_def (v307 ()) (v308 ()) (v274 ()); place_def (v308 ()) (v274 ()); meet_at_def (v274 ()) true true (v375 ()) (v371 ()) (v327 ()); goes_on_def (v274 ()) true true (v375 ()) (v370 ()) [] (v326 ()) []; one_line_def (v307 ()) (v307 ()); past_def (v307 ()) (v375 ()) (v274 ()); next_below_def (v307 ()) [] (v274 ()); next_above_def (v307 ()) [] (v274 ()); meet_at_def (v274 ()) false false (v376 ()) [] []; across_def (v274 ()) false true (v374 ()) (v308 ()) []; is_west_def (v308 ()) (v309 ()) (v274 ()); across_def (v274 ()) true true (v373 ()) (v309 ()) (v378 ()); pieces_from_def (v8 ()) (v383 ()) (v332 ()); meet_at_def (v8 ()) false false None (v383 ()) (v328 ()); goes_on_def (v8 ()) false false None (v369 ()) (v382 ()) (v325 ()) (v327 ()); past_def (v306 ()) None (v8 ()); next_below_def (v306 ()) (v382 ()) (v8 ()); is_west_def (v309 ()) (v306 ()) (v8 ()); place_def (v306 ()) (v8 ()); place_def (v309 ()) (v8 ()); next_above_def (v306 ()) (v327 ()) (v8 ()); is_west_def (v307 ()) (v306 ()) (v8 ()); place_def (v307 ()) (v8 ()); meet_at_def (v8 ()) true true (v373 ()) (v382 ()) (v327 ()); goes_on_def (v8 ()) true true (v373 ()) (v379 ()) (v381 ()) (v326 ()) []; one_line_def (v309 ()) (v307 ()); is_west_def (v309 ()) (v307 ()) (v8 ()); meet_at_def (v8 ()) true false (v374 ()) (v381 ()) (v327 ()); goes_on_def (v8 ()) true false (v374 ()) (v380 ()) (v371 ()) (v326 ()) []; differ_def true false; is_west_def (v308 ()) (v307 ()) (v8 ()); place_def (v308 ()) (v8 ()); meet_at_def (v8 ()) true true (v375 ()) (v371 ()) (v327 ()); goes_on_def (v8 ()) true true (v375 ()) (v370 ()) [] (v326 ()) []; past_def (v307 ()) (v375 ()) (v8 ()); is_west_def (v307 ()) (v308 ()) (v8 ()); next_below_def (v307 ()) [] (v8 ()); next_above_def (v307 ()) [] (v8 ()); meet_at_def (v8 ()) false false (v376 ()) [] []; across_def (v8 ()) true false (v374 ()) (v308 ()) (v385 ()); is_west_def (v308 ()) (v309 ()) (v8 ()); across_def (v8 ()) true true (v373 ()) (v309 ()) (v387 ()); pieces_from_def (v272 ()) (v372 ()) (v331 ()); meet_at_def (v272 ()) false false None (v372 ()) []; meet_at_def (v272 ()) false true (v373 ()) (v371 ()) []; meet_at_def (v272 ()) false false (v376 ()) [] []; across_def (v272 ()) false true (v373 ()) (v307 ()) (v389 ()); is_west_def (v307 ()) (v306 ()) (v272 ()); place_def (v306 ()) (v272 ()); place_def (v307 ()) (v272 ()); across_def (v272 ()) false false None (v306 ()) (v391 ()); pieces_from_def (v276 ()) [] []; meet_at_def (v276 ()) false false None [] []; pieces_and_def (v391 ()) []; pieces_and_def (v389 ()) []; pieces_and_def [] []; pieces_and_def (v387 ()) (v391 ()); pieces_and_def (v385 ()) (v391 ()); pieces_and_def [] (v391 ()); pieces_and_def (v378 ()) (v393 ()); pieces_and_def [] (v393 ())
let[@def transparent] v395 (u : unit) : Border_spec.piece = Level ((v2 ()), (v307 ()), (v306 ()))
let[@def transparent] v396 (u : unit) : Border_spec.piece list = (v395 ()) :: []
let[@def transparent] v397 (u : unit) : Border_spec.piece list = (v395 ()) :: (v394 ())
let (step30 @ total) (u : unit) : {u : unit | pieces_from (v2 ()) [] (v368 ()) === (v397 ())} =
  step29 (); pieces_from_def (v2 ()) [] (v368 ()); meet_at_def (v2 ()) false false None [] (v328 ()); meet_at_def (v2 ()) true false (v373 ()) [] (v327 ()); meet_at_def (v2 ()) false false (v376 ()) [] []; across_def (v2 ()) true false (v373 ()) (v307 ()) []; differ_def true false; is_west_def (v307 ()) (v306 ()) (v2 ()); place_def (v306 ()) (v2 ()); place_def (v307 ()) (v2 ()); across_def (v2 ()) false false None (v306 ()) (v396 ()); pieces_and_def (v396 ()) (v394 ()); pieces_and_def [] (v394 ())
let[@def transparent] v398 (u : unit) : Shape_spec.corner = { x = 0Z; y = 0Z }
let[@def transparent] v399 (u : unit) : Shape_spec.corner = { x = 4Z; y = 0Z }
let[@def transparent] v400 (u : unit) : Shape_spec.corner = { x = 0Z; y = 4Z }
let[@def transparent] v401 (u : unit) : Shape_spec.corner list = (v400 ()) :: []
let[@def transparent] v402 (u : unit) : Shape_spec.corner list = (v399 ()) :: (v401 ())
let[@def transparent] v403 (u : unit) : Shape_spec.corner list = (v398 ()) :: (v402 ())
let[@def transparent] v404 (u : unit) : Shape_spec.corner = { x = 1Z; y = 1Z }
let[@def transparent] v405 (u : unit) : Shape_spec.corner = { x = 1Z; y = 2Z }
let[@def transparent] v406 (u : unit) : Shape_spec.corner = { x = 2Z; y = 1Z }
let[@def transparent] v407 (u : unit) : Shape_spec.corner list = (v406 ()) :: []
let[@def transparent] v408 (u : unit) : Shape_spec.corner list = (v405 ()) :: (v407 ())
let[@def transparent] v409 (u : unit) : Shape_spec.corner list = (v404 ()) :: (v408 ())
let[@def transparent] v410 (u : unit) : Shape_spec.corner list list = (v409 ()) :: []
let[@def transparent] v411 (u : unit) : Shape_spec.corner list list = (v403 ()) :: (v410 ())
let[@def transparent] v412 (u : unit) : Shape_spec.corner list list list = (v411 ()) :: []
let[@def transparent] v413 (u : unit) : Shape_spec.edge = { a = (v404 ()); b = (v405 ()) }
let[@def transparent] v414 (u : unit) : Shape_spec.edge = { a = (v405 ()); b = (v406 ()) }
let[@def transparent] v415 (u : unit) : Shape_spec.edge = { a = (v406 ()); b = (v404 ()) }
let[@def transparent] v416 (u : unit) : Shape_spec.edge list = (v415 ()) :: []
let[@def transparent] v417 (u : unit) : Shape_spec.edge list = (v414 ()) :: (v416 ())
let[@def transparent] v418 (u : unit) : Shape_spec.edge list = (v413 ()) :: (v417 ())
let[@def transparent] v419 (u : unit) : Shape_spec.edge = { a = (v398 ()); b = (v399 ()) }
let[@def transparent] v420 (u : unit) : Shape_spec.edge = { a = (v399 ()); b = (v400 ()) }
let[@def transparent] v421 (u : unit) : Shape_spec.edge = { a = (v400 ()); b = (v398 ()) }
let[@def transparent] v422 (u : unit) : Shape_spec.edge list = (v421 ()) :: []
let[@def transparent] v423 (u : unit) : Shape_spec.edge list = (v420 ()) :: (v422 ())
let[@def transparent] v424 (u : unit) : Shape_spec.edge list = (v419 ()) :: (v423 ())
let (step31 @ total) (u : unit) : {u : unit | border Odd (v412 ()) === (v397 ())} =
  step28 (); step30 (); border_def Odd (v412 ()); outline_sides_def 0Z 1Z (v412 ()) []; outline_sides_def 1Z 1Z [] []; part_sides_def 0Z 0Z (v411 ()) []; part_sides_def 0Z 1Z (v410 ()) []; part_sides_def 0Z 2Z [] []; Shape_spec.ring_edges_def (v409 ()); path_def (v404 ()) (v404 ()) (v408 ()); path_def (v404 ()) (v405 ()) (v407 ()); path_def (v404 ()) (v406 ()) []; direction_def (v409 ()); circling_def (v418 ()); circling_def (v417 ()); circling_def (v416 ()); circling_def []; sides_of_def 0Z 1Z 1Z (v418 ()) []; sides_of_def 0Z 1Z 1Z (v417 ()) []; sides_of_def 0Z 1Z 1Z (v416 ()) []; sides_of_def 0Z 1Z 1Z [] []; upright_def 0Z 1Z 1Z (-1Z) (v406 ()) (v405 ()); upright_def 0Z 1Z 1Z 1Z (v404 ()) (v405 ()); Shape_spec.ring_edges_def (v403 ()); path_def (v398 ()) (v398 ()) (v402 ()); path_def (v398 ()) (v399 ()) (v401 ()); path_def (v398 ()) (v400 ()) []; direction_def (v403 ()); circling_def (v424 ()); circling_def (v423 ()); circling_def (v422 ()); sides_of_def 0Z 0Z 1Z (v424 ()) (v311 ()); sides_of_def 0Z 0Z 1Z (v423 ()) (v311 ()); sides_of_def 0Z 0Z 1Z (v422 ()) (v311 ()); sides_of_def 0Z 0Z 1Z [] (v311 ()); upright_def 0Z 0Z 1Z (-1Z) (v398 ()) (v400 ()); upright_def 0Z 0Z 1Z 1Z (v399 ()) (v400 ()); lowest_def 0Z (v312 ()); lowest_def 0Z (v311 ()); lowest_def 0Z (v310 ()); lowest_def 0Z []; Shape_spec.least_def 1Z 0Z; Shape_spec.least_def 0Z 0Z; highest_def 4Z (v312 ()); highest_def 4Z (v311 ()); highest_def 4Z (v310 ()); highest_def 4Z []; Shape_spec.most_def 2Z 4Z; Shape_spec.most_def 4Z 4Z; passing_def 0Z 4Z (v313 ()); passing_def 0Z 4Z (v312 ()); passing_def 0Z 4Z (v311 ()); passing_def 0Z 4Z (v310 ()); passing_def 0Z 4Z []; strip_height_def (v313 ()) 0Z 4Z; count_def (v313 ()); count_def (v312 ()); count_def (v311 ()); count_def (v310 ()); count_def []; Shape_spec.least_def 0Z 1000Z; height_def 0Z 1Z; nowhere_def ()
let[@def transparent] v425 (u : unit) : Area_spec.fraction = { Area_spec.n = 4Z; Area_spec.d = 1Z }
let[@def transparent] v426 (u : unit) : Edge_spec.point = { px = (v425 ()); py = (v18 ()) }
let[@def transparent] v427 (u : unit) : Edge_spec.arrow = { from_ = (v22 ()); to_ = (v426 ()) }
let[@def transparent] v428 (u : unit) : Part_spec.laid_piece = { piece = (v395 ()); arrow = (v427 ()) }
let[@def transparent] v429 (u : unit) : Area_spec.fraction = { Area_spec.n = 1Z; Area_spec.d = 1Z }
let[@def transparent] v430 (u : unit) : Edge_spec.point = { px = (v20 ()); py = (v429 ()) }
let[@def transparent] v431 (u : unit) : Edge_spec.point = { px = (v429 ()); py = (v429 ()) }
let[@def transparent] v432 (u : unit) : Edge_spec.arrow = { from_ = (v430 ()); to_ = (v431 ()) }
let[@def transparent] v433 (u : unit) : Part_spec.laid_piece = { piece = (v377 ()); arrow = (v432 ()) }
let[@def transparent] v434 (u : unit) : Part_spec.laid_piece list = (v433 ()) :: []
let[@def transparent] v435 (u : unit) : Part_spec.laid_piece list = (v428 ()) :: (v434 ())
let[@def transparent] v436 (u : unit) : Edge_spec.point = { px = (v429 ()); py = (v20 ()) }
let[@def transparent] v437 (u : unit) : Edge_spec.arrow = { from_ = (v431 ()); to_ = (v436 ()) }
let[@def transparent] v438 (u : unit) : Part_spec.laid_piece = { piece = (v384 ()); arrow = (v437 ()) }
let[@def transparent] v439 (u : unit) : Edge_spec.arrow = { from_ = (v436 ()); to_ = (v430 ()) }
let[@def transparent] v440 (u : unit) : Part_spec.laid_piece = { piece = (v386 ()); arrow = (v439 ()) }
let[@def transparent] v441 (u : unit) : Part_spec.laid_piece list = (v440 ()) :: []
let[@def transparent] v442 (u : unit) : Part_spec.laid_piece list = (v438 ()) :: (v441 ())
let[@def transparent] v443 (u : unit) : Edge_spec.point = { px = (v18 ()); py = (v425 ()) }
let[@def transparent] v444 (u : unit) : Edge_spec.arrow = { from_ = (v426 ()); to_ = (v443 ()) }
let[@def transparent] v445 (u : unit) : Part_spec.laid_piece = { piece = (v390 ()); arrow = (v444 ()) }
let[@def transparent] v446 (u : unit) : Edge_spec.arrow = { from_ = (v443 ()); to_ = (v22 ()) }
let[@def transparent] v447 (u : unit) : Part_spec.laid_piece = { piece = (v388 ()); arrow = (v446 ()) }
let[@def transparent] v448 (u : unit) : Part_spec.laid_piece list = (v447 ()) :: []
let[@def transparent] v449 (u : unit) : Part_spec.laid_piece list = (v445 ()) :: (v448 ())
let[@def transparent] v450 (u : unit) : Part_spec.laid_piece list list = (v449 ()) :: []
let[@def transparent] v451 (u : unit) : Part_spec.laid_piece list list = (v442 ()) :: (v450 ())
let[@def transparent] v452 (u : unit) : Part_spec.laid_piece list list = (v435 ()) :: (v451 ())
let[@def transparent] v453 (u : unit) : Part_spec.laid_piece list = (v433 ()) :: (v441 ())
let[@def transparent] v454 (u : unit) : Part_spec.laid_piece list = (v438 ()) :: (v453 ())
let[@def transparent] v455 (u : unit) : Part_spec.laid_piece list = (v428 ()) :: (v454 ())
let[@def transparent] v456 (u : unit) : Part_spec.laid_piece list list = (v455 ()) :: (v450 ())
let[@def transparent] v457 (u : unit) : Part_spec.laid_piece list = (v440 ()) :: (v448 ())
let[@def transparent] v458 (u : unit) : Part_spec.laid_piece list = (v433 ()) :: (v457 ())
let[@def transparent] v459 (u : unit) : Part_spec.laid_piece list = (v438 ()) :: (v458 ())
let[@def transparent] v460 (u : unit) : Part_spec.laid_piece list = (v445 ()) :: (v459 ())
let[@def transparent] v461 (u : unit) : Part_spec.laid_piece list = (v428 ()) :: (v460 ())
let (step32 @ total) (u : unit) : {u : unit | lay_in 31Z (v452 ()) === (v461 ())} =
  lay_in_def 31Z (v452 ()); lay_two_def (v452 ()); lay_two_def (v450 ()); lay_def (v435 ()) (v442 ()); not_after_def (v427 ()) (v437 ()); is_less_def (v18 ()) (v429 ()); lay_def (v434 ()) (v442 ()); not_after_def (v432 ()) (v437 ()); is_less_def (v429 ()) (v429 ()); is_less_def (v20 ()) (v429 ()); is_less_def (v429 ()) (v20 ()); lay_def (v434 ()) (v441 ()); not_after_def (v432 ()) (v439 ()); lay_def [] (v441 ()); lay_in_def 30Z (v456 ()); lay_two_def (v456 ()); lay_two_def []; lay_def (v455 ()) (v449 ()); not_after_def (v427 ()) (v444 ()); is_less_def (v18 ()) (v18 ()); is_less_def (v18 ()) (v425 ()); lay_def (v454 ()) (v449 ()); not_after_def (v437 ()) (v444 ()); is_less_def (v429 ()) (v18 ()); lay_def (v454 ()) (v448 ()); not_after_def (v437 ()) (v446 ()); is_less_def (v429 ()) (v425 ()); lay_def (v453 ()) (v448 ()); not_after_def (v432 ()) (v446 ()); lay_def (v441 ()) (v448 ()); not_after_def (v439 ()) (v446 ()); is_less_def (v20 ()) (v425 ()); lay_def [] (v448 ()); laid_one 29Z (v461 ())
let[@def transparent] v462 (u : unit) : Part_spec.laid_piece list = (v428 ()) :: []
let[@def transparent] v463 (u : unit) : Part_spec.laid_piece list = (v438 ()) :: []
let[@def transparent] v464 (u : unit) : Part_spec.laid_piece list = (v445 ()) :: []
let[@def transparent] v465 (u : unit) : Part_spec.laid_piece list list = (v448 ()) :: []
let[@def transparent] v466 (u : unit) : Part_spec.laid_piece list list = (v464 ()) :: (v465 ())
let[@def transparent] v467 (u : unit) : Part_spec.laid_piece list list = (v463 ()) :: (v466 ())
let[@def transparent] v468 (u : unit) : Part_spec.laid_piece list list = (v441 ()) :: (v467 ())
let[@def transparent] v469 (u : unit) : Part_spec.laid_piece list list = (v434 ()) :: (v468 ())
let[@def transparent] v470 (u : unit) : Part_spec.laid_piece list list = (v462 ()) :: (v469 ())
let (step33 @ total) (u : unit) : {u : unit | lay_in 32Z (v470 ()) === (v461 ())} =
  step32 (); lay_in_def 32Z (v470 ()); lay_two_def (v470 ()); lay_two_def (v468 ()); lay_two_def (v466 ()); lay_two_def []; lay_def (v464 ()) (v448 ()); not_after_def (v444 ()) (v446 ()); is_less_def (v18 ()) (v425 ()); lay_def [] (v448 ()); lay_def (v441 ()) (v463 ()); not_after_def (v439 ()) (v437 ()); is_less_def (v20 ()) (v429 ()); is_less_def (v429 ()) (v20 ()); lay_def (v441 ()) []; lay_def (v462 ()) (v434 ()); not_after_def (v427 ()) (v432 ()); is_less_def (v18 ()) (v429 ()); lay_def [] (v434 ())
let[@def transparent] v471 (u : unit) : Area_spec.fraction = { Area_spec.n = 0Z; Area_spec.d = 4Z }
let[@def transparent] v472 (u : unit) : Area_spec.fraction = { Area_spec.n = 16Z; Area_spec.d = 4Z }
let[@def transparent] v473 (u : unit) : Border_spec.piece list = (v386 ()) :: (v389 ())
let[@def transparent] v474 (u : unit) : Border_spec.piece list = (v377 ()) :: (v473 ())
let[@def transparent] v475 (u : unit) : Border_spec.piece list = (v384 ()) :: (v474 ())
let[@def transparent] v476 (u : unit) : Border_spec.piece list = (v390 ()) :: (v475 ())
let[@def transparent] v477 (u : unit) : Border_spec.piece list = (v395 ()) :: (v476 ())
let (step34 @ total) (u : unit) : {u : unit | pieces_in_order (v397 ()) === (v477 ())} =
  step33 (); pieces_in_order_def (v397 ()); with_arrows_def (v397 ()); with_arrows_def (v394 ()); with_arrows_def (v393 ()); with_arrows_def (v392 ()); with_arrows_def (v391 ()); with_arrows_def (v389 ()); with_arrows_def []; arrow_of_def (v388 ()); point_of_def (v307 ()) (v2 ()); Area_spec.reduced_def (v18 ()); Area_spec.divisor_def 0Z 1Z; Area_spec.divisor_def 1Z 0Z; place_def (v307 ()) (v2 ()); Area_spec.reduced_def (v471 ()); Area_spec.divisor_def 0Z 4Z; Area_spec.divisor_def 4Z 0Z; point_of_def (v307 ()) (v272 ()); Area_spec.reduced_def (v425 ()); Area_spec.divisor_def 4Z 1Z; place_def (v307 ()) (v272 ()); arrow_of_def (v390 ()); point_of_def (v306 ()) (v2 ()); place_def (v306 ()) (v2 ()); Area_spec.reduced_def (v472 ()); Area_spec.divisor_def 16Z 4Z; point_of_def (v306 ()) (v272 ()); place_def (v306 ()) (v272 ()); arrow_of_def (v384 ()); point_of_def (v308 ()) (v274 ()); Area_spec.reduced_def (v429 ()); Area_spec.divisor_def 1Z 1Z; place_def (v308 ()) (v274 ()); point_of_def (v308 ()) (v8 ()); Area_spec.reduced_def (v20 ()); Area_spec.divisor_def 2Z 1Z; place_def (v308 ()) (v8 ()); arrow_of_def (v386 ()); point_of_def (v309 ()) (v274 ()); place_def (v309 ()) (v274 ()); point_of_def (v309 ()) (v8 ()); place_def (v309 ()) (v8 ()); arrow_of_def (v377 ()); arrow_of_def (v395 ()); pieces_only_def (v461 ()); pieces_only_def (v460 ()); pieces_only_def (v459 ()); pieces_only_def (v458 ()); pieces_only_def (v457 ()); pieces_only_def (v448 ()); pieces_only_def []
let[@def transparent] v478 (u : unit) : Part_walk.bend = { spot = (v426 ()); dx = (-4Z); dy = 4Z; out = true; edge = 2Z }
let[@def transparent] v479 (u : unit) : Part_walk.bend = { spot = (v426 ()); dx = (-1Z); dy = 0Z; out = false; edge = 1Z }
let[@def transparent] v480 (u : unit) : Part_walk.bend = { spot = (v431 ()); dx = 1Z; dy = 0Z; out = false; edge = 4Z }
let[@def transparent] v481 (u : unit) : Part_walk.bend = { spot = (v431 ()); dx = 0Z; dy = 1Z; out = true; edge = 3Z }
let[@def transparent] v482 (u : unit) : Part_walk.bend = { spot = (v430 ()); dx = (-1Z); dy = 0Z; out = true; edge = 4Z }
let[@def transparent] v483 (u : unit) : Part_walk.bend = { spot = (v436 ()); dx = 0Z; dy = (-1Z); out = false; edge = 3Z }
let[@def transparent] v484 (u : unit) : Part_walk.bend = { spot = (v443 ()); dx = 4Z; dy = (-4Z); out = false; edge = 2Z }
let[@def transparent] v485 (u : unit) : Part_walk.bend list = (v484 ()) :: []
let[@def transparent] v486 (u : unit) : Part_walk.bend list = (v483 ()) :: (v485 ())
let[@def transparent] v487 (u : unit) : Part_walk.bend list = (v482 ()) :: (v486 ())
let[@def transparent] v488 (u : unit) : Part_walk.bend list = (v481 ()) :: (v487 ())
let[@def transparent] v489 (u : unit) : Part_walk.bend list = (v480 ()) :: (v488 ())
let[@def transparent] v490 (u : unit) : Part_walk.bend list = (v479 ()) :: (v489 ())
let[@def transparent] v491 (u : unit) : Part_walk.bend list = (v478 ()) :: (v490 ())
let[@def transparent] v492 (u : unit) : Part_walk.bend list = (v52 ()) :: (v491 ())
let[@def transparent] v493 (u : unit) : Part_walk.bend = { spot = (v22 ()); dx = 0Z; dy = 4Z; out = false; edge = 6Z }
let[@def transparent] v494 (u : unit) : Part_walk.bend = { spot = (v430 ()); dx = (-1Z); dy = 1Z; out = false; edge = 5Z }
let[@def transparent] v495 (u : unit) : Part_walk.bend = { spot = (v436 ()); dx = 1Z; dy = (-1Z); out = true; edge = 5Z }
let[@def transparent] v496 (u : unit) : Part_walk.bend = { spot = (v443 ()); dx = 0Z; dy = (-4Z); out = true; edge = 6Z }
let[@def transparent] v497 (u : unit) : Part_walk.bend list = (v496 ()) :: []
let[@def transparent] v498 (u : unit) : Part_walk.bend list = (v495 ()) :: (v497 ())
let[@def transparent] v499 (u : unit) : Part_walk.bend list = (v494 ()) :: (v498 ())
let[@def transparent] v500 (u : unit) : Part_walk.bend list = (v493 ()) :: (v499 ())
let[@def transparent] v501 (u : unit) : Part_walk.bend list list = (v500 ()) :: []
let[@def transparent] v502 (u : unit) : Part_walk.bend list list = (v492 ()) :: (v501 ())
let[@def transparent] v503 (u : unit) : Part_walk.bend list = (v496 ()) :: (v485 ())
let[@def transparent] v504 (u : unit) : Part_walk.bend list = (v495 ()) :: (v503 ())
let[@def transparent] v505 (u : unit) : Part_walk.bend list = (v483 ()) :: (v504 ())
let[@def transparent] v506 (u : unit) : Part_walk.bend list = (v482 ()) :: (v505 ())
let[@def transparent] v507 (u : unit) : Part_walk.bend list = (v494 ()) :: (v506 ())
let[@def transparent] v508 (u : unit) : Part_walk.bend list = (v481 ()) :: (v507 ())
let[@def transparent] v509 (u : unit) : Part_walk.bend list = (v480 ()) :: (v508 ())
let[@def transparent] v510 (u : unit) : Part_walk.bend list = (v479 ()) :: (v509 ())
let[@def transparent] v511 (u : unit) : Part_walk.bend list = (v478 ()) :: (v510 ())
let[@def transparent] v512 (u : unit) : Part_walk.bend list = (v493 ()) :: (v511 ())
let[@def transparent] v513 (u : unit) : Part_walk.bend list = (v52 ()) :: (v512 ())
let (step35 @ total) (u : unit) : {u : unit | weave_in 29Z (v502 ()) === (v513 ())} =
  weave_in_def 29Z (v502 ()); weave_two_def (v502 ()); weave_two_def []; weave_def (v492 ()) (v500 ()); bend_first_def (v52 ()) (v493 ()); is_less_def (v18 ()) (v18 ()); upper_def (v52 ()); upper_def (v493 ()); weave_def (v491 ()) (v500 ()); bend_first_def (v478 ()) (v493 ()); is_less_def (v425 ()) (v18 ()); is_less_def (v18 ()) (v425 ()); weave_def (v491 ()) (v499 ()); bend_first_def (v478 ()) (v494 ()); is_less_def (v18 ()) (v429 ()); weave_def (v490 ()) (v499 ()); bend_first_def (v479 ()) (v494 ()); weave_def (v489 ()) (v499 ()); bend_first_def (v480 ()) (v494 ()); is_less_def (v429 ()) (v429 ()); is_less_def (v429 ()) (v20 ()); weave_def (v488 ()) (v499 ()); bend_first_def (v481 ()) (v494 ()); weave_def (v487 ()) (v499 ()); bend_first_def (v482 ()) (v494 ()); is_less_def (v20 ()) (v20 ()); upper_def (v482 ()); upper_def (v494 ()); weave_def (v487 ()) (v498 ()); bend_first_def (v482 ()) (v495 ()); weave_def (v486 ()) (v498 ()); bend_first_def (v483 ()) (v495 ()); upper_def (v483 ()); upper_def (v495 ()); weave_def (v485 ()) (v498 ()); bend_first_def (v484 ()) (v495 ()); is_less_def (v425 ()) (v20 ()); is_less_def (v20 ()) (v425 ()); weave_def (v485 ()) (v497 ()); bend_first_def (v484 ()) (v496 ()); is_less_def (v425 ()) (v425 ()); upper_def (v484 ()); upper_def (v496 ()); weave_def (v485 ()) []; woven_one 28Z (v513 ())
let[@def transparent] v514 (u : unit) : Part_walk.bend list = (v479 ()) :: (v485 ())
let[@def transparent] v515 (u : unit) : Part_walk.bend list = (v478 ()) :: (v514 ())
let[@def transparent] v516 (u : unit) : Part_walk.bend list = (v52 ()) :: (v515 ())
let[@def transparent] v517 (u : unit) : Part_walk.bend list = (v483 ()) :: []
let[@def transparent] v518 (u : unit) : Part_walk.bend list = (v482 ()) :: (v517 ())
let[@def transparent] v519 (u : unit) : Part_walk.bend list = (v481 ()) :: (v518 ())
let[@def transparent] v520 (u : unit) : Part_walk.bend list = (v480 ()) :: (v519 ())
let[@def transparent] v521 (u : unit) : Part_walk.bend list list = (v520 ()) :: (v501 ())
let[@def transparent] v522 (u : unit) : Part_walk.bend list list = (v516 ()) :: (v521 ())
let (step36 @ total) (u : unit) : {u : unit | weave_in 30Z (v522 ()) === (v513 ())} =
  step35 (); weave_in_def 30Z (v522 ()); weave_two_def (v522 ()); weave_two_def (v501 ()); weave_def (v516 ()) (v520 ()); bend_first_def (v52 ()) (v480 ()); is_less_def (v18 ()) (v429 ()); weave_def (v515 ()) (v520 ()); bend_first_def (v478 ()) (v480 ()); weave_def (v514 ()) (v520 ()); bend_first_def (v479 ()) (v480 ()); weave_def (v485 ()) (v520 ()); bend_first_def (v484 ()) (v480 ()); is_less_def (v425 ()) (v429 ()); is_less_def (v429 ()) (v425 ()); weave_def (v485 ()) (v519 ()); bend_first_def (v484 ()) (v481 ()); weave_def (v485 ()) (v518 ()); bend_first_def (v484 ()) (v482 ()); weave_def (v485 ()) (v517 ()); bend_first_def (v484 ()) (v483 ()); is_less_def (v425 ()) (v20 ()); is_less_def (v20 ()) (v425 ()); weave_def (v485 ()) []
let[@def transparent] v523 (u : unit) : Part_walk.bend list = (v479 ()) :: []
let[@def transparent] v524 (u : unit) : Part_walk.bend list = (v52 ()) :: (v523 ())
let[@def transparent] v525 (u : unit) : Part_walk.bend list = (v478 ()) :: (v485 ())
let[@def transparent] v526 (u : unit) : Part_walk.bend list = (v481 ()) :: (v517 ())
let[@def transparent] v527 (u : unit) : Part_walk.bend list = (v482 ()) :: []
let[@def transparent] v528 (u : unit) : Part_walk.bend list = (v480 ()) :: (v527 ())
let[@def transparent] v529 (u : unit) : Part_walk.bend list = (v495 ()) :: []
let[@def transparent] v530 (u : unit) : Part_walk.bend list = (v494 ()) :: (v529 ())
let[@def transparent] v531 (u : unit) : Part_walk.bend list = (v493 ()) :: (v497 ())
let[@def transparent] v532 (u : unit) : Part_walk.bend list list = (v531 ()) :: []
let[@def transparent] v533 (u : unit) : Part_walk.bend list list = (v530 ()) :: (v532 ())
let[@def transparent] v534 (u : unit) : Part_walk.bend list list = (v528 ()) :: (v533 ())
let[@def transparent] v535 (u : unit) : Part_walk.bend list list = (v526 ()) :: (v534 ())
let[@def transparent] v536 (u : unit) : Part_walk.bend list list = (v525 ()) :: (v535 ())
let[@def transparent] v537 (u : unit) : Part_walk.bend list list = (v524 ()) :: (v536 ())
let (step37 @ total) (u : unit) : {u : unit | weave_in 31Z (v537 ()) === (v513 ())} =
  step36 (); weave_in_def 31Z (v537 ()); weave_two_def (v537 ()); weave_two_def (v535 ()); weave_two_def (v533 ()); weave_two_def []; weave_def (v530 ()) (v531 ()); bend_first_def (v494 ()) (v493 ()); is_less_def (v429 ()) (v18 ()); is_less_def (v18 ()) (v429 ()); weave_def (v530 ()) (v497 ()); bend_first_def (v494 ()) (v496 ()); is_less_def (v429 ()) (v425 ()); weave_def (v529 ()) (v497 ()); bend_first_def (v495 ()) (v496 ()); is_less_def (v20 ()) (v425 ()); weave_def [] (v497 ()); weave_def (v526 ()) (v528 ()); bend_first_def (v481 ()) (v480 ()); is_less_def (v429 ()) (v429 ()); upper_def (v481 ()); upper_def (v480 ()); weave_def (v526 ()) (v527 ()); bend_first_def (v481 ()) (v482 ()); is_less_def (v429 ()) (v20 ()); weave_def (v517 ()) (v527 ()); bend_first_def (v483 ()) (v482 ()); is_less_def (v20 ()) (v429 ()); weave_def (v517 ()) []; weave_def (v524 ()) (v525 ()); bend_first_def (v52 ()) (v478 ()); is_less_def (v18 ()) (v18 ()); is_less_def (v18 ()) (v425 ()); weave_def (v523 ()) (v525 ()); bend_first_def (v479 ()) (v478 ()); is_less_def (v425 ()) (v425 ()); upper_def (v479 ()); upper_def (v478 ()); weave_def (v523 ()) (v485 ()); bend_first_def (v479 ()) (v484 ()); weave_def [] (v485 ())
let[@def transparent] v538 (u : unit) : Part_walk.bend list = (v478 ()) :: []
let[@def transparent] v539 (u : unit) : Part_walk.bend list = (v481 ()) :: []
let[@def transparent] v540 (u : unit) : Part_walk.bend list = (v480 ()) :: []
let[@def transparent] v541 (u : unit) : Part_walk.bend list = (v494 ()) :: []
let[@def transparent] v542 (u : unit) : Part_walk.bend list = (v493 ()) :: []
let[@def transparent] v543 (u : unit) : Part_walk.bend list list = (v542 ()) :: []
let[@def transparent] v544 (u : unit) : Part_walk.bend list list = (v497 ()) :: (v543 ())
let[@def transparent] v545 (u : unit) : Part_walk.bend list list = (v541 ()) :: (v544 ())
let[@def transparent] v546 (u : unit) : Part_walk.bend list list = (v529 ()) :: (v545 ())
let[@def transparent] v547 (u : unit) : Part_walk.bend list list = (v540 ()) :: (v546 ())
let[@def transparent] v548 (u : unit) : Part_walk.bend list list = (v527 ()) :: (v547 ())
let[@def transparent] v549 (u : unit) : Part_walk.bend list list = (v517 ()) :: (v548 ())
let[@def transparent] v550 (u : unit) : Part_walk.bend list list = (v539 ()) :: (v549 ())
let[@def transparent] v551 (u : unit) : Part_walk.bend list list = (v485 ()) :: (v550 ())
let[@def transparent] v552 (u : unit) : Part_walk.bend list list = (v538 ()) :: (v551 ())
let[@def transparent] v553 (u : unit) : Part_walk.bend list list = (v523 ()) :: (v552 ())
let[@def transparent] v554 (u : unit) : Part_walk.bend list list = (v87 ()) :: (v553 ())
let (step38 @ total) (u : unit) : {u : unit | weave_in 32Z (v554 ()) === (v513 ())} =
  step37 (); weave_in_def 32Z (v554 ()); weave_two_def (v554 ()); weave_two_def (v552 ()); weave_two_def (v550 ()); weave_two_def (v548 ()); weave_two_def (v546 ()); weave_two_def (v544 ()); weave_two_def []; weave_def (v497 ()) (v542 ()); bend_first_def (v496 ()) (v493 ()); is_less_def (v425 ()) (v18 ()); is_less_def (v18 ()) (v425 ()); weave_def (v497 ()) []; weave_def (v529 ()) (v541 ()); bend_first_def (v495 ()) (v494 ()); is_less_def (v20 ()) (v429 ()); is_less_def (v429 ()) (v20 ()); weave_def (v529 ()) []; weave_def (v527 ()) (v540 ()); bend_first_def (v482 ()) (v480 ()); is_less_def (v429 ()) (v429 ()); weave_def (v527 ()) []; weave_def (v539 ()) (v517 ()); bend_first_def (v481 ()) (v483 ()); weave_def [] (v517 ()); weave_def (v538 ()) (v485 ()); bend_first_def (v478 ()) (v484 ()); weave_def [] (v485 ()); weave_def (v87 ()) (v523 ()); bend_first_def (v52 ()) (v479 ()); is_less_def (v18 ()) (v18 ()); weave_def [] (v523 ())
let[@def transparent] v555 (u : unit) : t Part_walk.table = Fork ((v151 ()), None, (Bare : t Part_walk.table))
let[@def transparent] v556 (u : unit) : Part_walk.joints = { next = (v555 ()); corner = (v149 ()); number = 2Z; last_out = None; waiting = None }
let[@def transparent] v557 (u : unit) : Part_walk.joints = { next = (v555 ()); corner = (v155 ()); number = 2Z; last_out = (Some 2Z); waiting = None }
let[@def transparent] v558 (u : unit) : t Part_walk.table = Fork ((v151 ()), (Some 2Z), (Bare : t Part_walk.table))
let[@def transparent] v559 (u : unit) : Part_walk.joints = { next = (v558 ()); corner = (v155 ()); number = 2Z; last_out = (Some 2Z); waiting = None }
let[@def transparent] v560 (u : unit) : Part_walk.joints = { next = (v558 ()); corner = (v155 ()); number = 3Z; last_out = None; waiting = None }
let[@def transparent] v561 (u : unit) : Part_walk.joints = { next = (v558 ()); corner = (v155 ()); number = 3Z; last_out = None; waiting = (Some 4Z) }
let[@def transparent] v562 (u : unit) : Part_walk.joints = { next = (v558 ()); corner = (v161 ()); number = 3Z; last_out = (Some 3Z); waiting = (Some 4Z) }
let[@def transparent] v563 (u : unit) : t Part_walk.table = Fork ((v103 ()), None, (v149 ()))
let[@def transparent] v564 (u : unit) : t Part_walk.table = Fork ((v563 ()), (Some 2Z), (Bare : t Part_walk.table))
let[@def transparent] v565 (u : unit) : Part_walk.joints = { next = (v564 ()); corner = (v161 ()); number = 4Z; last_out = None; waiting = None }
let[@def transparent] v566 (u : unit) : Part_walk.joints = { next = (v564 ()); corner = (v161 ()); number = 4Z; last_out = None; waiting = (Some 5Z) }
let[@def transparent] v567 (u : unit) : Part_walk.joints = { next = (v564 ()); corner = (v104 ()); number = 4Z; last_out = (Some 4Z); waiting = (Some 5Z) }
let[@def transparent] v568 (u : unit) : t Part_walk.table = Fork ((v101 ()), None, (Bare : t Part_walk.table))
let[@def transparent] v569 (u : unit) : t Part_walk.table = Fork ((v563 ()), (Some 2Z), (v568 ()))
let[@def transparent] v570 (u : unit) : Part_walk.joints = { next = (v569 ()); corner = (v104 ()); number = 5Z; last_out = None; waiting = None }
let[@def transparent] v571 (u : unit) : Part_walk.joints = { next = (v569 ()); corner = (v104 ()); number = 5Z; last_out = None; waiting = (Some 3Z) }
let[@def transparent] v572 (u : unit) : t Part_walk.table = Fork ((Bare : t Part_walk.table), (Some 5Z), (Bare : t Part_walk.table))
let[@def transparent] v573 (u : unit) : t Part_walk.table = Fork ((v572 ()), (Some 3Z), (Bare : t Part_walk.table))
let[@def transparent] v574 (u : unit) : t Part_walk.table = Fork ((v102 ()), (Some 1Z), (v573 ()))
let[@def transparent] v575 (u : unit) : Part_walk.joints = { next = (v569 ()); corner = (v574 ()); number = 5Z; last_out = (Some 5Z); waiting = (Some 3Z) }
let[@def transparent] v576 (u : unit) : t Part_walk.table = Fork ((v101 ()), (Some 5Z), (Bare : t Part_walk.table))
let[@def transparent] v577 (u : unit) : t Part_walk.table = Fork ((v563 ()), (Some 2Z), (v576 ()))
let[@def transparent] v578 (u : unit) : Part_walk.joints = { next = (v577 ()); corner = (v574 ()); number = 6Z; last_out = None; waiting = None }
let[@def transparent] v579 (u : unit) : t Part_walk.table = Fork ((Bare : t Part_walk.table), (Some 6Z), (Bare : t Part_walk.table))
let[@def transparent] v580 (u : unit) : t Part_walk.table = Fork ((v101 ()), (Some 2Z), (v579 ()))
let[@def transparent] v581 (u : unit) : t Part_walk.table = Fork ((v580 ()), (Some 1Z), (v573 ()))
let[@def transparent] v582 (u : unit) : Part_walk.joints = { next = (v577 ()); corner = (v581 ()); number = 6Z; last_out = (Some 6Z); waiting = None }
let[@def transparent] v583 (u : unit) : t Part_walk.table = Fork ((v103 ()), (Some 6Z), (v149 ()))
let[@def transparent] v584 (u : unit) : t Part_walk.table = Fork ((v583 ()), (Some 2Z), (v576 ()))
let[@def transparent] v585 (u : unit) : Part_walk.joints = { next = (v584 ()); corner = (v581 ()); number = 6Z; last_out = (Some 6Z); waiting = None }
let[@def transparent] v586 (u : unit) : Part_walk.joints = { next = (v584 ()); corner = (v581 ()); number = 7Z; last_out = None; waiting = None }
let (step39 @ total) (u : unit) : {u : unit | join_all (v511 ()) (v556 ()) === (v586 ())} =
  join_all_def (v511 ()) (v556 ()); join_end_def (v478 ()) (v556 ()); store_def 2Z (Some 2Z) (v149 ()); store_def 1Z (Some 2Z) (Bare : t Part_walk.table); same_spot_def (v426 ()) (v426 ()); same_frac_def (v425 ()) (v425 ()); same_frac_def (v18 ()) (v18 ()); join_all_def (v510 ()) (v557 ()); join_end_def (v479 ()) (v557 ()); store_def 1Z (Some 2Z) (v555 ()); same_spot_def (v426 ()) (v431 ()); same_frac_def (v425 ()) (v429 ()); close_corner_def (v559 ()); join_all_def (v509 ()) (v560 ()); join_end_def (v480 ()) (v560 ()); same_spot_def (v431 ()) (v431 ()); same_frac_def (v429 ()) (v429 ()); join_all_def (v508 ()) (v561 ()); join_end_def (v481 ()) (v561 ()); store_def 3Z (Some 3Z) (v155 ()); store_def 1Z (Some 3Z) (Bare : t Part_walk.table); same_spot_def (v431 ()) (v430 ()); same_frac_def (v429 ()) (v20 ()); close_corner_def (v562 ()); store_def 4Z (Some 3Z) (v558 ()); store_def 2Z (Some 3Z) (v151 ()); join_all_def (v507 ()) (v565 ()); join_end_def (v494 ()) (v565 ()); same_spot_def (v430 ()) (v430 ()); same_frac_def (v20 ()) (v20 ()); join_all_def (v506 ()) (v566 ()); join_end_def (v482 ()) (v566 ()); store_def 4Z (Some 4Z) (v161 ()); store_def 2Z (Some 4Z) (v154 ()); store_def 1Z (Some 4Z) (Bare : t Part_walk.table); same_spot_def (v430 ()) (v436 ()); same_frac_def (v20 ()) (v429 ()); close_corner_def (v567 ()); store_def 5Z (Some 4Z) (v564 ()); store_def 2Z (Some 4Z) (Bare : t Part_walk.table); join_all_def (v505 ()) (v570 ()); join_end_def (v483 ()) (v570 ()); same_spot_def (v436 ()) (v436 ()); join_all_def (v504 ()) (v571 ()); join_end_def (v495 ()) (v571 ()); store_def 5Z (Some 5Z) (v104 ()); store_def 2Z (Some 5Z) (v103 ()); store_def 1Z (Some 5Z) (Bare : t Part_walk.table); same_spot_def (v436 ()) (v443 ()); same_frac_def (v429 ()) (v18 ()); close_corner_def (v575 ()); store_def 3Z (Some 5Z) (v569 ()); store_def 1Z (Some 5Z) (v568 ()); join_all_def (v503 ()) (v578 ()); join_end_def (v496 ()) (v578 ()); store_def 6Z (Some 6Z) (v574 ()); store_def 3Z (Some 6Z) (v102 ()); store_def 1Z (Some 6Z) (Bare : t Part_walk.table); same_spot_def (v443 ()) (v443 ()); join_all_def (v485 ()) (v582 ()); join_end_def (v484 ()) (v582 ()); store_def 2Z (Some 6Z) (v577 ()); store_def 1Z (Some 6Z) (v563 ()); close_corner_def (v585 ())
let[@def transparent] v587 (u : unit) : Part_walk.joints = { next = (v555 ()); corner = (v149 ()); number = 1Z; last_out = (Some 1Z); waiting = None }
let (step40 @ total) (u : unit) : {u : unit | join_all (v512 ()) (v150 ()) === (v586 ())} =
  step39 (); join_all_def (v512 ()) (v150 ()); join_end_def (v493 ()) (v150 ()); store_def 6Z (Some 1Z) (Bare : t Part_walk.table); store_def 3Z (Some 1Z) (Bare : t Part_walk.table); store_def 1Z (Some 1Z) (Bare : t Part_walk.table); same_spot_def (v22 ()) (v426 ()); same_frac_def (v18 ()) (v425 ()); close_corner_def (v587 ())
let (step41 @ total) (u : unit) : {u : unit | join_all (v513 ()) (v148 ()) === (v586 ())} =
  step40 (); join_all_def (v513 ()) (v148 ()); join_end_def (v52 ()) (v148 ()); store_def 1Z (Some 1Z) (Bare : t Part_walk.table); same_spot_def (v22 ()) (v22 ()); same_frac_def (v18 ()) (v18 ())
let[@def transparent] v588 (u : unit) : bool Part_walk.table = Fork ((Bare : bool Part_walk.table), (Some true), (v174 ()))
let[@def transparent] v589 (u : unit) : bool Part_walk.table = Fork ((v588 ()), (Some true), (Bare : bool Part_walk.table))
let[@def transparent] v590 (u : unit) : t list list = [1Z; 2Z; 6Z] :: []
let[@def transparent] v591 (u : unit) : Part_walk.trail = { path = []; there = (Bare : bool Part_walk.table); used = (v589 ()); loops = (v590 ()) }
let[@def transparent] v592 (u : unit) : Part_walk.step list = (v184 ()) :: []
let[@def transparent] v593 (u : unit) : bool Part_walk.table = Fork ((Bare : bool Part_walk.table), None, (v174 ()))
let[@def transparent] v594 (u : unit) : bool Part_walk.table = Fork ((v588 ()), (Some true), (v174 ()))
let[@def transparent] v595 (u : unit) : Part_walk.trail = { path = (v592 ()); there = (v593 ()); used = (v594 ()); loops = (v590 ()) }
let[@def transparent] v596 (u : unit) : Part_walk.step = { at = 5Z; by = 5Z }
let[@def transparent] v597 (u : unit) : Part_walk.step list = (v596 ()) :: (v592 ())
let[@def transparent] v598 (u : unit) : bool Part_walk.table = Fork ((Bare : bool Part_walk.table), None, (v178 ()))
let[@def transparent] v599 (u : unit) : bool Part_walk.table = Fork ((v588 ()), (Some true), (v178 ()))
let[@def transparent] v600 (u : unit) : Part_walk.trail = { path = (v597 ()); there = (v598 ()); used = (v599 ()); loops = (v590 ()) }
let[@def transparent] v601 (u : unit) : Part_walk.step list = (v180 ()) :: (v597 ())
let[@def transparent] v602 (u : unit) : bool Part_walk.table = Fork ((v174 ()), None, (Bare : bool Part_walk.table))
let[@def transparent] v603 (u : unit) : bool Part_walk.table = Fork ((v602 ()), None, (v178 ()))
let[@def transparent] v604 (u : unit) : bool Part_walk.table = Fork ((v174 ()), (Some true), (v174 ()))
let[@def transparent] v605 (u : unit) : bool Part_walk.table = Fork ((v604 ()), (Some true), (v178 ()))
let[@def transparent] v606 (u : unit) : Part_walk.trail = { path = (v601 ()); there = (v603 ()); used = (v605 ()); loops = (v590 ()) }
let[@def transparent] v607 (u : unit) : bool Part_walk.table = Fork ((v192 ()), None, (v178 ()))
let[@def transparent] v608 (u : unit) : bool Part_walk.table = Fork ((v192 ()), None, (v190 ()))
let[@def transparent] v609 (u : unit) : t list list = [3Z; 5Z; 4Z] :: (v590 ())
let[@def transparent] v610 (u : unit) : Part_walk.trail = { path = []; there = (Bare : bool Part_walk.table); used = (v605 ()); loops = (v609 ()) }
let (step42 @ total) (u : unit) : {u : unit | all_loops 6Z (v586 ()) (v475 ()) 3Z (v591 ()) === (v609 ())} =
  all_loops_def 6Z (v586 ()) (v475 ()) 3Z (v591 ()); look_def 3Z (v589 ()); look_def 1Z (Bare : bool Part_walk.table); go_on_def 7Z (v586 ()) 3Z (v591 ()); look_def 3Z (v581 ()); look_def 1Z (v573 ()); arrive_def 3Z (v591 ()); look_def 3Z (Bare : bool Part_walk.table); store_def 3Z (Some true) (v589 ()); store_def 1Z (Some true) (Bare : bool Part_walk.table); store_def 3Z (Some true) (Bare : bool Part_walk.table); look_def 3Z (v584 ()); look_def 1Z (v576 ()); go_on_def 6Z (v586 ()) 5Z (v595 ()); look_def 5Z (v581 ()); look_def 2Z (v573 ()); look_def 1Z (v572 ()); arrive_def 5Z (v595 ()); look_def 5Z (v593 ()); look_def 2Z (v174 ()); look_def 5Z (v594 ()); store_def 5Z (Some true) (v594 ()); store_def 2Z (Some true) (v174 ()); store_def 5Z (Some true) (v593 ()); look_def 5Z (v584 ()); look_def 2Z (v576 ()); look_def 1Z (v101 ()); go_on_def 5Z (v586 ()) 4Z (v600 ()); look_def 4Z (v581 ()); look_def 2Z (v580 ()); arrive_def 4Z (v600 ()); look_def 4Z (v598 ()); look_def 2Z (Bare : bool Part_walk.table); look_def 4Z (v599 ()); look_def 2Z (v588 ()); store_def 4Z (Some true) (v599 ()); store_def 2Z (Some true) (v588 ()); store_def 4Z (Some true) (v598 ()); store_def 2Z (Some true) (Bare : bool Part_walk.table); look_def 4Z (v584 ()); look_def 2Z (v583 ()); look_def 1Z (v103 ()); go_on_def 4Z (v586 ()) 3Z (v606 ()); arrive_def 3Z (v606 ()); look_def 3Z (v603 ()); look_def 1Z (v178 ()); cut_off_def 3Z (v601 ()) [] (v603 ()); store_def 4Z None (v603 ()); store_def 2Z None (v602 ()); store_def 1Z None (v174 ()); cut_off_def 3Z (v597 ()) [4Z] (v607 ()); store_def 5Z None (v607 ()); store_def 2Z None (v178 ()); cut_off_def 3Z (v592 ()) [5Z; 4Z] (v608 ()); store_def 3Z None (v608 ()); store_def 1Z None (v190 ()); look_def 3Z (v605 ()); all_loops_def 6Z (v586 ()) (v474 ()) 4Z (v610 ()); look_def 4Z (v605 ()); look_def 2Z (v604 ()); look_def 1Z (v174 ()); all_loops_def 6Z (v586 ()) (v473 ()) 5Z (v610 ()); look_def 5Z (v605 ()); look_def 2Z (v178 ()); all_loops_def 6Z (v586 ()) (v389 ()) 6Z (v610 ()); look_def 6Z (v605 ()); look_def 3Z (v604 ()); all_loops_def 6Z (v586 ()) [] 7Z (v610 ())
let (step43 @ total) (u : unit) : {u : unit | all_loops 6Z (v586 ()) (v476 ()) 2Z (v591 ()) === (v609 ())} =
  step42 (); all_loops_def 6Z (v586 ()) (v476 ()) 2Z (v591 ()); look_def 2Z (v589 ()); look_def 1Z (v588 ())
let[@def transparent] v611 (u : unit) : Part_walk.step = { at = 6Z; by = 6Z }
let[@def transparent] v612 (u : unit) : Part_walk.step list = (v611 ()) :: (v177 ())
let[@def transparent] v613 (u : unit) : Part_walk.trail = { path = (v612 ()); there = (v589 ()); used = (v589 ()); loops = [] }
let[@def transparent] v614 (u : unit) : bool Part_walk.table = Fork ((Bare : bool Part_walk.table), (Some true), (v188 ()))
let[@def transparent] v615 (u : unit) : bool Part_walk.table = Fork ((v614 ()), (Some true), (Bare : bool Part_walk.table))
let[@def transparent] v616 (u : unit) : bool Part_walk.table = Fork ((Bare : bool Part_walk.table), None, (v188 ()))
let[@def transparent] v617 (u : unit) : bool Part_walk.table = Fork ((v616 ()), (Some true), (Bare : bool Part_walk.table))
let (step44 @ total) (u : unit) : {u : unit | all_loops 6Z (v586 ()) (v477 ()) 1Z (v171 ()) === (v609 ())} =
  step43 (); all_loops_def 6Z (v586 ()) (v477 ()) 1Z (v171 ()); look_def 1Z (Bare : bool Part_walk.table); go_on_def 7Z (v586 ()) 1Z (v171 ()); look_def 1Z (v581 ()); arrive_def 1Z (v171 ()); store_def 1Z (Some true) (Bare : bool Part_walk.table); look_def 1Z (v584 ()); go_on_def 6Z (v586 ()) 2Z (v175 ()); look_def 2Z (v581 ()); look_def 1Z (v580 ()); arrive_def 2Z (v175 ()); look_def 2Z (v174 ()); store_def 2Z (Some true) (v174 ()); look_def 2Z (v584 ()); look_def 1Z (v583 ()); go_on_def 5Z (v586 ()) 6Z (v179 ()); look_def 6Z (v581 ()); look_def 3Z (v580 ()); look_def 1Z (v579 ()); arrive_def 6Z (v179 ()); look_def 6Z (v178 ()); look_def 3Z (v174 ()); store_def 6Z (Some true) (v178 ()); store_def 3Z (Some true) (v174 ()); look_def 6Z (v584 ()); look_def 3Z (v583 ()); look_def 1Z (v149 ()); go_on_def 4Z (v586 ()) 1Z (v613 ()); arrive_def 1Z (v613 ()); look_def 1Z (v589 ()); cut_off_def 1Z (v612 ()) [] (v589 ()); store_def 6Z None (v589 ()); store_def 3Z None (v588 ()); store_def 1Z None (v174 ()); cut_off_def 1Z (v177 ()) [6Z] (v615 ()); store_def 2Z None (v615 ()); store_def 1Z None (v614 ()); cut_off_def 1Z (v173 ()) [2Z; 6Z] (v617 ()); store_def 1Z None (v617 ())
let[@def transparent] v618 (u : unit) : Row_check.tag = { number = 3Z; part = 0Z; rank = 0Z; hole = false }
let[@def transparent] v619 (u : unit) : Row_check.marked = { line = (v380 ()); upto = (v8 ()); tag = (v618 ()) }
let[@def transparent] v620 (u : unit) : Row_check.marked list = (v619 ()) :: []
let[@def transparent] v621 (u : unit) : Row_check.marked = { line = (v379 ()); upto = (v8 ()); tag = (v618 ()) }
let[@def transparent] v622 (u : unit) : Row_check.marked list = (v621 ()) :: []
let[@def transparent] v623 (u : unit) : Row_check.marked = { line = (v369 ()); upto = (v272 ()); tag = (v200 ()) }
let[@def transparent] v624 (u : unit) : Row_check.marked list = (v623 ()) :: []
let[@def transparent] v625 (u : unit) : Row_check.marked = { line = (v370 ()); upto = (v272 ()); tag = (v200 ()) }
let[@def transparent] v626 (u : unit) : Row_check.marked list = (v625 ()) :: []
let[@def transparent] v627 (u : unit) : Row_check.marked list list = (v626 ()) :: []
let[@def transparent] v628 (u : unit) : Row_check.marked list list = (v624 ()) :: (v627 ())
let[@def transparent] v629 (u : unit) : Row_check.marked list list = (v622 ()) :: (v628 ())
let[@def transparent] v630 (u : unit) : Row_check.marked list list = (v620 ()) :: (v629 ())
let[@def transparent] v631 (u : unit) : Row_check.marked list = (v619 ()) :: (v622 ())
let[@def transparent] v632 (u : unit) : Row_check.marked list = (v625 ()) :: (v624 ())
let[@def transparent] v633 (u : unit) : Row_check.marked list list = (v632 ()) :: []
let[@def transparent] v634 (u : unit) : Row_check.marked list list = (v631 ()) :: (v633 ())
let[@def transparent] v635 (u : unit) : Row_check.marked list = (v623 ()) :: (v631 ())
let[@def transparent] v636 (u : unit) : Row_check.marked list = (v625 ()) :: (v635 ())
let (step45 @ total) (u : unit) : {u : unit | in_one_in 32Z (v630 ()) === (v636 ())} =
  in_one_in_def 32Z (v630 ()); in_one_by_two_def (v630 ()); in_one_by_two_def (v628 ()); in_one_by_two_def []; in_one_def (v624 ()) (v626 ()); starts_first_def (v623 ()) (v625 ()); Cell_spec.before_def (v2 ()) (v2 ()); is_west_def (v306 ()) (v307 ()) (v2 ()); place_def (v307 ()) (v2 ()); place_def (v306 ()) (v2 ()); in_one_def (v624 ()) []; in_one_def (v620 ()) (v622 ()); starts_first_def (v619 ()) (v621 ()); Cell_spec.before_def (v274 ()) (v274 ()); is_west_def (v308 ()) (v309 ()) (v274 ()); place_def (v309 ()) (v274 ()); place_def (v308 ()) (v274 ()); in_one_def [] (v622 ()); in_one_in_def 31Z (v634 ()); in_one_by_two_def (v634 ()); in_one_def (v631 ()) (v632 ()); starts_first_def (v619 ()) (v625 ()); Cell_spec.before_def (v274 ()) (v2 ()); in_one_def (v631 ()) (v624 ()); starts_first_def (v619 ()) (v623 ()); in_one_def (v631 ()) []; put_one 30Z (v636 ())
let[@def transparent] v637 (u : unit) : Row_check.marked list = (v623 ()) :: (v626 ())
let[@def transparent] v638 (u : unit) : Row_check.marked list = (v621 ()) :: (v637 ())
let[@def transparent] v639 (u : unit) : Row_check.marked list = (v619 ()) :: (v638 ())
let (step46 @ total) (u : unit) : {u : unit | by_height (v639 ()) === (v636 ())} =
  step45 (); by_height_def (v639 ()); Part_check.one_by_one_def (v639 ()); Part_check.one_by_one_def (v638 ()); Part_check.one_by_one_def (v637 ()); Part_check.one_by_one_def (v626 ()); Part_check.one_by_one_def []
let[@def transparent] v640 (u : unit) : Cell_spec.item list = (v8 ()) :: (v273 ())
let[@def transparent] v641 (u : unit) : Cell_spec.item list = (v274 ()) :: (v640 ())
let[@def transparent] v642 (u : unit) : Row_check.marked list = (v619 ()) :: (v626 ())
let[@def transparent] v643 (u : unit) : Row_check.marked list = (v623 ()) :: (v642 ())
let[@def transparent] v644 (u : unit) : Row_check.marked list = (v621 ()) :: (v642 ())
let[@def transparent] v645 (u : unit) : Row_check.marked list = (v623 ()) :: (v644 ())
let[@def transparent] v646 (u : unit) : Part_walk.nest = { inside_of = 1Z; depth = 1Z }
let[@def transparent] v647 (u : unit) : Part_walk.nest option = Some (v646 ())
let[@def transparent] v648 (u : unit) : Part_walk.nest Part_walk.table = Fork ((Bare : Part_walk.nest Part_walk.table), (v647 ()), (Bare : Part_walk.nest Part_walk.table))
let[@def transparent] v649 (u : unit) : Part_walk.nest Part_walk.table = Fork ((Bare : Part_walk.nest Part_walk.table), (v133 ()), (v648 ()))
let (step47 @ total) (u : unit) : {u : unit | nest_all (v2 ()) (v641 ()) [] (v636 ()) (Bare : Part_walk.nest Part_walk.table) === (v649 ())} =
  nest_all_def (v2 ()) (v641 ()) [] (v636 ()) (Bare : Part_walk.nest Part_walk.table); not_ended_def (v2 ()) []; begun_def (v2 ()) (v274 ()) [] (v636 ()); Cell_spec.before_def (v2 ()) (v2 ()); put_in_def (v2 ()) (v274 ()) (v625 ()) []; begun_def (v2 ()) (v274 ()) (v626 ()) (v635 ()); put_in_def (v2 ()) (v274 ()) (v623 ()) (v626 ()); goes_first_def (v2 ()) (v274 ()) (v623 ()) (v625 ()); is_west_def (v307 ()) (v306 ()) (v2 ()); place_def (v306 ()) (v2 ()); place_def (v307 ()) (v2 ()); begun_def (v2 ()) (v274 ()) (v637 ()) (v631 ()); Cell_spec.before_def (v274 ()) (v2 ()); nest_row_def [] (v637 ()) (Bare : Part_walk.nest Part_walk.table); look_def 1Z (Bare : Part_walk.nest Part_walk.table); store_def 1Z (v133 ()) (Bare : Part_walk.nest Part_walk.table); nest_row_def [1Z] (v626 ()) (v134 ()); nest_row_def [] [] (v134 ()); nest_all_def (v274 ()) (v640 ()) (v637 ()) (v631 ()) (v134 ()); not_ended_def (v274 ()) (v637 ()); Cell_spec.before_def (v272 ()) (v274 ()); not_ended_def (v274 ()) (v626 ()); not_ended_def (v274 ()) []; begun_def (v274 ()) (v8 ()) (v637 ()) (v631 ()); Cell_spec.before_def (v274 ()) (v274 ()); put_in_def (v274 ()) (v8 ()) (v619 ()) (v637 ()); goes_first_def (v274 ()) (v8 ()) (v619 ()) (v623 ()); is_west_def (v306 ()) (v308 ()) (v274 ()); place_def (v308 ()) (v274 ()); place_def (v306 ()) (v274 ()); is_west_def (v308 ()) (v306 ()) (v274 ()); put_in_def (v274 ()) (v8 ()) (v619 ()) (v626 ()); goes_first_def (v274 ()) (v8 ()) (v619 ()) (v625 ()); is_west_def (v307 ()) (v308 ()) (v274 ()); place_def (v307 ()) (v274 ()); begun_def (v274 ()) (v8 ()) (v643 ()) (v622 ()); put_in_def (v274 ()) (v8 ()) (v621 ()) (v643 ()); goes_first_def (v274 ()) (v8 ()) (v621 ()) (v623 ()); is_west_def (v306 ()) (v309 ()) (v274 ()); place_def (v309 ()) (v274 ()); is_west_def (v309 ()) (v306 ()) (v274 ()); put_in_def (v274 ()) (v8 ()) (v621 ()) (v642 ()); goes_first_def (v274 ()) (v8 ()) (v621 ()) (v619 ()); is_west_def (v308 ()) (v309 ()) (v274 ()); begun_def (v274 ()) (v8 ()) (v645 ()) []; nest_row_def [] (v645 ()) (v134 ()); look_def 1Z (v134 ()); nest_row_def [1Z] (v644 ()) (v134 ()); look_def 3Z (v134 ()); store_def 3Z (v647 ()) (v134 ()); store_def 1Z (v647 ()) (Bare : Part_walk.nest Part_walk.table); nest_row_def [3Z; 1Z] (v642 ()) (v649 ()); nest_row_def [1Z] (v626 ()) (v649 ()); nest_row_def [] [] (v649 ()); nest_all_def (v8 ()) (v273 ()) (v645 ()) [] (v649 ()); not_ended_def (v8 ()) (v645 ()); Cell_spec.before_def (v272 ()) (v8 ()); not_ended_def (v8 ()) (v644 ()); Cell_spec.before_def (v8 ()) (v8 ()); not_ended_def (v8 ()) (v642 ()); not_ended_def (v8 ()) (v626 ()); not_ended_def (v8 ()) []; begun_def (v8 ()) (v272 ()) (v637 ()) []; nest_row_def [] (v637 ()) (v649 ()); look_def 1Z (v649 ()); nest_all_def (v272 ()) [] (v637 ()) [] (v649 ())
let[@def transparent] v650 (u : unit) : Part_walk.loop_ = { edges_ = [3Z; 5Z; 4Z]; deep_ = 1Z }
let[@def transparent] v651 (u : unit) : Part_walk.loop_ option = Some (v650 ())
let[@def transparent] v652 (u : unit) : Part_walk.loop_ Part_walk.table = Fork ((Bare : Part_walk.loop_ Part_walk.table), (v651 ()), (Bare : Part_walk.loop_ Part_walk.table))
let[@def transparent] v653 (u : unit) : Part_walk.loop_ = { edges_ = [1Z; 2Z; 6Z]; deep_ = 0Z }
let[@def transparent] v654 (u : unit) : Part_walk.loop_ option = Some (v653 ())
let[@def transparent] v655 (u : unit) : Part_walk.loop_ Part_walk.table = Fork ((v652 ()), (v654 ()), (Bare : Part_walk.loop_ Part_walk.table))
let[@def transparent] v656 (u : unit) : t list option = Some [2Z]
let[@def transparent] v657 (u : unit) : t list Part_walk.table = Fork ((Bare : t list Part_walk.table), (v656 ()), (Bare : t list Part_walk.table))
let[@def transparent] v658 (u : unit) : t list Part_walk.table = Fork ((v657 ()), (v105 ()), (v106 ()))
let[@def transparent] v659 (u : unit) : t list Part_walk.table = Fork ((v657 ()), (v656 ()), (Bare : t list Part_walk.table))
let[@def transparent] v660 (u : unit) : t list Part_walk.table = Fork ((v658 ()), (v105 ()), (v659 ()))
let[@def transparent] v661 (u : unit) : Part_walk.visit = { work = [1Z; 2Z]; met = (v660 ()) }
let[@def transparent] v662 (u : unit) : Part_walk.visit = { work = [2Z]; met = (v660 ()) }
let[@def transparent] v663 (u : unit) : t list Part_walk.table = Fork ((v658 ()), None, (v659 ()))
let[@def transparent] v664 (u : unit) : Part_walk.visit = { work = [1Z; 2Z]; met = (v663 ()) }
let[@def transparent] v665 (u : unit) : t list Part_walk.table = Fork ((v657 ()), None, (v106 ()))
let[@def transparent] v666 (u : unit) : t list Part_walk.table = Fork ((v665 ()), None, (v659 ()))
let[@def transparent] v667 (u : unit) : Part_walk.visit = { work = [1Z; 1Z; 2Z]; met = (v666 ()) }
let[@def transparent] v668 (u : unit) : t list Part_walk.table = Fork ((v657 ()), None, (v119 ()))
let[@def transparent] v669 (u : unit) : t list Part_walk.table = Fork ((v668 ()), None, (v659 ()))
let[@def transparent] v670 (u : unit) : Part_walk.visit = { work = [1Z; 1Z; 1Z; 2Z]; met = (v669 ()) }
let[@def transparent] v671 (u : unit) : Part_walk.visit = { work = [1Z; 1Z; 2Z]; met = (v669 ()) }
let[@def transparent] v672 (u : unit) : Part_walk.visit = { work = [1Z; 2Z]; met = (v669 ()) }
let[@def transparent] v673 (u : unit) : Part_walk.visit = { work = [2Z]; met = (v669 ()) }
let[@def transparent] v674 (u : unit) : Part_walk.visit = { work = []; met = (v669 ()) }
let[@def transparent] v675 (u : unit) : t list Part_walk.table = Fork ((v657 ()), None, (Bare : t list Part_walk.table))
let[@def transparent] v676 (u : unit) : t list Part_walk.table = Fork ((v668 ()), None, (v675 ()))
let[@def transparent] v677 (u : unit) : Part_walk.visit = { work = [2Z]; met = (v676 ()) }
let[@def transparent] v678 (u : unit) : t list Part_walk.table = Fork ((v668 ()), None, (v120 ()))
let[@def transparent] v679 (u : unit) : Part_walk.visit = { work = [2Z; 2Z]; met = (v678 ()) }
let[@def transparent] v680 (u : unit) : t list Part_walk.table = Fork ((v119 ()), None, (v119 ()))
let[@def transparent] v681 (u : unit) : t list Part_walk.table = Fork ((v680 ()), None, (v120 ()))
let[@def transparent] v682 (u : unit) : Part_walk.visit = { work = [2Z; 2Z; 2Z]; met = (v681 ()) }
let[@def transparent] v683 (u : unit) : t Part_walk.table = Fork ((v149 ()), (Some 0Z), (Bare : t Part_walk.table))
let[@def transparent] v684 (u : unit) : Part_walk.visit = { work = [2Z; 2Z]; met = (v681 ()) }
let[@def transparent] v685 (u : unit) : Part_walk.visit = { work = [2Z]; met = (v681 ()) }
let[@def transparent] v686 (u : unit) : Part_walk.visit = { work = []; met = (v681 ()) }
let (step48 @ total) (u : unit) : {u : unit | put_places 11Z (v655 ()) (v581 ()) (v661 ()) 0Z (Bare : t Part_walk.table) === (v683 ())} =
  put_places_def 11Z (v655 ()) (v581 ()) (v661 ()) 0Z (Bare : t Part_walk.table); look_def 1Z (Bare : t Part_walk.table); look_def 1Z (v655 ()); store_def 1Z (Some 0Z) (Bare : t Part_walk.table); neighbours_def [1Z; 2Z; 6Z] (v581 ()) (v662 ()); look_def 1Z (v581 ()); look_def 1Z (v660 ()); store_def 1Z None (v660 ()); append_def [1Z] [2Z]; append_def [] [2Z]; neighbours_def [2Z; 6Z] (v581 ()) (v664 ()); look_def 2Z (v581 ()); look_def 1Z (v580 ()); look_def 2Z (v663 ()); look_def 1Z (v658 ()); store_def 2Z None (v663 ()); store_def 1Z None (v658 ()); append_def [1Z] [1Z; 2Z]; append_def [] [1Z; 2Z]; neighbours_def [6Z] (v581 ()) (v667 ()); look_def 6Z (v581 ()); look_def 3Z (v580 ()); look_def 1Z (v579 ()); look_def 6Z (v666 ()); look_def 3Z (v665 ()); look_def 1Z (v106 ()); store_def 6Z None (v666 ()); store_def 3Z None (v665 ()); store_def 1Z None (v106 ()); append_def [1Z] [1Z; 1Z; 2Z]; append_def [] [1Z; 1Z; 2Z]; neighbours_def [] (v581 ()) (v670 ()); put_places_def 10Z (v655 ()) (v581 ()) (v670 ()) 1Z (v125 ()); look_def 1Z (v125 ()); put_places_def 9Z (v655 ()) (v581 ()) (v671 ()) 1Z (v125 ()); put_places_def 8Z (v655 ()) (v581 ()) (v672 ()) 1Z (v125 ()); put_places_def 7Z (v655 ()) (v581 ()) (v673 ()) 1Z (v125 ()); look_def 2Z (v125 ()); look_def 2Z (v655 ()); look_def 1Z (v652 ()); store_def 2Z (Some 1Z) (v125 ()); store_def 1Z (Some 1Z) (Bare : t Part_walk.table); neighbours_def [3Z; 5Z; 4Z] (v581 ()) (v674 ()); look_def 3Z (v581 ()); look_def 1Z (v573 ()); look_def 3Z (v669 ()); look_def 1Z (v659 ()); store_def 3Z None (v669 ()); store_def 1Z None (v659 ()); append_def [2Z] []; append_def [] []; neighbours_def [5Z; 4Z] (v581 ()) (v677 ()); look_def 5Z (v581 ()); look_def 2Z (v573 ()); look_def 1Z (v572 ()); look_def 5Z (v676 ()); look_def 2Z (v675 ()); look_def 1Z (v657 ()); store_def 5Z None (v676 ()); store_def 2Z None (v675 ()); store_def 1Z None (v657 ()); append_def [2Z] [2Z]; neighbours_def [4Z] (v581 ()) (v679 ()); look_def 4Z (v581 ()); look_def 2Z (v580 ()); look_def 1Z (v101 ()); look_def 4Z (v678 ()); look_def 2Z (v668 ()); store_def 4Z None (v678 ()); store_def 2Z None (v668 ()); append_def [2Z] [2Z; 2Z]; append_def [] [2Z; 2Z]; neighbours_def [] (v581 ()) (v682 ()); put_places_def 6Z (v655 ()) (v581 ()) (v682 ()) 2Z (v683 ()); look_def 2Z (v683 ()); look_def 1Z (v149 ()); put_places_def 5Z (v655 ()) (v581 ()) (v684 ()) 2Z (v683 ()); put_places_def 4Z (v655 ()) (v581 ()) (v685 ()) 2Z (v683 ()); put_places_def 3Z (v655 ()) (v581 ()) (v686 ()) 2Z (v683 ())
let[@def transparent] v687 (u : unit) : Part_walk.loop_ list = (v650 ()) :: []
let[@def transparent] v688 (u : unit) : Part_walk.loop_ list = (v653 ()) :: (v687 ())
let[@def transparent] v689 (u : unit) : t list Part_walk.table = Fork ((Bare : t list Part_walk.table), (v105 ()), (v106 ()))
let[@def transparent] v690 (u : unit) : t list Part_walk.table = Fork ((v689 ()), (v105 ()), (Bare : t list Part_walk.table))
let[@def transparent] v691 (u : unit) : t list Part_walk.table = Fork ((v689 ()), (v105 ()), (v657 ()))
let[@def transparent] v692 (u : unit) : t list Part_walk.table = Fork ((v689 ()), (v105 ()), (v659 ()))
let[@def transparent] v693 (u : unit) : Part_walk.loop_ Part_walk.table = Fork ((Bare : Part_walk.loop_ Part_walk.table), (v654 ()), (Bare : Part_walk.loop_ Part_walk.table))
let (step49 @ total) (u : unit) : {u : unit | places_for (v688 ()) (v581 ()) === [0Z; 1Z]} =
  step48 (); places_for_def (v688 ()) (v581 ()); many_loops_def (v688 ()); many_loops_def (v687 ()); many_loops_def []; meet_all_def 1Z (v688 ()) (v581 ()) (Bare : t list Part_walk.table); meet_here_def 1Z [1Z; 2Z; 6Z] (v581 ()) (Bare : t list Part_walk.table); look_def 1Z (v581 ()); look_def 1Z (Bare : t list Part_walk.table); store_def 1Z (v105 ()) (Bare : t list Part_walk.table); meet_here_def 1Z [2Z; 6Z] (v581 ()) (v106 ()); look_def 2Z (v581 ()); look_def 1Z (v580 ()); look_def 2Z (v106 ()); store_def 2Z (v105 ()) (v106 ()); meet_here_def 1Z [6Z] (v581 ()) (v107 ()); look_def 6Z (v581 ()); look_def 3Z (v580 ()); look_def 1Z (v579 ()); look_def 6Z (v107 ()); look_def 3Z (v106 ()); store_def 6Z (v105 ()) (v107 ()); store_def 3Z (v105 ()) (v106 ()); meet_here_def 1Z [] (v581 ()) (v690 ()); meet_all_def 2Z (v687 ()) (v581 ()) (v690 ()); meet_here_def 2Z [3Z; 5Z; 4Z] (v581 ()) (v690 ()); look_def 3Z (v581 ()); look_def 1Z (v573 ()); look_def 3Z (v690 ()); store_def 3Z (v656 ()) (v690 ()); store_def 1Z (v656 ()) (Bare : t list Part_walk.table); meet_here_def 2Z [5Z; 4Z] (v581 ()) (v691 ()); look_def 5Z (v581 ()); look_def 2Z (v573 ()); look_def 1Z (v572 ()); look_def 5Z (v691 ()); look_def 2Z (v657 ()); store_def 5Z (v656 ()) (v691 ()); store_def 2Z (v656 ()) (v657 ()); meet_here_def 2Z [4Z] (v581 ()) (v692 ()); look_def 4Z (v581 ()); look_def 2Z (v580 ()); look_def 1Z (v101 ()); look_def 4Z (v692 ()); look_def 2Z (v689 ()); store_def 4Z (v656 ()) (v692 ()); store_def 2Z (v656 ()) (v689 ()); meet_here_def 2Z [] (v581 ()) (v660 ()); meet_all_def 3Z [] (v581 ()) (v660 ()); from_to_def 1Z 2Z; from_to_def 2Z 2Z; from_to_def 3Z 2Z; by_place_def (v688 ()) 1Z (Bare : Part_walk.loop_ Part_walk.table); store_def 1Z (v654 ()) (Bare : Part_walk.loop_ Part_walk.table); by_place_def (v687 ()) 2Z (v693 ()); store_def 2Z (v651 ()) (v693 ()); store_def 1Z (v651 ()) (Bare : Part_walk.loop_ Part_walk.table); by_place_def [] 3Z (v655 ()); size_of_def (v688 ()); size_of_def (v687 ()); size_of_def []; long_def [3Z; 5Z; 4Z]; long_def [5Z; 4Z]; long_def [4Z]; long_def []; long_def [1Z; 2Z; 6Z]; long_def [2Z; 6Z]; long_def [6Z]; list_places_def 1Z 2Z (v683 ()); list_places_def 2Z 2Z (v683 ()); list_places_def 3Z 2Z (v683 ()); look_def 2Z (v683 ()); look_def 1Z (v149 ()); look_def 1Z (v683 ())
let[@def transparent] v694 (u : unit) : t list option = Some [1Z; 2Z; 6Z]
let[@def transparent] v695 (u : unit) : t list option = Some [3Z; 5Z; 4Z]
let[@def transparent] v696 (u : unit) : t list Part_walk.table = Fork ((Bare : t list Part_walk.table), (v695 ()), (Bare : t list Part_walk.table))
let[@def transparent] v697 (u : unit) : t list Part_walk.table = Fork ((Bare : t list Part_walk.table), (v694 ()), (v696 ()))
let[@def transparent] v698 (u : unit) : t list option = Some [3Z]
let[@def transparent] v699 (u : unit) : t list Part_walk.table = Fork ((Bare : t list Part_walk.table), (v698 ()), (Bare : t list Part_walk.table))
let[@def transparent] v700 (u : unit) : Part_walk.sorted_out = { holes_in = (v699 ()); outers = [1Z] }
let[@def transparent] v701 (u : unit) : Border_spec.piece option = Some (v377 ())
let[@def transparent] v702 (u : unit) : Border_spec.piece Part_walk.table = Fork ((Bare : Border_spec.piece Part_walk.table), (v701 ()), (Bare : Border_spec.piece Part_walk.table))
let[@def transparent] v703 (u : unit) : Border_spec.piece option = Some (v390 ())
let[@def transparent] v704 (u : unit) : Border_spec.piece option = Some (v388 ())
let[@def transparent] v705 (u : unit) : Border_spec.piece Part_walk.table = Fork ((Bare : Border_spec.piece Part_walk.table), (v704 ()), (Bare : Border_spec.piece Part_walk.table))
let[@def transparent] v706 (u : unit) : Border_spec.piece Part_walk.table = Fork ((v702 ()), (v703 ()), (v705 ()))
let[@def transparent] v707 (u : unit) : Border_spec.piece option = Some (v395 ())
let[@def transparent] v708 (u : unit) : Border_spec.piece option = Some (v386 ())
let[@def transparent] v709 (u : unit) : Border_spec.piece Part_walk.table = Fork ((Bare : Border_spec.piece Part_walk.table), (v708 ()), (Bare : Border_spec.piece Part_walk.table))
let[@def transparent] v710 (u : unit) : Border_spec.piece option = Some (v384 ())
let[@def transparent] v711 (u : unit) : Border_spec.piece Part_walk.table = Fork ((v709 ()), (v710 ()), (Bare : Border_spec.piece Part_walk.table))
let[@def transparent] v712 (u : unit) : Border_spec.piece Part_walk.table = Fork ((v706 ()), (v707 ()), (v711 ()))
let[@def transparent] v713 (u : unit) : Border_spec.piece list = (v395 ()) :: (v391 ())
let[@def transparent] v714 (u : unit) : Part_check.loop = { pieces = (v713 ()); deep = 0Z }
let[@def transparent] v715 (u : unit) : Border_spec.piece list = (v386 ()) :: (v378 ())
let[@def transparent] v716 (u : unit) : Border_spec.piece list = (v384 ()) :: (v715 ())
let[@def transparent] v717 (u : unit) : Part_check.loop = { pieces = (v716 ()); deep = 1Z }
let[@def transparent] v718 (u : unit) : Part_check.loop list = (v717 ()) :: []
let[@def transparent] v719 (u : unit) : Part_check.loops = { outer = (v714 ()); holes = (v718 ()) }
let[@def transparent] v720 (u : unit) : Part_walk.found = { part = (v719 ()); places = [0Z; 1Z] }
let[@def transparent] v721 (u : unit) : Part_walk.found list = (v720 ()) :: []
let (step50 @ total) (u : unit) : {u : unit | parts_with [1Z] (v697 ()) (v649 ()) (v700 ()) (v581 ()) (v712 ()) === (v721 ())} =
  step49 (); parts_with_def [1Z] (v697 ()) (v649 ()) (v700 ()) (v581 ()) (v712 ()); loop_no_def 1Z (v697 ()) (v649 ()); look_def 1Z (v649 ()); look_def 1Z (v697 ()); look_def 1Z (v699 ()); loops_no_def [3Z] (v697 ()) (v649 ()); loops_no_def [] (v697 ()) (v649 ()); loop_no_def 3Z (v697 ()) (v649 ()); look_def 3Z (v649 ()); look_def 1Z (v648 ()); look_def 3Z (v697 ()); look_def 1Z (v696 ()); parts_with_def [] (v697 ()) (v649 ()) (v700 ()) (v581 ()) (v712 ()); rings_with_def (v687 ()) (v712 ()); rings_with_def [] (v712 ()); pieces_at_def [3Z; 5Z; 4Z] (v712 ()); pieces_at_def [5Z; 4Z] (v712 ()); pieces_at_def [4Z] (v712 ()); pieces_at_def [] (v712 ()); look_def 4Z (v712 ()); look_def 2Z (v706 ()); look_def 1Z (v702 ()); look_def 5Z (v712 ()); look_def 2Z (v711 ()); look_def 1Z (v709 ()); look_def 3Z (v712 ()); look_def 1Z (v711 ()); pieces_at_def [1Z; 2Z; 6Z] (v712 ()); pieces_at_def [2Z; 6Z] (v712 ()); pieces_at_def [6Z] (v712 ()); look_def 6Z (v712 ()); look_def 3Z (v706 ()); look_def 1Z (v705 ()); look_def 2Z (v712 ()); look_def 1Z (v706 ()); look_def 1Z (v712 ())
let[@def transparent] v722 (u : unit) : Border_spec.piece Part_walk.table = Fork ((Bare : Border_spec.piece Part_walk.table), (v707 ()), (Bare : Border_spec.piece Part_walk.table))
let[@def transparent] v723 (u : unit) : Border_spec.piece Part_walk.table = Fork ((Bare : Border_spec.piece Part_walk.table), (v703 ()), (Bare : Border_spec.piece Part_walk.table))
let[@def transparent] v724 (u : unit) : Border_spec.piece Part_walk.table = Fork ((v723 ()), (v707 ()), (Bare : Border_spec.piece Part_walk.table))
let[@def transparent] v725 (u : unit) : Border_spec.piece Part_walk.table = Fork ((Bare : Border_spec.piece Part_walk.table), (v710 ()), (Bare : Border_spec.piece Part_walk.table))
let[@def transparent] v726 (u : unit) : Border_spec.piece Part_walk.table = Fork ((v723 ()), (v707 ()), (v725 ()))
let[@def transparent] v727 (u : unit) : Border_spec.piece Part_walk.table = Fork ((v702 ()), (v703 ()), (Bare : Border_spec.piece Part_walk.table))
let[@def transparent] v728 (u : unit) : Border_spec.piece Part_walk.table = Fork ((v727 ()), (v707 ()), (v725 ()))
let[@def transparent] v729 (u : unit) : Border_spec.piece Part_walk.table = Fork ((v727 ()), (v707 ()), (v711 ()))
let[@def transparent] v730 (u : unit) : t list Part_walk.table = Fork ((Bare : t list Part_walk.table), None, (v696 ()))
let[@def transparent] v731 (u : unit) : Part_walk.sorted_out = { holes_in = (v699 ()); outers = [] }
let[@def transparent] v732 (u : unit) : Cell_spec.item list = (v2 ()) :: (v641 ())
let[@def transparent] v733 (u : unit) : Part_walk.answer = { found = (v721 ()); heights = (v732 ()) }
let (step51 @ total) (u : unit) : {u : unit | find_parts (v477 ()) === (v733 ())} =
  step38 (); step41 (); step44 (); step46 (); step47 (); step50 (); find_parts_def (v477 ()); many_pieces_def (v477 ()); many_pieces_def (v476 ()); many_pieces_def (v475 ()); many_pieces_def (v474 ()); many_pieces_def (v473 ()); many_pieces_def (v389 ()); many_pieces_def []; all_ends_def (v477 ()) 1Z; all_ends_def (v476 ()) 2Z; all_ends_def (v475 ()) 3Z; all_ends_def (v474 ()) 4Z; all_ends_def (v473 ()) 5Z; all_ends_def (v389 ()) 6Z; all_ends_def [] 7Z; ends_of_def (v388 ()) 6Z []; arrow_of_def (v388 ()); point_of_def (v307 ()) (v2 ()); Area_spec.reduced_def (v18 ()); Area_spec.divisor_def 0Z 1Z; Area_spec.divisor_def 1Z 0Z; place_def (v307 ()) (v2 ()); Area_spec.reduced_def (v471 ()); Area_spec.divisor_def 0Z 4Z; Area_spec.divisor_def 4Z 0Z; point_of_def (v307 ()) (v272 ()); Area_spec.reduced_def (v425 ()); Area_spec.divisor_def 4Z 1Z; place_def (v307 ()) (v272 ()); ends_of_def (v386 ()) 5Z (v544 ()); arrow_of_def (v386 ()); point_of_def (v309 ()) (v274 ()); Area_spec.reduced_def (v429 ()); Area_spec.divisor_def 1Z 1Z; place_def (v309 ()) (v274 ()); Area_spec.reduced_def (v20 ()); Area_spec.divisor_def 2Z 1Z; point_of_def (v309 ()) (v8 ()); place_def (v309 ()) (v8 ()); ends_of_def (v377 ()) 4Z (v546 ()); arrow_of_def (v377 ()); point_of_def (v308 ()) (v274 ()); place_def (v308 ()) (v274 ()); is_west_def (v309 ()) (v308 ()) (v274 ()); ends_of_def (v384 ()) 3Z (v548 ()); arrow_of_def (v384 ()); point_of_def (v308 ()) (v8 ()); place_def (v308 ()) (v8 ()); ends_of_def (v390 ()) 2Z (v550 ()); arrow_of_def (v390 ()); point_of_def (v306 ()) (v2 ()); place_def (v306 ()) (v2 ()); Area_spec.reduced_def (v472 ()); Area_spec.divisor_def 16Z 4Z; point_of_def (v306 ()) (v272 ()); place_def (v306 ()) (v272 ()); ends_of_def (v395 ()) 1Z (v552 ()); arrow_of_def (v395 ()); is_west_def (v307 ()) (v306 ()) (v2 ()); by_number_def (v477 ()) 1Z (Bare : Border_spec.piece Part_walk.table); store_def 1Z (v707 ()) (Bare : Border_spec.piece Part_walk.table); by_number_def (v476 ()) 2Z (v722 ()); store_def 2Z (v703 ()) (v722 ()); store_def 1Z (v703 ()) (Bare : Border_spec.piece Part_walk.table); by_number_def (v475 ()) 3Z (v724 ()); store_def 3Z (v710 ()) (v724 ()); store_def 1Z (v710 ()) (Bare : Border_spec.piece Part_walk.table); by_number_def (v474 ()) 4Z (v726 ()); store_def 4Z (v701 ()) (v726 ()); store_def 2Z (v701 ()) (v723 ()); store_def 1Z (v701 ()) (Bare : Border_spec.piece Part_walk.table); by_number_def (v473 ()) 5Z (v728 ()); store_def 5Z (v708 ()) (v728 ()); store_def 2Z (v708 ()) (v725 ()); store_def 1Z (v708 ()) (Bare : Border_spec.piece Part_walk.table); by_number_def (v389 ()) 6Z (v729 ()); store_def 6Z (v704 ()) (v729 ()); store_def 3Z (v704 ()) (v727 ()); store_def 1Z (v704 ()) (Bare : Border_spec.piece Part_walk.table); by_number_def [] 7Z (v712 ()); heights_of_def (v513 ()); heights_of_def (v512 ()); heights_of_def (v511 ()); heights_of_def (v510 ()); heights_of_def (v509 ()); heights_of_def (v508 ()); heights_of_def (v507 ()); heights_of_def (v506 ()); heights_of_def (v505 ()); heights_of_def (v504 ()); heights_of_def (v503 ()); heights_of_def (v485 ()); heights_of_def []; height_def 4Z 1Z; nowhere_def (); height_def 2Z 1Z; height_def 1Z 1Z; height_def 0Z 1Z; loops_by_first_def (v609 ()) (Bare : t list Part_walk.table); from_lowest_def [3Z; 5Z; 4Z]; least_of_def 3Z [5Z; 4Z]; least_of_def 3Z [4Z]; least_of_def 3Z []; turned_def 3Z [3Z; 5Z; 4Z] []; reversed_def [] []; append_def [3Z; 5Z; 4Z] []; append_def [5Z; 4Z] []; append_def [4Z] []; append_def [] []; store_def 3Z (v695 ()) (Bare : t list Part_walk.table); store_def 1Z (v695 ()) (Bare : t list Part_walk.table); loops_by_first_def (v590 ()) (v730 ()); from_lowest_def [1Z; 2Z; 6Z]; least_of_def 1Z [2Z; 6Z]; least_of_def 1Z [6Z]; least_of_def 1Z []; turned_def 1Z [1Z; 2Z; 6Z] []; append_def [1Z; 2Z; 6Z] []; append_def [2Z; 6Z] []; append_def [6Z] []; store_def 1Z (v694 ()) (v730 ()); loops_by_first_def [] (v697 ()); walls_of_loops_def (v609 ()) (v712 ()) []; walls_of_loops_def (v590 ()) (v712 ()) []; walls_of_loops_def [] (v712 ()) []; pieces_at_def [1Z; 2Z; 6Z] (v712 ()); pieces_at_def [2Z; 6Z] (v712 ()); pieces_at_def [6Z] (v712 ()); pieces_at_def [] (v712 ()); look_def 6Z (v712 ()); look_def 3Z (v706 ()); look_def 1Z (v705 ()); look_def 2Z (v712 ()); look_def 1Z (v706 ()); look_def 1Z (v712 ()); walls_and_def (v200 ()) (v713 ()) []; walls_and_def (v200 ()) (v391 ()) []; walls_and_def (v200 ()) (v389 ()) []; walls_and_def (v200 ()) [] []; pieces_at_def [3Z; 5Z; 4Z] (v712 ()); pieces_at_def [5Z; 4Z] (v712 ()); pieces_at_def [4Z] (v712 ()); look_def 4Z (v712 ()); look_def 2Z (v706 ()); look_def 1Z (v702 ()); look_def 5Z (v712 ()); look_def 2Z (v711 ()); look_def 1Z (v709 ()); look_def 3Z (v712 ()); look_def 1Z (v711 ()); walls_and_def (v618 ()) (v716 ()) (v637 ()); walls_and_def (v618 ()) (v715 ()) (v637 ()); walls_and_def (v618 ()) (v378 ()) (v637 ()); walls_and_def (v618 ()) [] (v637 ()); sort_out_def 6Z (v697 ()) (v649 ()) (v210 ()); look_def 6Z (v697 ()); look_def 3Z (Bare : t list Part_walk.table); sort_out_def 5Z (v697 ()) (v649 ()) (v210 ()); look_def 5Z (v697 ()); look_def 2Z (v696 ()); look_def 1Z (Bare : t list Part_walk.table); sort_out_def 4Z (v697 ()) (v649 ()) (v210 ()); look_def 4Z (v697 ()); look_def 2Z (Bare : t list Part_walk.table); sort_out_def 3Z (v697 ()) (v649 ()) (v210 ()); look_def 3Z (v697 ()); look_def 1Z (v696 ()); look_def 3Z (v649 ()); look_def 1Z (v648 ()); store_def 1Z (v698 ()) (Bare : t list Part_walk.table); sort_out_def 2Z (v697 ()) (v649 ()) (v731 ()); look_def 2Z (v697 ()); sort_out_def 1Z (v697 ()) (v649 ()) (v731 ()); look_def 1Z (v697 ()); look_def 1Z (v649 ()); sort_out_def 0Z (v697 ()) (v649 ()) (v700 ())
let[@def transparent] v734 (u : unit) : Edge_spec.arrow list = (v432 ()) :: []
let[@def transparent] v735 (u : unit) : Edge_spec.arrow list = (v427 ()) :: (v734 ())
let[@def transparent] v736 (u : unit) : Edge_spec.arrow list = (v439 ()) :: []
let[@def transparent] v737 (u : unit) : Edge_spec.arrow list = (v437 ()) :: (v736 ())
let[@def transparent] v738 (u : unit) : Edge_spec.arrow list = (v446 ()) :: []
let[@def transparent] v739 (u : unit) : Edge_spec.arrow list = (v444 ()) :: (v738 ())
let[@def transparent] v740 (u : unit) : Edge_spec.arrow list list = (v739 ()) :: []
let[@def transparent] v741 (u : unit) : Edge_spec.arrow list list = (v737 ()) :: (v740 ())
let[@def transparent] v742 (u : unit) : Edge_spec.arrow list list = (v735 ()) :: (v741 ())
let[@def transparent] v743 (u : unit) : Edge_spec.arrow list = (v432 ()) :: (v736 ())
let[@def transparent] v744 (u : unit) : Edge_spec.arrow list = (v437 ()) :: (v743 ())
let[@def transparent] v745 (u : unit) : Edge_spec.arrow list = (v427 ()) :: (v744 ())
let[@def transparent] v746 (u : unit) : Edge_spec.arrow list list = (v745 ()) :: (v740 ())
let[@def transparent] v747 (u : unit) : Edge_spec.arrow list = (v439 ()) :: (v738 ())
let[@def transparent] v748 (u : unit) : Edge_spec.arrow list = (v432 ()) :: (v747 ())
let[@def transparent] v749 (u : unit) : Edge_spec.arrow list = (v437 ()) :: (v748 ())
let[@def transparent] v750 (u : unit) : Edge_spec.arrow list = (v444 ()) :: (v749 ())
let[@def transparent] v751 (u : unit) : Edge_spec.arrow list = (v427 ()) :: (v750 ())
let (step52 @ total) (u : unit) : {u : unit | joined_in 31Z (v742 ()) === (v751 ())} =
  joined_in_def 31Z (v742 ()); joined_by_two_def (v742 ()); joined_by_two_def (v740 ()); Edge_spec.joined_def (v735 ()) (v737 ()); not_after_def (v427 ()) (v437 ()); is_less_def (v18 ()) (v429 ()); Edge_spec.joined_def (v734 ()) (v737 ()); not_after_def (v432 ()) (v437 ()); is_less_def (v429 ()) (v429 ()); is_less_def (v20 ()) (v429 ()); is_less_def (v429 ()) (v20 ()); Edge_spec.joined_def (v734 ()) (v736 ()); not_after_def (v432 ()) (v439 ()); Edge_spec.joined_def [] (v736 ()); joined_in_def 30Z (v746 ()); joined_by_two_def (v746 ()); joined_by_two_def []; Edge_spec.joined_def (v745 ()) (v739 ()); not_after_def (v427 ()) (v444 ()); is_less_def (v18 ()) (v18 ()); is_less_def (v18 ()) (v425 ()); Edge_spec.joined_def (v744 ()) (v739 ()); not_after_def (v437 ()) (v444 ()); is_less_def (v429 ()) (v18 ()); Edge_spec.joined_def (v744 ()) (v738 ()); not_after_def (v437 ()) (v446 ()); is_less_def (v429 ()) (v425 ()); Edge_spec.joined_def (v743 ()) (v738 ()); not_after_def (v432 ()) (v446 ()); Edge_spec.joined_def (v736 ()) (v738 ()); not_after_def (v439 ()) (v446 ()); is_less_def (v20 ()) (v425 ()); Edge_spec.joined_def [] (v738 ()); joined_one 29Z (v751 ())
let[@def transparent] v752 (u : unit) : Edge_spec.arrow list = (v427 ()) :: []
let[@def transparent] v753 (u : unit) : Edge_spec.arrow list = (v437 ()) :: []
let[@def transparent] v754 (u : unit) : Edge_spec.arrow list = (v444 ()) :: []
let[@def transparent] v755 (u : unit) : Edge_spec.arrow list list = (v738 ()) :: []
let[@def transparent] v756 (u : unit) : Edge_spec.arrow list list = (v754 ()) :: (v755 ())
let[@def transparent] v757 (u : unit) : Edge_spec.arrow list list = (v753 ()) :: (v756 ())
let[@def transparent] v758 (u : unit) : Edge_spec.arrow list list = (v736 ()) :: (v757 ())
let[@def transparent] v759 (u : unit) : Edge_spec.arrow list list = (v734 ()) :: (v758 ())
let[@def transparent] v760 (u : unit) : Edge_spec.arrow list list = (v752 ()) :: (v759 ())
let (step53 @ total) (u : unit) : {u : unit | joined_in 32Z (v760 ()) === (v751 ())} =
  step52 (); joined_in_def 32Z (v760 ()); joined_by_two_def (v760 ()); joined_by_two_def (v758 ()); joined_by_two_def (v756 ()); joined_by_two_def []; Edge_spec.joined_def (v754 ()) (v738 ()); not_after_def (v444 ()) (v446 ()); is_less_def (v18 ()) (v425 ()); Edge_spec.joined_def [] (v738 ()); Edge_spec.joined_def (v736 ()) (v753 ()); not_after_def (v439 ()) (v437 ()); is_less_def (v20 ()) (v429 ()); is_less_def (v429 ()) (v20 ()); Edge_spec.joined_def (v736 ()) []; Edge_spec.joined_def (v752 ()) (v734 ()); not_after_def (v427 ()) (v432 ()); is_less_def (v18 ()) (v429 ()); Edge_spec.joined_def [] (v734 ())
let[@def transparent] v761 (u : unit) : Edge_spec.arrow list = (v437 ()) :: (v739 ())
let[@def transparent] v762 (u : unit) : Edge_spec.arrow list = (v439 ()) :: (v761 ())
let[@def transparent] v763 (u : unit) : Edge_spec.arrow list = (v432 ()) :: (v762 ())
let[@def transparent] v764 (u : unit) : Edge_spec.arrow list = (v427 ()) :: (v763 ())
let (step54 @ total) (u : unit) : {u : unit | in_order (v764 ()) === (v751 ())} =
  step53 (); in_order_def (v764 ()); each_alone_def (v764 ()); each_alone_def (v763 ()); each_alone_def (v762 ()); each_alone_def (v761 ()); each_alone_def (v739 ()); each_alone_def (v738 ()); each_alone_def []
let[@def transparent] v765 (u : unit) : Edge_spec.arrow list = (v427 ()) :: (v754 ())
let[@def transparent] v766 (u : unit) : Edge_spec.arrow list = (v437 ()) :: (v738 ())
let[@def transparent] v767 (u : unit) : Edge_spec.arrow list list = (v743 ()) :: []
let[@def transparent] v768 (u : unit) : Edge_spec.arrow list list = (v766 ()) :: (v767 ())
let[@def transparent] v769 (u : unit) : Edge_spec.arrow list list = (v765 ()) :: (v768 ())
let[@def transparent] v770 (u : unit) : Edge_spec.arrow list = (v444 ()) :: (v766 ())
let[@def transparent] v771 (u : unit) : Edge_spec.arrow list = (v427 ()) :: (v770 ())
let[@def transparent] v772 (u : unit) : Edge_spec.arrow list list = (v771 ()) :: (v767 ())
let (step55 @ total) (u : unit) : {u : unit | joined_in 31Z (v769 ()) === (v751 ())} =
  joined_in_def 31Z (v769 ()); joined_by_two_def (v769 ()); joined_by_two_def (v767 ()); Edge_spec.joined_def (v765 ()) (v766 ()); not_after_def (v427 ()) (v437 ()); is_less_def (v18 ()) (v429 ()); Edge_spec.joined_def (v754 ()) (v766 ()); not_after_def (v444 ()) (v437 ()); Edge_spec.joined_def [] (v766 ()); joined_in_def 30Z (v772 ()); joined_by_two_def (v772 ()); joined_by_two_def []; Edge_spec.joined_def (v771 ()) (v743 ()); not_after_def (v427 ()) (v432 ()); Edge_spec.joined_def (v770 ()) (v743 ()); not_after_def (v444 ()) (v432 ()); Edge_spec.joined_def (v766 ()) (v743 ()); not_after_def (v437 ()) (v432 ()); is_less_def (v429 ()) (v429 ()); is_less_def (v429 ()) (v20 ()); Edge_spec.joined_def (v738 ()) (v743 ()); not_after_def (v446 ()) (v432 ()); is_less_def (v425 ()) (v429 ()); is_less_def (v429 ()) (v425 ()); Edge_spec.joined_def (v738 ()) (v736 ()); not_after_def (v446 ()) (v439 ()); is_less_def (v425 ()) (v20 ()); is_less_def (v20 ()) (v425 ()); Edge_spec.joined_def (v738 ()) []; joined_one 29Z (v751 ())
let[@def transparent] v773 (u : unit) : Edge_spec.arrow list list = (v734 ()) :: []
let[@def transparent] v774 (u : unit) : Edge_spec.arrow list list = (v736 ()) :: (v773 ())
let[@def transparent] v775 (u : unit) : Edge_spec.arrow list list = (v753 ()) :: (v774 ())
let[@def transparent] v776 (u : unit) : Edge_spec.arrow list list = (v738 ()) :: (v775 ())
let[@def transparent] v777 (u : unit) : Edge_spec.arrow list list = (v754 ()) :: (v776 ())
let[@def transparent] v778 (u : unit) : Edge_spec.arrow list list = (v752 ()) :: (v777 ())
let (step56 @ total) (u : unit) : {u : unit | joined_in 32Z (v778 ()) === (v751 ())} =
  step55 (); joined_in_def 32Z (v778 ()); joined_by_two_def (v778 ()); joined_by_two_def (v776 ()); joined_by_two_def (v774 ()); joined_by_two_def []; Edge_spec.joined_def (v736 ()) (v734 ()); not_after_def (v439 ()) (v432 ()); is_less_def (v20 ()) (v429 ()); is_less_def (v429 ()) (v20 ()); Edge_spec.joined_def (v736 ()) []; Edge_spec.joined_def (v738 ()) (v753 ()); not_after_def (v446 ()) (v437 ()); is_less_def (v425 ()) (v429 ()); is_less_def (v429 ()) (v425 ()); Edge_spec.joined_def (v738 ()) []; Edge_spec.joined_def (v752 ()) (v754 ()); not_after_def (v427 ()) (v444 ()); is_less_def (v18 ()) (v18 ()); is_less_def (v18 ()) (v425 ()); Edge_spec.joined_def [] (v754 ())
let[@def transparent] v779 (u : unit) : Edge_spec.arrow list = (v439 ()) :: (v734 ())
let[@def transparent] v780 (u : unit) : Edge_spec.arrow list = (v437 ()) :: (v779 ())
let[@def transparent] v781 (u : unit) : Edge_spec.arrow list = (v446 ()) :: (v780 ())
let[@def transparent] v782 (u : unit) : Edge_spec.arrow list = (v444 ()) :: (v781 ())
let[@def transparent] v783 (u : unit) : Edge_spec.arrow list = (v427 ()) :: (v782 ())
let (step57 @ total) (u : unit) : {u : unit | in_order (v783 ()) === (v751 ())} =
  step56 (); in_order_def (v783 ()); each_alone_def (v783 ()); each_alone_def (v782 ()); each_alone_def (v781 ()); each_alone_def (v780 ()); each_alone_def (v779 ()); each_alone_def (v734 ()); each_alone_def []
let[@def transparent] v784 (u : unit) : Touch_check.entry = { spot = (v426 ()); turn = 0Z }
let[@def transparent] v785 (u : unit) : Touch_check.entry = { spot = (v431 ()); turn = 1Z }
let[@def transparent] v786 (u : unit) : Touch_check.entry = { spot = (v443 ()); turn = 0Z }
let[@def transparent] v787 (u : unit) : Touch_check.entry list = (v786 ()) :: []
let[@def transparent] v788 (u : unit) : Touch_check.entry list = (v785 ()) :: (v787 ())
let[@def transparent] v789 (u : unit) : Touch_check.entry list = (v784 ()) :: (v788 ())
let[@def transparent] v790 (u : unit) : Touch_check.entry list = (v230 ()) :: (v789 ())
let[@def transparent] v791 (u : unit) : Touch_check.entry = { spot = (v430 ()); turn = 1Z }
let[@def transparent] v792 (u : unit) : Touch_check.entry = { spot = (v436 ()); turn = 1Z }
let[@def transparent] v793 (u : unit) : Touch_check.entry list = (v792 ()) :: []
let[@def transparent] v794 (u : unit) : Touch_check.entry list = (v791 ()) :: (v793 ())
let[@def transparent] v795 (u : unit) : Touch_check.entry list list = (v794 ()) :: []
let[@def transparent] v796 (u : unit) : Touch_check.entry list list = (v790 ()) :: (v795 ())
let[@def transparent] v797 (u : unit) : Touch_check.entry list = (v792 ()) :: (v787 ())
let[@def transparent] v798 (u : unit) : Touch_check.entry list = (v791 ()) :: (v797 ())
let[@def transparent] v799 (u : unit) : Touch_check.entry list = (v785 ()) :: (v798 ())
let[@def transparent] v800 (u : unit) : Touch_check.entry list = (v784 ()) :: (v799 ())
let[@def transparent] v801 (u : unit) : Touch_check.entry list = (v230 ()) :: (v800 ())
let (step58 @ total) (u : unit) : {u : unit | zipped_in false 30Z (v796 ()) === (v801 ())} =
  zipped_in_def false 30Z (v796 ()); zipped_by_two_def false (v796 ()); zipped_by_two_def false []; zipped_def false (v790 ()) (v794 ()); goes_before_def false (v791 ()) (v230 ()); one_spot_def (v430 ()) (v22 ()); spot_first_def (v430 ()) (v22 ()); zipped_def false (v789 ()) (v794 ()); goes_before_def false (v791 ()) (v784 ()); one_spot_def (v430 ()) (v426 ()); spot_first_def (v430 ()) (v426 ()); zipped_def false (v788 ()) (v794 ()); goes_before_def false (v791 ()) (v785 ()); one_spot_def (v430 ()) (v431 ()); spot_first_def (v430 ()) (v431 ()); zipped_def false (v787 ()) (v794 ()); goes_before_def false (v791 ()) (v786 ()); one_spot_def (v430 ()) (v443 ()); spot_first_def (v430 ()) (v443 ()); zipped_def false (v787 ()) (v793 ()); goes_before_def false (v792 ()) (v786 ()); one_spot_def (v436 ()) (v443 ()); spot_first_def (v436 ()) (v443 ()); zipped_def false (v787 ()) []; zipped_one false 29Z (v801 ())
let[@def transparent] v802 (u : unit) : Touch_check.entry list = (v784 ()) :: []
let[@def transparent] v803 (u : unit) : Touch_check.entry list = (v230 ()) :: (v802 ())
let[@def transparent] v804 (u : unit) : Touch_check.entry list list = (v788 ()) :: (v795 ())
let[@def transparent] v805 (u : unit) : Touch_check.entry list list = (v803 ()) :: (v804 ())
let (step59 @ total) (u : unit) : {u : unit | zipped_in false 31Z (v805 ()) === (v801 ())} =
  step58 (); zipped_in_def false 31Z (v805 ()); zipped_by_two_def false (v805 ()); zipped_by_two_def false (v795 ()); zipped_def false (v803 ()) (v788 ()); goes_before_def false (v785 ()) (v230 ()); one_spot_def (v431 ()) (v22 ()); spot_first_def (v431 ()) (v22 ()); zipped_def false (v802 ()) (v788 ()); goes_before_def false (v785 ()) (v784 ()); one_spot_def (v431 ()) (v426 ()); spot_first_def (v431 ()) (v426 ()); zipped_def false [] (v788 ())
let[@def transparent] v806 (u : unit) : Touch_check.entry list = (v785 ()) :: []
let[@def transparent] v807 (u : unit) : Touch_check.entry list = (v791 ()) :: []
let[@def transparent] v808 (u : unit) : Touch_check.entry list list = (v807 ()) :: []
let[@def transparent] v809 (u : unit) : Touch_check.entry list list = (v793 ()) :: (v808 ())
let[@def transparent] v810 (u : unit) : Touch_check.entry list list = (v806 ()) :: (v809 ())
let[@def transparent] v811 (u : unit) : Touch_check.entry list list = (v787 ()) :: (v810 ())
let[@def transparent] v812 (u : unit) : Touch_check.entry list list = (v802 ()) :: (v811 ())
let[@def transparent] v813 (u : unit) : Touch_check.entry list list = (v231 ()) :: (v812 ())
let (step60 @ total) (u : unit) : {u : unit | zipped_in false 32Z (v813 ()) === (v801 ())} =
  step59 (); zipped_in_def false 32Z (v813 ()); zipped_by_two_def false (v813 ()); zipped_by_two_def false (v811 ()); zipped_by_two_def false (v809 ()); zipped_by_two_def false []; zipped_def false (v793 ()) (v807 ()); goes_before_def false (v791 ()) (v792 ()); one_spot_def (v430 ()) (v436 ()); spot_first_def (v430 ()) (v436 ()); zipped_def false (v793 ()) []; zipped_def false (v787 ()) (v806 ()); goes_before_def false (v785 ()) (v786 ()); one_spot_def (v431 ()) (v443 ()); spot_first_def (v431 ()) (v443 ()); zipped_def false (v787 ()) []; zipped_def false (v231 ()) (v802 ()); goes_before_def false (v784 ()) (v230 ()); one_spot_def (v426 ()) (v22 ()); spot_first_def (v426 ()) (v22 ()); zipped_def false [] (v802 ())
let[@def transparent] v814 (u : unit) : Touch_check.entry list = (v792 ()) :: (v807 ())
let[@def transparent] v815 (u : unit) : Touch_check.entry list = (v785 ()) :: (v814 ())
let[@def transparent] v816 (u : unit) : Touch_check.entry list = (v786 ()) :: (v815 ())
let[@def transparent] v817 (u : unit) : Touch_check.entry list = (v784 ()) :: (v816 ())
let[@def transparent] v818 (u : unit) : Touch_check.entry list = (v230 ()) :: (v817 ())
let (step61 @ total) (u : unit) : {u : unit | put_in_order false (v818 ()) === (v801 ())} =
  step60 (); put_in_order_def false (v818 ()); singles_def (v818 ()); singles_def (v817 ()); singles_def (v816 ()); singles_def (v815 ()); singles_def (v814 ()); singles_def (v807 ()); singles_def []
let (step62 @ total) (u : unit) : {u : unit | few_touch (v818 ()) === true} =
  step61 (); few_touch_def (v818 ()); all_right_def (v801 ()); right_entry_def (v230 ()); right_spot_def (v22 ()); all_right_def (v800 ()); right_entry_def (v784 ()); right_spot_def (v426 ()); all_right_def (v799 ()); right_entry_def (v785 ()); right_spot_def (v431 ()); all_right_def (v798 ()); right_entry_def (v791 ()); right_spot_def (v430 ()); all_right_def (v797 ()); right_entry_def (v792 ()); right_spot_def (v436 ()); all_right_def (v787 ()); right_entry_def (v786 ()); right_spot_def (v443 ()); all_right_def []; strictly_def false (v801 ()); goes_before_def false (v230 ()) (v784 ()); one_spot_def (v22 ()) (v426 ()); spot_first_def (v22 ()) (v426 ()); strictly_def false (v800 ()); goes_before_def false (v784 ()) (v785 ()); one_spot_def (v426 ()) (v431 ()); spot_first_def (v426 ()) (v431 ()); strictly_def false (v799 ()); goes_before_def false (v785 ()) (v791 ()); one_spot_def (v431 ()) (v430 ()); spot_first_def (v431 ()) (v430 ()); strictly_def false (v798 ()); goes_before_def false (v791 ()) (v792 ()); one_spot_def (v430 ()) (v436 ()); spot_first_def (v430 ()) (v436 ()); strictly_def false (v797 ()); goes_before_def false (v792 ()) (v786 ()); one_spot_def (v436 ()) (v443 ()); spot_first_def (v436 ()) (v443 ()); strictly_def false (v787 ()); strictly_def false []; met_again_def (v801 ()); met_again_def (v800 ()); met_again_def (v799 ()); met_again_def (v798 ()); met_again_def (v797 ()); met_again_def (v787 ()); met_again_def []; put_in_order_def true []; singles_def []; zipped_none true 32Z; strictly_def true []
let[@def transparent] v819 (u : unit) : Edge_spec.arrow list = (v427 ()) :: (v739 ())
let[@def transparent] v820 (u : unit) : Ring_check.placed = { edges = (v819 ()); place = 0Z }
let[@def transparent] v821 (u : unit) : Ring_check.placed = { edges = (v780 ()); place = 1Z }
let[@def transparent] v822 (u : unit) : Ring_check.placed list = (v821 ()) :: []
let[@def transparent] v823 (u : unit) : Ring_check.placed list = (v820 ()) :: (v822 ())
let[@def transparent] v824 (u : unit) : Touch_check.entry list = (v230 ()) :: (v806 ())
let[@def transparent] v825 (u : unit) : Touch_check.entry list list = (v806 ()) :: []
let[@def transparent] v826 (u : unit) : Touch_check.entry list list = (v231 ()) :: (v825 ())
let (step63 @ total) (u : unit) : {u : unit | rings_right (v823 ()) === true} =
  step62 (); rings_right_def (v823 ()); all_closed_def (v823 ()); closed_def (v819 ()); follow_def (v22 ()) (v819 ()); same_spot_def (v426 ()) (v426 ()); same_frac_def (v425 ()) (v425 ()); same_frac_def (v18 ()) (v18 ()); follow_def (v22 ()) (v739 ()); same_spot_def (v443 ()) (v443 ()); follow_def (v22 ()) (v738 ()); same_spot_def (v22 ()) (v22 ()); all_closed_def (v822 ()); closed_def (v780 ()); follow_def (v431 ()) (v780 ()); same_spot_def (v436 ()) (v436 ()); same_frac_def (v429 ()) (v429 ()); same_frac_def (v20 ()) (v20 ()); follow_def (v431 ()) (v779 ()); same_spot_def (v430 ()) (v430 ()); follow_def (v431 ()) (v734 ()); same_spot_def (v431 ()) (v431 ()); all_closed_def []; all_corners_def (v823 ()); all_corners_def (v822 ()); all_corners_def []; corners_and_def 1Z (v780 ()) []; corners_and_def 1Z (v779 ()) []; corners_and_def 1Z (v734 ()) []; corners_and_def 1Z [] []; corners_and_def 0Z (v819 ()) (v815 ()); corners_and_def 0Z (v739 ()) (v815 ()); corners_and_def 0Z (v738 ()) (v815 ()); corners_and_def 0Z [] (v815 ()); places_def (v823 ()); places_def (v822 ()); places_def []; put_in_order_def true (v824 ()); singles_def (v824 ()); singles_def (v806 ()); singles_def []; zipped_in_def true 32Z (v826 ()); zipped_by_two_def true (v826 ()); zipped_by_two_def true []; zipped_def true (v231 ()) (v806 ()); goes_before_def true (v785 ()) (v230 ()); zipped_def true [] (v806 ()); zipped_one true 31Z (v824 ()); all_right_def (v824 ()); right_entry_def (v230 ()); right_spot_def (v22 ()); all_right_def (v806 ()); right_entry_def (v785 ()); right_spot_def (v431 ()); all_right_def []; strictly_def true (v824 ()); goes_before_def true (v230 ()) (v785 ()); strictly_def true (v806 ()); strictly_def true []
let[@def transparent] v827 (u : unit) : Part_check.loop list = (v714 ()) :: (v718 ())
let (step64 @ total) (u : unit) : {u : unit | rings_pass (v721 ()) === true} =
  step63 (); rings_pass_def (v721 ()); placed_part_def (v720 ()); placed_rings_def (v827 ()) [0Z; 1Z]; placed_rings_def (v718 ()) [1Z]; placed_rings_def [] []; arrows_of_def (v716 ()); arrows_of_def (v715 ()); arrows_of_def (v378 ()); arrows_of_def []; arrow_of_def (v377 ()); point_of_def (v308 ()) (v274 ()); Area_spec.reduced_def (v429 ()); Area_spec.divisor_def 1Z 1Z; Area_spec.divisor_def 1Z 0Z; place_def (v308 ()) (v274 ()); point_of_def (v309 ()) (v274 ()); place_def (v309 ()) (v274 ()); Area_spec.reduced_def (v20 ()); Area_spec.divisor_def 2Z 1Z; arrow_of_def (v386 ()); point_of_def (v309 ()) (v8 ()); place_def (v309 ()) (v8 ()); arrow_of_def (v384 ()); point_of_def (v308 ()) (v8 ()); place_def (v308 ()) (v8 ()); arrows_of_def (v713 ()); arrows_of_def (v391 ()); arrows_of_def (v389 ()); arrow_of_def (v388 ()); point_of_def (v307 ()) (v2 ()); Area_spec.reduced_def (v18 ()); Area_spec.divisor_def 0Z 1Z; place_def (v307 ()) (v2 ()); Area_spec.reduced_def (v471 ()); Area_spec.divisor_def 0Z 4Z; Area_spec.divisor_def 4Z 0Z; point_of_def (v307 ()) (v272 ()); Area_spec.reduced_def (v425 ()); Area_spec.divisor_def 4Z 1Z; place_def (v307 ()) (v272 ()); arrow_of_def (v390 ()); point_of_def (v306 ()) (v2 ()); place_def (v306 ()) (v2 ()); Area_spec.reduced_def (v472 ()); Area_spec.divisor_def 16Z 4Z; point_of_def (v306 ()) (v272 ()); place_def (v306 ()) (v272 ()); arrow_of_def (v395 ()); rings_pass_def []
let[@def transparent] v828 (u : unit) : Row_check.marked = { line = (v369 ()); upto = (v272 ()); tag = (v255 ()) }
let[@def transparent] v829 (u : unit) : Row_check.marked list = (v828 ()) :: []
let[@def transparent] v830 (u : unit) : Row_check.marked = { line = (v370 ()); upto = (v272 ()); tag = (v255 ()) }
let[@def transparent] v831 (u : unit) : Row_check.marked list = (v830 ()) :: []
let[@def transparent] v832 (u : unit) : Row_check.tag = { number = 1Z; part = 0Z; rank = 1Z; hole = true }
let[@def transparent] v833 (u : unit) : Row_check.marked = { line = (v380 ()); upto = (v8 ()); tag = (v832 ()) }
let[@def transparent] v834 (u : unit) : Row_check.marked list = (v833 ()) :: []
let[@def transparent] v835 (u : unit) : Row_check.marked = { line = (v379 ()); upto = (v8 ()); tag = (v832 ()) }
let[@def transparent] v836 (u : unit) : Row_check.marked list = (v835 ()) :: []
let[@def transparent] v837 (u : unit) : Row_check.marked list list = (v836 ()) :: []
let[@def transparent] v838 (u : unit) : Row_check.marked list list = (v834 ()) :: (v837 ())
let[@def transparent] v839 (u : unit) : Row_check.marked list list = (v831 ()) :: (v838 ())
let[@def transparent] v840 (u : unit) : Row_check.marked list list = (v829 ()) :: (v839 ())
let[@def transparent] v841 (u : unit) : Row_check.marked list = (v830 ()) :: (v829 ())
let[@def transparent] v842 (u : unit) : Row_check.marked list = (v833 ()) :: (v836 ())
let[@def transparent] v843 (u : unit) : Row_check.marked list list = (v842 ()) :: []
let[@def transparent] v844 (u : unit) : Row_check.marked list list = (v841 ()) :: (v843 ())
let[@def transparent] v845 (u : unit) : Row_check.marked list = (v828 ()) :: (v842 ())
let[@def transparent] v846 (u : unit) : Row_check.marked list = (v830 ()) :: (v845 ())
let (step65 @ total) (u : unit) : {u : unit | in_one_in 32Z (v840 ()) === (v846 ())} =
  in_one_in_def 32Z (v840 ()); in_one_by_two_def (v840 ()); in_one_by_two_def (v838 ()); in_one_by_two_def []; in_one_def (v834 ()) (v836 ()); starts_first_def (v833 ()) (v835 ()); Cell_spec.before_def (v274 ()) (v274 ()); is_west_def (v308 ()) (v309 ()) (v274 ()); place_def (v309 ()) (v274 ()); place_def (v308 ()) (v274 ()); in_one_def [] (v836 ()); in_one_def (v829 ()) (v831 ()); starts_first_def (v828 ()) (v830 ()); Cell_spec.before_def (v2 ()) (v2 ()); is_west_def (v306 ()) (v307 ()) (v2 ()); place_def (v307 ()) (v2 ()); place_def (v306 ()) (v2 ()); in_one_def (v829 ()) []; in_one_in_def 31Z (v844 ()); in_one_by_two_def (v844 ()); in_one_def (v841 ()) (v842 ()); starts_first_def (v830 ()) (v833 ()); Cell_spec.before_def (v2 ()) (v274 ()); Cell_spec.before_def (v274 ()) (v2 ()); in_one_def (v829 ()) (v842 ()); starts_first_def (v828 ()) (v833 ()); in_one_def [] (v842 ()); put_one 30Z (v846 ())
let[@def transparent] v847 (u : unit) : Row_check.marked list = (v830 ()) :: (v842 ())
let[@def transparent] v848 (u : unit) : Row_check.marked list = (v828 ()) :: (v847 ())
let (step66 @ total) (u : unit) : {u : unit | by_height (v848 ()) === (v846 ())} =
  step65 (); by_height_def (v848 ()); Part_check.one_by_one_def (v848 ()); Part_check.one_by_one_def (v847 ()); Part_check.one_by_one_def (v842 ()); Part_check.one_by_one_def (v836 ()); Part_check.one_by_one_def []
let[@def transparent] v849 (u : unit) : Row_check.marked list = (v828 ()) :: (v831 ())
let[@def transparent] v850 (u : unit) : Row_check.marked list = (v833 ()) :: (v831 ())
let[@def transparent] v851 (u : unit) : Row_check.marked list = (v828 ()) :: (v850 ())
let[@def transparent] v852 (u : unit) : Row_check.marked list = (v835 ()) :: (v850 ())
let[@def transparent] v853 (u : unit) : Row_check.marked list = (v828 ()) :: (v852 ())
let[@def transparent] v854 (u : unit) : Row_check.tag list = (v832 ()) :: (v264 ())
let (step67 @ total) (u : unit) : {u : unit | sweep (v274 ()) (v640 ()) (v849 ()) (v842 ()) === true} =
  sweep_def (v274 ()) (v640 ()) (v849 ()) (v842 ()); not_ended_def (v274 ()) (v849 ()); Cell_spec.before_def (v272 ()) (v274 ()); not_ended_def (v274 ()) (v831 ()); not_ended_def (v274 ()) []; begun_def (v274 ()) (v8 ()) (v849 ()) (v842 ()); Cell_spec.before_def (v274 ()) (v274 ()); put_in_def (v274 ()) (v8 ()) (v833 ()) (v849 ()); goes_first_def (v274 ()) (v8 ()) (v833 ()) (v828 ()); is_west_def (v306 ()) (v308 ()) (v274 ()); place_def (v308 ()) (v274 ()); place_def (v306 ()) (v274 ()); is_west_def (v308 ()) (v306 ()) (v274 ()); put_in_def (v274 ()) (v8 ()) (v833 ()) (v831 ()); goes_first_def (v274 ()) (v8 ()) (v833 ()) (v830 ()); is_west_def (v307 ()) (v308 ()) (v274 ()); place_def (v307 ()) (v274 ()); begun_def (v274 ()) (v8 ()) (v851 ()) (v836 ()); put_in_def (v274 ()) (v8 ()) (v835 ()) (v851 ()); goes_first_def (v274 ()) (v8 ()) (v835 ()) (v828 ()); is_west_def (v306 ()) (v309 ()) (v274 ()); place_def (v309 ()) (v274 ()); is_west_def (v309 ()) (v306 ()) (v274 ()); put_in_def (v274 ()) (v8 ()) (v835 ()) (v850 ()); goes_first_def (v274 ()) (v8 ()) (v835 ()) (v833 ()); is_west_def (v308 ()) (v309 ()) (v274 ()); begun_def (v274 ()) (v8 ()) (v853 ()) []; in_time_def (v274 ()) (v8 ()) (v853 ()); Cell_spec.before_def (v2 ()) (v274 ()); Cell_spec.before_def (v8 ()) (v272 ()); in_time_def (v274 ()) (v8 ()) (v852 ()); Cell_spec.before_def (v8 ()) (v8 ()); in_time_def (v274 ()) (v8 ()) (v850 ()); in_time_def (v274 ()) (v8 ()) (v831 ()); in_time_def (v274 ()) (v8 ()) []; begins_from_def (v8 ()) []; ordered_def (v274 ()) (v8 ()) (v853 ()); east_first_def (v274 ()) (v8 ()) (v306 ()) (v309 ()); is_west_def (v306 ()) (v309 ()) (v8 ()); place_def (v309 ()) (v8 ()); place_def (v306 ()) (v8 ()); ordered_def (v274 ()) (v8 ()) (v852 ()); east_first_def (v274 ()) (v8 ()) (v309 ()) (v308 ()); is_west_def (v309 ()) (v308 ()) (v274 ()); is_west_def (v309 ()) (v308 ()) (v8 ()); place_def (v308 ()) (v8 ()); ordered_def (v274 ()) (v8 ()) (v850 ()); east_first_def (v274 ()) (v8 ()) (v308 ()) (v307 ()); is_west_def (v308 ()) (v307 ()) (v274 ()); is_west_def (v308 ()) (v307 ()) (v8 ()); place_def (v307 ()) (v8 ()); ordered_def (v274 ()) (v8 ()) (v831 ()); ordered_def (v274 ()) (v8 ()) []; walk_def [] (v853 ()); may_enter_def [] (v255 ()); differ_def true false; walk_def (v264 ()) (v852 ()); may_enter_def (v264 ()) (v832 ()); differ_def false true; walk_def (v854 ()) (v850 ()); may_enter_def (v854 ()) (v832 ()); same_tag_def (v832 ()) (v832 ()); differ_def true true; walk_def (v264 ()) (v831 ()); may_enter_def (v264 ()) (v255 ()); same_tag_def (v255 ()) (v255 ()); differ_def false false; walk_def [] []; same_tag_def (v832 ()) (v255 ()); sweep_def (v8 ()) (v273 ()) (v853 ()) []; not_ended_def (v8 ()) (v853 ()); Cell_spec.before_def (v272 ()) (v8 ()); not_ended_def (v8 ()) (v852 ()); not_ended_def (v8 ()) (v850 ()); not_ended_def (v8 ()) (v831 ()); not_ended_def (v8 ()) []; begun_def (v8 ()) (v272 ()) (v849 ()) []; in_time_def (v8 ()) (v272 ()) (v849 ()); Cell_spec.before_def (v2 ()) (v8 ()); Cell_spec.before_def (v272 ()) (v272 ()); in_time_def (v8 ()) (v272 ()) (v831 ()); in_time_def (v8 ()) (v272 ()) []; begins_from_def (v272 ()) []; ordered_def (v8 ()) (v272 ()) (v849 ()); east_first_def (v8 ()) (v272 ()) (v306 ()) (v307 ()); is_west_def (v306 ()) (v307 ()) (v8 ()); is_west_def (v306 ()) (v307 ()) (v272 ()); place_def (v307 ()) (v272 ()); place_def (v306 ()) (v272 ()); ordered_def (v8 ()) (v272 ()) (v831 ()); ordered_def (v8 ()) (v272 ()) []; walk_def [] (v849 ()); sweep_def (v272 ()) [] (v849 ()) []; not_ended_def (v272 ()) (v849 ()); not_ended_def (v272 ()) (v831 ()); not_ended_def (v272 ()) []; is_empty_def []
let (step68 @ total) (u : unit) : {u : unit | sweep (v2 ()) (v641 ()) [] (v846 ()) === true} =
  step67 (); sweep_def (v2 ()) (v641 ()) [] (v846 ()); not_ended_def (v2 ()) []; begun_def (v2 ()) (v274 ()) [] (v846 ()); Cell_spec.before_def (v2 ()) (v2 ()); put_in_def (v2 ()) (v274 ()) (v830 ()) []; begun_def (v2 ()) (v274 ()) (v831 ()) (v845 ()); put_in_def (v2 ()) (v274 ()) (v828 ()) (v831 ()); goes_first_def (v2 ()) (v274 ()) (v828 ()) (v830 ()); is_west_def (v307 ()) (v306 ()) (v2 ()); place_def (v306 ()) (v2 ()); place_def (v307 ()) (v2 ()); begun_def (v2 ()) (v274 ()) (v849 ()) (v842 ()); Cell_spec.before_def (v274 ()) (v2 ()); in_time_def (v2 ()) (v274 ()) (v849 ()); Cell_spec.before_def (v274 ()) (v272 ()); in_time_def (v2 ()) (v274 ()) (v831 ()); in_time_def (v2 ()) (v274 ()) []; begins_from_def (v274 ()) (v842 ()); Cell_spec.before_def (v274 ()) (v274 ()); ordered_def (v2 ()) (v274 ()) (v849 ()); east_first_def (v2 ()) (v274 ()) (v306 ()) (v307 ()); is_west_def (v306 ()) (v307 ()) (v2 ()); is_west_def (v306 ()) (v307 ()) (v274 ()); place_def (v307 ()) (v274 ()); place_def (v306 ()) (v274 ()); ordered_def (v2 ()) (v274 ()) (v831 ()); ordered_def (v2 ()) (v274 ()) []; walk_def [] (v849 ()); may_enter_def [] (v255 ()); differ_def true false; walk_def (v264 ()) (v831 ()); may_enter_def (v264 ()) (v255 ()); same_tag_def (v255 ()) (v255 ()); differ_def false false; walk_def [] []
let (step69 @ total) (u : unit) : {u : unit | without_fault (v732 ()) (v846 ()) === true} =
  step68 (); without_fault_def (v732 ()) (v846 ()); right_items_def (v846 ()); right_items_def (v845 ()); right_items_def (v842 ()); right_items_def (v836 ()); right_items_def []; by_begin_def (v846 ()); Cell_spec.before_def (v2 ()) (v2 ()); by_begin_def (v845 ()); Cell_spec.before_def (v2 ()) (v274 ()); by_begin_def (v842 ()); Cell_spec.before_def (v274 ()) (v274 ()); by_begin_def (v836 ()); by_begin_def []; begins_from_def (v2 ()) (v846 ())
let[@def transparent] v855 (u : unit) : Part_check.loops list = (v719 ()) :: []
let (step70 @ total) (u : unit) : {u : unit | nested (v732 ()) (v855 ()) === true} =
  step66 (); step69 (); nested_def (v732 ()) (v855 ()); right_parts_def (v855 ()); right_pieces_def (v713 ()); right_piece_def (v395 ()); is_west_def (v307 ()) (v306 ()) (v2 ()); place_def (v306 ()) (v2 ()); place_def (v307 ()) (v2 ()); right_pieces_def (v391 ()); right_piece_def (v390 ()); Cell_spec.before_def (v272 ()) (v2 ()); right_pieces_def (v389 ()); right_piece_def (v388 ()); right_pieces_def []; right_rings_def (v718 ()); right_pieces_def (v716 ()); right_piece_def (v384 ()); Cell_spec.before_def (v8 ()) (v274 ()); right_pieces_def (v715 ()); right_piece_def (v386 ()); right_pieces_def (v378 ()); right_piece_def (v377 ()); is_west_def (v309 ()) (v308 ()) (v274 ()); place_def (v308 ()) (v274 ()); place_def (v309 ()) (v274 ()); is_west_def (v308 ()) (v309 ()) (v274 ()); right_rings_def []; right_parts_def []; all_deeper_def (v855 ()); one_deeper_def 0Z (v718 ()); one_deeper_def 0Z []; all_deeper_def []; of_parts_def 0Z (v855 ()); amount_def (v718 ()); amount_def []; of_parts_def 2Z []; of_holes_def 0Z 1Z (v718 ()) []; of_holes_def 0Z 2Z [] []; hole_tag_def 0Z 1Z (v717 ()); walls_and_def (v832 ()) (v716 ()) []; walls_and_def (v832 ()) (v715 ()) []; walls_and_def (v832 ()) (v378 ()) []; walls_and_def (v832 ()) [] []; outer_tag_def 0Z (v714 ()); walls_and_def (v255 ()) (v713 ()) (v842 ()); walls_and_def (v255 ()) (v391 ()) (v842 ()); walls_and_def (v255 ()) (v389 ()) (v842 ()); walls_and_def (v255 ()) [] (v842 ())
let[@def transparent] v856 (u : unit) : Edge_spec.point list = (v443 ()) :: []
let[@def transparent] v857 (u : unit) : Edge_spec.point list = (v426 ()) :: (v856 ())
let[@def transparent] v858 (u : unit) : Edge_spec.point list = (v22 ()) :: (v857 ())
let[@def transparent] v859 (u : unit) : Edge_spec.point list = (v430 ()) :: []
let[@def transparent] v860 (u : unit) : Edge_spec.point list = (v436 ()) :: (v859 ())
let[@def transparent] v861 (u : unit) : Edge_spec.point list = (v431 ()) :: (v860 ())
let[@def transparent] v862 (u : unit) : Edge_spec.point list list = (v861 ()) :: []
let[@def transparent] v863 (u : unit) : Edge_spec.point list list = (v858 ()) :: (v862 ())
let[@def transparent] v864 (u : unit) : Edge_spec.point list list list = (v863 ()) :: []
let[@def transparent] v865 (u : unit) : Edge_spec.point list list = (v858 ()) :: []
let (step71 @ total) (u : unit) : {u : unit | passes_all (v751 ()) (v733 ()) === true} =
  step57 (); step64 (); step70 (); passes_all_def (v751 ()) (v733 ()); parts_only_def (v721 ()); parts_only_def []; of_all_def (v855 ()); of_all_def []; of_rings_def (v718 ()) []; of_rings_def [] []; arrows_of_def (v716 ()); arrows_of_def (v715 ()); arrows_of_def (v378 ()); arrows_of_def []; arrow_of_def (v377 ()); point_of_def (v308 ()) (v274 ()); Area_spec.reduced_def (v429 ()); Area_spec.divisor_def 1Z 1Z; Area_spec.divisor_def 1Z 0Z; place_def (v308 ()) (v274 ()); point_of_def (v309 ()) (v274 ()); place_def (v309 ()) (v274 ()); Area_spec.reduced_def (v20 ()); Area_spec.divisor_def 2Z 1Z; arrow_of_def (v386 ()); point_of_def (v309 ()) (v8 ()); place_def (v309 ()) (v8 ()); arrow_of_def (v384 ()); point_of_def (v308 ()) (v8 ()); place_def (v308 ()) (v8 ()); arrows_and_def (v780 ()) []; arrows_and_def (v779 ()) []; arrows_and_def (v734 ()) []; arrows_and_def [] []; arrows_of_def (v713 ()); arrows_of_def (v391 ()); arrows_of_def (v389 ()); arrow_of_def (v388 ()); point_of_def (v307 ()) (v2 ()); Area_spec.reduced_def (v18 ()); Area_spec.divisor_def 0Z 1Z; place_def (v307 ()) (v2 ()); Area_spec.reduced_def (v471 ()); Area_spec.divisor_def 0Z 4Z; Area_spec.divisor_def 4Z 0Z; point_of_def (v307 ()) (v272 ()); Area_spec.reduced_def (v425 ()); Area_spec.divisor_def 4Z 1Z; place_def (v307 ()) (v272 ()); arrow_of_def (v390 ()); point_of_def (v306 ()) (v2 ()); place_def (v306 ()) (v2 ()); Area_spec.reduced_def (v472 ()); Area_spec.divisor_def 16Z 4Z; point_of_def (v306 ()) (v272 ()); place_def (v306 ()) (v272 ()); arrow_of_def (v395 ()); arrows_and_def (v819 ()) (v780 ()); arrows_and_def (v739 ()) (v780 ()); arrows_and_def (v738 ()) (v780 ()); arrows_and_def [] (v780 ()); same_arrows_def (v751 ()) (v751 ()); same_arrow_def (v427 ()) (v427 ()); same_spot_def (v22 ()) (v22 ()); same_frac_def (v18 ()) (v18 ()); same_spot_def (v426 ()) (v426 ()); same_frac_def (v425 ()) (v425 ()); same_arrows_def (v750 ()) (v750 ()); same_arrow_def (v444 ()) (v444 ()); same_spot_def (v443 ()) (v443 ()); same_arrows_def (v749 ()) (v749 ()); same_arrow_def (v437 ()) (v437 ()); same_spot_def (v431 ()) (v431 ()); same_frac_def (v429 ()) (v429 ()); same_spot_def (v436 ()) (v436 ()); same_frac_def (v20 ()) (v20 ()); same_arrows_def (v748 ()) (v748 ()); same_arrow_def (v432 ()) (v432 ()); same_spot_def (v430 ()) (v430 ()); same_arrows_def (v747 ()) (v747 ()); same_arrow_def (v439 ()) (v439 ()); same_arrows_def (v738 ()) (v738 ()); same_arrow_def (v446 ()) (v446 ()); same_arrows_def [] []; given_parts_def (v721 ()); given_parts_def []; given_part_def (v719 ()); given_rings_def (v718 ()); given_rings_def []; given_ring_def (v717 ()); corners_of_def (v780 ()); corners_of_def (v779 ()); corners_of_def (v734 ()); corners_of_def []; given_ring_def (v714 ()); corners_of_def (v819 ()); corners_of_def (v739 ()); corners_of_def (v738 ()); in_right_order_def (v864 ()); each_in_order_def (v864 ()); part_in_order_def (v863 ()); all_begin_lowest_def (v863 ()); begins_lowest_def (v858 ()); all_higher_def (v22 ()) (v857 ()); is_lower_def (v22 ()) (v426 ()); is_less_def (v18 ()) (v18 ()); is_less_def (v18 ()) (v425 ()); all_higher_def (v22 ()) (v856 ()); is_lower_def (v22 ()) (v443 ()); all_higher_def (v22 ()) []; all_begin_lowest_def (v862 ()); begins_lowest_def (v861 ()); all_higher_def (v431 ()) (v860 ()); is_lower_def (v431 ()) (v436 ()); is_less_def (v429 ()) (v20 ()); all_higher_def (v431 ()) (v859 ()); is_lower_def (v431 ()) (v430 ()); is_less_def (v429 ()) (v429 ()); all_higher_def (v431 ()) []; all_begin_lowest_def []; first_edges_def (v862 ()) []; round_def (v861 ()); on_from_def (v431 ()) (v861 ()); on_from_def (v431 ()) (v860 ()); on_from_def (v431 ()) (v859 ()); first_edges_def [] []; Edge_plain.all_in_order_def (v753 ()); Edge_plain.all_in_order_def []; each_in_order_def []; first_of_parts_def (v864 ()); first_of_parts_def []; first_edges_def (v865 ()) []; round_def (v858 ()); on_from_def (v22 ()) (v858 ()); on_from_def (v22 ()) (v857 ()); on_from_def (v22 ()) (v856 ()); Edge_plain.all_in_order_def (v752 ())
let[@def transparent] v866 (u : unit) : Part_spec.outcome = Parts (v721 ())
let (step72 @ total) (u : unit) : {u : unit | parts_from (v397 ()) === (v866 ())} =
  step34 (); step51 (); step54 (); step71 (); parts_from_def (v397 ()); arrows_of_def (v397 ()); arrows_of_def (v394 ()); arrows_of_def (v393 ()); arrows_of_def (v392 ()); arrows_of_def (v391 ()); arrows_of_def (v389 ()); arrows_of_def []; arrow_of_def (v388 ()); point_of_def (v307 ()) (v2 ()); Area_spec.reduced_def (v18 ()); Area_spec.divisor_def 0Z 1Z; Area_spec.divisor_def 1Z 0Z; place_def (v307 ()) (v2 ()); Area_spec.reduced_def (v471 ()); Area_spec.divisor_def 0Z 4Z; Area_spec.divisor_def 4Z 0Z; point_of_def (v307 ()) (v272 ()); Area_spec.reduced_def (v425 ()); Area_spec.divisor_def 4Z 1Z; place_def (v307 ()) (v272 ()); arrow_of_def (v390 ()); point_of_def (v306 ()) (v2 ()); place_def (v306 ()) (v2 ()); Area_spec.reduced_def (v472 ()); Area_spec.divisor_def 16Z 4Z; point_of_def (v306 ()) (v272 ()); place_def (v306 ()) (v272 ()); arrow_of_def (v384 ()); point_of_def (v308 ()) (v274 ()); Area_spec.reduced_def (v429 ()); Area_spec.divisor_def 1Z 1Z; place_def (v308 ()) (v274 ()); point_of_def (v308 ()) (v8 ()); Area_spec.reduced_def (v20 ()); Area_spec.divisor_def 2Z 1Z; place_def (v308 ()) (v8 ()); arrow_of_def (v386 ()); point_of_def (v309 ()) (v274 ()); place_def (v309 ()) (v274 ()); point_of_def (v309 ()) (v8 ()); place_def (v309 ()) (v8 ()); arrow_of_def (v377 ()); arrow_of_def (v395 ())
let (step73 @ total) (u : unit) : {u : unit | parts_of Odd (v412 ()) === (v866 ())} =
  step31 (); step72 (); parts_of_def Odd (v412 ())
let[@def transparent] v867 (u : unit) : Edge_spec.point list list list option = Some (v864 ())
let (parts_with_a_hole @ total) (u : unit) : {u : unit | parts_given Odd (v412 ()) === (v867 ())} =
  step73 (); parts_given_def Odd (v412 ()); given_parts_def (v721 ()); given_parts_def []; given_part_def (v719 ()); given_rings_def (v718 ()); given_rings_def []; given_ring_def (v717 ()); arrows_of_def (v716 ()); arrows_of_def (v715 ()); arrows_of_def (v378 ()); arrows_of_def []; arrow_of_def (v377 ()); point_of_def (v308 ()) (v274 ()); Area_spec.reduced_def (v429 ()); Area_spec.divisor_def 1Z 1Z; Area_spec.divisor_def 1Z 0Z; place_def (v308 ()) (v274 ()); point_of_def (v309 ()) (v274 ()); place_def (v309 ()) (v274 ()); Area_spec.reduced_def (v20 ()); Area_spec.divisor_def 2Z 1Z; arrow_of_def (v386 ()); point_of_def (v309 ()) (v8 ()); place_def (v309 ()) (v8 ()); arrow_of_def (v384 ()); point_of_def (v308 ()) (v8 ()); place_def (v308 ()) (v8 ()); corners_of_def (v780 ()); corners_of_def (v779 ()); corners_of_def (v734 ()); corners_of_def []; given_ring_def (v714 ()); arrows_of_def (v713 ()); arrows_of_def (v391 ()); arrows_of_def (v389 ()); arrow_of_def (v388 ()); point_of_def (v307 ()) (v2 ()); Area_spec.reduced_def (v18 ()); Area_spec.divisor_def 0Z 1Z; place_def (v307 ()) (v2 ()); Area_spec.reduced_def (v471 ()); Area_spec.divisor_def 0Z 4Z; Area_spec.divisor_def 4Z 0Z; point_of_def (v307 ()) (v272 ()); Area_spec.reduced_def (v425 ()); Area_spec.divisor_def 4Z 1Z; place_def (v307 ()) (v272 ()); arrow_of_def (v390 ()); point_of_def (v306 ()) (v2 ()); place_def (v306 ()) (v2 ()); Area_spec.reduced_def (v472 ()); Area_spec.divisor_def 16Z 4Z; point_of_def (v306 ()) (v272 ()); place_def (v306 ()) (v272 ()); arrow_of_def (v395 ()); corners_of_def (v819 ()); corners_of_def (v739 ()); corners_of_def (v738 ())

(* {1 What goes in and what comes out} *)
let[@def transparent] border_of_square (u : unit) : piece list = (v17 ())
let[@def transparent] triangle (u : unit) : Shape_spec.outline = (v412 ())
