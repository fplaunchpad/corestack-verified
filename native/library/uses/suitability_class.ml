(* Entry 221, final-suitability-class: the class of a score, on land where planting is possible.
   Scores are in thousandths, and a negative one is masked, as is the answer -1. *)
open Values

let scores = { low = 0; high = 1_000_000_000 }
let five = { Levels.bounds = [: 1_500; 2_500; 3_500; 4_500 :]; above = [: true; true; true; true :]; range = scores; missing = -1 }
let three = { Levels.bounds = [: 3_000 :]; above = [: true :]; range = scores; missing = -1 }
let half = { Levels.bounds = [: 500 :]; above = [: false :]; range = scores; missing = -1 }

(* Classes of land: 0 below 5, 1 for 5, 2 for 6, 3 from 7 on. *)
let cover = { Levels.bounds = [: 5; 6; 7 :]; above = [: true; true; true :]; range = scores; missing = 0 }

(* The usual profile takes land of class 5, or 7 and more, and has five classes for a block and
   two for a project. The profile of a project of its own takes land from class 5 on. *)
let[@def] suitability (usual : bool) (project : bool) (score : int) (kind : int) =
  let l : int = Levels.level cover kind in
  if not (if usual then l = 1 || l = 3 else 1 <= l) then -1
  else if not (present scores score) then -1
  else if not usual then Levels.level half score
  else if project then Levels.level_down three score
  else Levels.level five score + 1

let five_good : {s : Levels.scale | s === five} =
  ghost_ (Levels.good_def five; item_def five.bounds 0; item_def five.bounds 1; item_def five.bounds 2; item_def five.bounds 3;
          Levels.one_cut five; Levels.next_cut five 1; Levels.next_cut five 2; Levels.next_cut five 3);
  five
let three_good : {s : Levels.scale | s === three} = ghost_ (Levels.good_def three; Levels.one_cut three); three
let half_good : {s : Levels.scale | s === half} = ghost_ (Levels.good_def half; Levels.one_cut half); half
let cover_good : {s : Levels.scale | s === cover} =
  ghost_ (Levels.good_def cover; item_def cover.bounds 0; item_def cover.bounds 1; item_def cover.bounds 2;
          Levels.one_cut cover; Levels.next_cut cover 1; Levels.next_cut cover 2);
  cover

let (suitability_of @ total) (usual : bool) (project : bool) (score : int) (kind : int) :
    {c : int | c = suitability usual project score kind} =
  ghost_ (suitability_def usual project score kind);
  let l = Levels.level_of cover_good kind in
  if not (if usual then l = 1 || l = 3 else 1 <= l) then -1
  else if not (is_present scores score) then -1
  else if not usual then Levels.level_of half_good score
  else if project then Levels.level_down_of three_good score
  else Levels.level_of five_good score + 1
