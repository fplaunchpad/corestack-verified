(* The whole calculation, from the tables to all results or to the status of a refusal. It ends for
   all tables, and does not raise. *)
open Tables
open Results

(* Arrays that the results are written into. Nothing of what they hold is left. *)
type spaces = {
  numbers : int iarray; watersheds : watershed iarray; villages : village iarray; regions : region iarray; bodies : body iarray }

let[@def transparent] have_room (t : tables) (p : spaces) =
  Columns.has_room t p.numbers && Iarray.length p.watersheds = Iarray.length t.watersheds && Iarray.length p.villages = Iarray.length t.villages
  && Iarray.length t.watersheds <= Iarray.length p.regions && Iarray.length t.villages <= Iarray.length p.regions
  && Iarray.length p.bodies = Iarray.length t.bodies

let (accepted @ total) (t : {t : tables | status t = 0}) (p : {p : spaces | have_room t p})
    (sums : {r : int iarray | Iarray.length r = Iarray.length t.villages + 1 && Fill.every (People.is_overlapped t) r 0 (Iarray.length t.villages + 1)}) :
    {r : results | is_results t r} =
  ghost_ (status_def t; Bounds.fine_def t; Works.fine_def t; Figures.links_def t Figures.Watersheds; Figures.links_def t Figures.Villages;
    Works.regions_def t Figures.Watersheds; Works.regions_def t Figures.Villages);
  (* parts A and B *)
  let counts = Carry.counts_of t p.numbers in
  let sides = Carry.sides_of t p.numbers in
  let homes = Carry.home_of t p.numbers sides in
  let mains = Carry.main_of t p.numbers sides in
  let areas = Carry.covered_of t p.numbers sides in
  let c0 = Carry.carried_of t p.numbers counts 0 homes sums in
  let c1 = Carry.carried_of t p.numbers counts 1 homes sums in
  let c2 = Carry.carried_of t p.numbers counts 2 homes sums in
  let c3 = Carry.carried_of t p.numbers counts 3 homes sums in
  let met = Carry.met_of t p.numbers sides (Carry.joins_of t p.numbers counts) in
  let gaps = Carry.gaps_of t p.numbers sides (Carry.stays_out_of t p.numbers counts) in
  let watersheds = Carry.watersheds_of t p.watersheds mains areas met gaps
    (Carry.got_of t p.numbers sides 0 c0) (Carry.got_of t p.numbers sides 1 c1) (Carry.got_of t p.numbers sides 2 c2) (Carry.got_of t p.numbers sides 3 c3) in
  let villages = Carry.villages_of t p.villages counts homes (Carry.given_of t p.numbers sides c0) in
  let overlap_shares = Carry.overlap_shares_of t p.numbers in
  (* part C *)
  let lows = Works.lowest_of t p.numbers in
  let fates = Works.fate_of t Figures.Watersheds lows in
  let watershed_numbers = Works.numbers_of t p.numbers Figures.Watersheds fates in
  let watershed_works = Works.regions_of t p.numbers Figures.Watersheds p.regions (Works.slots_of t p.numbers Figures.Watersheds lows fates) in
  let low = Works.low_of p.numbers t.a.least watershed_works in
  let fates = Works.fate_of t Figures.Villages lows in
  let village_numbers = Works.numbers_of t p.numbers Figures.Villages fates in
  let village_works = Works.regions_of t p.numbers Figures.Villages p.regions (Works.slots_of t p.numbers Figures.Villages lows fates) in
  (* part D *)
  let point_areas = Water.areas_of t p.numbers in
  let points = Water.choices_of t p.numbers point_areas in
  let bodies = Water.bodies_of t p.numbers p.bodies (Water.kept_of t p.numbers point_areas points) in
  let r = { watersheds; watershed_works; low; overlap_shares; villages; village_works; watershed_numbers; village_numbers; bodies; points } in
  ghost_ (is_results_def t r);
  r

let (run_in @ total) (t : tables) (p : {p : spaces | have_room t p}) : {o : outcome | is_outcome t o} =
  ghost_ (status_def t);
  let refuse (s : {s : int | s = status t && s <> 0}) : {o : outcome | is_outcome t o} =
    let o = Refused s in ghost_ (is_outcome_def t o); o in
  if not (args_right t.a) then refuse 1
  else if not (watersheds_right t) then refuse 2
  else if not (villages_right t) then refuse 3
  else if not (People.rows_are_right t p.numbers) then refuse 4
  else begin
    let sums = People.overlapped_of t p.numbers in
    if not (People.overlaps_are_right t sums) then refuse 5
    else if not (works_right t) then refuse 6
    else if not (bodies_right t) then refuse 7
    else if not (census_right t) then refuse 8
    else begin
      let o = Accepted (accepted t p sums) in
      ghost_ (is_outcome_def t o); o
    end
  end
