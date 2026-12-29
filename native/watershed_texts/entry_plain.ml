(* Section 17 a second time: what is right for each entry of the catalogue. Another number is no question. *)
open Bigint
open Word_spec
open Plain

let[@def] right_entry (entry : t) (l : word list) (a : t option list) : bool =
  if entry = 297Z then settled (Grid_plain.grid_question l 9Z 0Z 1Z) (Rain_plain.rain_argument l) (Grid_plain.yearly_size l) (Rain_plain.rain_range l) (Rain_plain.rain_says l a) a
  else if entry = 298Z then settled (Grid_plain.grid_question l 8Z 6Z 0Z) (Apart_plain.apart_argument l) (Grid_plain.once_size l) (Apart_plain.apart_range l) (Apart_plain.apart_says l a) a
  else if entry = 300Z then settled (Grid_plain.grid_question l 8Z 7Z 0Z) (Advice_plain.advice_argument l) (Grid_plain.once_size l) (Advice_plain.advice_range l) (Advice_plain.advice_says l a) a
  else if entry = 304Z then settled (Grid_plain.grid_question l 9Z 1Z 3Z) (Crops_plain.crops_argument l) (Grid_plain.yearly_size l) (Crops_plain.crops_range l) (Crops_plain.crops_says l a) a
  else if entry = 305Z then settled (Grid_plain.grid_question l 7Z 1Z 1Z) (Bodies_plain.bodies_argument l) (Grid_plain.yearly_size l) (Bodies_plain.bodies_range l) (Bodies_plain.bodies_says l a) a
  else if entry = 306Z then settled (Grid_plain.grid_question l 11Z 1Z 6Z) (Surface_plain.surface_argument l) (Grid_plain.yearly_size l) (Surface_plain.surface_range l) (Surface_plain.surface_says l a) a
  else if entry = 307Z then settled (Grid_plain.grid_question l 9Z 0Z 1Z) (Ground_plain.ground_argument l) (Grid_plain.yearly_size l) (Ground_plain.ground_range l) (Ground_plain.ground_says l a) a
  else if entry = 308Z then settled (Grid_plain.grid_question l 8Z 0Z 7Z) (Seasons_plain.seasons_argument l) (Grid_plain.yearly_size l) (Seasons_plain.seasons_range l 8Z (amount l)) (Seasons_plain.seasons_says l a) a
  else if entry = 311Z then settled (Stress_plain.stress_question l) (Stress_plain.stress_argument l) (Stress_plain.stress_wrong_size l) (Stress_plain.stress_range l) (Stress_plain.stress_says l a) a
  else if entry = 312Z then settled (Grid_plain.grid_question l 6Z 0Z 3Z) (Weighted_plain.weighted_argument l) (Grid_plain.yearly_size l) (Weighted_plain.weighted_range l) (Weighted_plain.weighted_says l a) a
  else if entry = 313Z then settled (Grid_plain.grid_question l 6Z 7Z 0Z) (Landform_plain.landform_argument l) (Grid_plain.once_size l) (Landform_plain.landform_range l) (Landform_plain.landform_says l a) a
  else if entry = 316Z then settled (Grid_plain.grid_question l 9Z 1Z 2Z) (Risk_plain.risk_argument l) (Grid_plain.yearly_size l) (Risk_plain.risk_range l) (Risk_plain.risk_says l a) a
  else alone a 2Z
