(* The second statement for a whole question: the first reason of its section that holds, or 0 and what the section says. *)
open Bigint
open Plain
type asked_question = Question_spec.question

let[@def] reasons (q : asked_question) : reason list =
  match q with
  | Question_spec.Cells g -> Plain_grid.grid_reasons g.by_parts g.fill g.side g.least_part g.land_
  | Question_spec.Crops (over, crops, cells) -> Plain_land.crops_reasons over crops cells
  | Question_spec.Tables j -> Plain_join.join_reasons j.outer j.refuse j.first_table j.others
  | Question_spec.Pixel (a, b, d, e) -> Plain_small.pixel_reasons a b d e
  | Question_spec.Years (_, _, years, pixels) -> Plain_years.years_reasons years pixels
  | Question_spec.Soil (wanted, l, m) -> Plain_land.soil_reasons wanted l m
  | Question_spec.Greenness g -> Plain_series.green_reasons g.first_day g.last_day g.drop g.dates
  | Question_spec.Fires (years, least, l) -> Plain_series.fires_reasons years least l
  | Question_spec.Profile text -> Plain_profile.profile_reasons text
  | Question_spec.Dry c -> Plain_small.dry_reasons c
  | Question_spec.Slope x -> Plain_small.slope_reasons x
let[@def] figures (q : asked_question) : t list =
  match q with
  | Question_spec.Cells g -> Plain_grid.grid_said g.by_parts g.fill g.side g.least_part g.land_
  | Question_spec.Crops (over, crops, cells) -> Plain_land.crops_said over crops cells
  | Question_spec.Tables j -> Plain_join.join_said j.outer j.latest j.first_table j.others
  | Question_spec.Pixel (a, b, d, e) -> Plain_small.pixel_said a b d e
  | Question_spec.Years (skip, tie, _, pixels) -> Plain_years.years_said skip tie pixels
  | Question_spec.Soil (wanted, l, m) -> Plain_land.soil_said wanted l m
  | Question_spec.Greenness g -> Plain_series.green_said g.closed g.first_day g.last_day g.drop g.dates
  | Question_spec.Fires (years, least, l) -> Plain_series.fires_said years least l
  | Question_spec.Profile text -> Plain_profile.profile_said text
  | Question_spec.Dry c -> Plain_small.dry_said c
  | Question_spec.Slope x -> Plain_small.slope_said x
let[@def] said (q : asked_question) : t list = match first_reason (reasons q) with [] -> 0Z :: figures q | why -> why
