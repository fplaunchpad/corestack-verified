(* The contracts of change_source.ml and grounded_change.ml are what they were, for every input and every answer. *)
open Shared_terrain
open Change_source
open Old_change
open Old_grounded_change
module G = Grounded_change

let (area @ total) (s : source) (t : int) (g : int) :
    {u : unit | let ground = ground_at s.ground in o_area_of s t g = area_of s ground t g} =
  let ground = ground_at s.ground in o_area_of_def s t g; area_of_def s ground t g
let (table @ total) (s : source) (t : int) (x : Change_table.table) :
    {u : unit | let ground = ground_at s.ground in o_table_right s t x = table_right s ground t x} =
  let ground = ground_at s.ground in
  o_table_right_def s t x; table_right_def s ground t x; area s t 1; area s t 2; area s t 3; area s t 4; area s t 5; area s t 6;
  area s t 7; area s t 8; area s t 9; area s t 10; area s t 14; area s t 15
let (same @ total) (s : source) (a : answer) : {u : unit | o_right s a = right s a} =
  o_right_def s a; right_def s a;
  match a with
  | Refused _ -> ()
  | Figures x -> let ground = ground_at s.ground in
    figures_right_def s ground x; table s 0 x.urban; table s 1 x.farmland; table s 2 x.trees_lost; table s 3 x.trees_gained;
    table s 4 x.crops; table s 5 x.shrub

let (theme_area @ total) (i : G.input) (t : int) (g : int) :
    {u : unit | let ground = Plane.area_in i.a.corner in o_theme_area i t g = area_of (G.bare i) ground t g} =
  let ground = Plane.area_in i.a.corner in o_theme_area_def i t g; area_of_def (G.bare i) ground t g
let (theme @ total) (i : G.input) (t : int) (x : Change_table.table) :
    {u : unit | let ground = Plane.area_in i.a.corner in o_theme_right i t x = table_right (G.bare i) ground t x} =
  let ground = Plane.area_in i.a.corner in
  o_theme_right_def i t x; table_right_def (G.bare i) ground t x; theme_area i t 1; theme_area i t 2; theme_area i t 3;
  theme_area i t 4; theme_area i t 5; theme_area i t 6; theme_area i t 7; theme_area i t 8; theme_area i t 9; theme_area i t 10;
  theme_area i t 14; theme_area i t 15
let (same_grounded @ total) (i : G.input) (a : G.answer) : {u : unit | o_is_answer i a = G.is_answer i a} =
  o_is_answer_def i a; G.is_answer_def i a;
  match a with
  | Refused r -> o_refusal_right_def i r; G.refusal_right_def i r; (match r with Not q -> same (G.bare i) (Refused q) | _ -> ())
  | Figures x -> let ground = Plane.area_in i.a.corner in
    figures_right_def (G.bare i) ground x; theme i 0 x.urban; theme i 1 x.farmland; theme i 2 x.trees_lost;
    theme i 3 x.trees_gained; theme i 4 x.crops; theme i 5 x.shrub
