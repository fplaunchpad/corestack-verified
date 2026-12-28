(* From the numbers of the files to crops, drought, runoff and water balance of one watershed, without ground
   areas in the input. Specification.

   All definitions are those of [Source_spec], with [Earth.cm2] for the area of a pixel of each row, which is worked out from the
   frame of the maps. *)
open Stages
open Parts
open Shared_whole
module S = Source_spec

(* {1 What is given}  As in [Source_spec], without the ground areas. *)

type input = {
  name : string;
  outline : S.outline;
  covers : S.cover list;
  soil : sheet;
  slope : sheet;
  bins : S.bins;
  climate : S.climate;
}

(* The grid of the maps. When there is no map the input is refused, so then it can be any grid. *)
let[@def] frame_of (l : S.cover list) : frame =
  match l with
  | t :: _ -> t.frame
  | [] -> { left = Fraction (0, 1); top = Fraction (0, 1); wide = Fraction (1, 1); high = Fraction (1, 1) }

let[@def] with_ground (i : input) (g : S.ground) : S.input =
  { name = i.name; outline = i.outline; covers = i.covers; soil = i.soil; slope = i.slope; bins = i.bins; ground = g;
    climate = i.climate }

let no_area : int iarray = [: :]

(* The input for the definitions of [Source_spec]. It has no areas: those are an argument, [Earth.area]. *)
let[@def] bare (i : input) : S.input = with_ground i { frame = frame_of i.covers; first = 0; cm2 = no_area }
let[@def] scene (i : input) : S.scene = S.scene_of (bare i)

(* {1 The answer} *)

type refusal =
  | Not of S.condition                              (* of [Source_spec] *)
  | No_window of Outline_answer.answer
  | No_area of Outline_answer.window * Earth.lack   (* a row of the outline has pixels without an area, and why *)

type answer = Refused of refusal | Figures of S.figures

let[@def] refusal_right (i : input) (f : refusal) =
  let s = scene i in
  match f with
  | Not c -> S.holds c (bare i) = false
  | No_window a -> Outline_answer.right s.grid s.region a && (match a with Outline _ -> false | _ -> true)
  | No_area (w, l) -> S.good (bare i) && Outline_answer.window_right s.grid s.region w
    && Outline_answer.smallest s.grid s.region w
    && Earth.lacks (frame_of i.covers) w.row w.height l

(* Each of the [n] rows from row [row] on has an area. *)
let[@def] rec all_have (f : frame) (row : int) (n : int) = if 0 < n then Earth.has f (row + (n - 1))
    && all_have f row (n - 1) else true
[@@decreases let n : int = n in if 0 < n then n else 0]

(* The whole contract. *)
let[@def] right (i : input) (a : answer) =
  match a with
  | Refused f -> refusal_right i f
  | Figures f -> let g = frame_of i.covers in
    S.figures_right (bare i) (Earth.area g) f && all_have g f.extent.row f.extent.height
